//! The command line `tenon`, for any set of libraries: `tenon FILE`, `tenon -e SOURCE`, `tenon -`
//! (the program from stdin) or `tenon repl` (`tenon-lang/docs/repl.md`).

use crate::{Library, Options, Program, Ran, Session, execute, install};
use std::io::Write;
use std::process::ExitCode;

/// Installs `libs` and runs the program `args` name (the command line without the program's
/// name): a file is the module its name without `.tn` names and its imports are relative to
/// its directory; the others are module `program`, their imports relative to the current
/// directory. Warnings and errors go to stderr, the program's value to stdout.
pub fn main(libs: Vec<Library>, args: &[String]) -> ExitCode {
    if let [r] = args
        && r == "repl"
    {
        return repl(libs);
    }
    if let Err(e) = install(libs) {
        eprintln!("error: {e}");
        return ExitCode::from(1);
    }
    let mut prog = Program::new();
    let text = match args {
        [flag, source] if flag == "-e" => source.clone(),
        [dash] if dash == "-" => {
            let mut t = String::new();
            if let Err(e) = std::io::Read::read_to_string(&mut std::io::stdin(), &mut t) {
                eprintln!("error: cannot read stdin: {}", e.kind());
                return ExitCode::from(1);
            }
            t
        }
        [file] if !file.starts_with('-') => {
            let path = std::path::Path::new(file);
            let t = match std::fs::read_to_string(path) {
                Ok(t) => t,
                Err(e) => {
                    eprintln!("error: cannot read {}: {}", path.display(), e.kind());
                    return ExitCode::from(1);
                }
            };
            prog = match Program::of_file(path) {
                Ok(p) => p,
                Err(e) => {
                    eprintln!("error: {e}");
                    return ExitCode::from(1);
                }
            };
            if let Some(dir) = path.parent().filter(|d| !d.as_os_str().is_empty())
                && let Err(e) = std::env::set_current_dir(dir)
            {
                eprintln!("error: cannot enter {}: {}", dir.display(), e.kind());
                return ExitCode::from(1);
            }
            t
        }
        _ => {
            eprintln!("usage: tenon FILE.tn | tenon -e SOURCE | tenon - | tenon repl");
            return ExitCode::from(2);
        }
    };
    let (compiled, warnings) = match prog.read(&text).and_then(|_| prog.finish()) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(1);
        }
    };
    for w in warnings {
        eprintln!("warning: {w}");
    }
    match execute(&compiled, &Options::default()) {
        Ok(Ran { written, .. }) => {
            if let Some(v) = written {
                println!("{v}");
            }
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::from(1)
        }
    }
}

const PROMPT: &str = "> ";
const MORE: &str = "  .. ";

const HELP: &str = "\
Each item entered is the next item of one program, its statements on the value the one before gave.
An item continues on the next line while a parenthesis is open or the line ends in |.
  :t EXPR        the type of EXPR on its own, not run
  :i NAME        what NAME is: signature, module, comment and definition, or type and value
  :browse [M]    the functions, types and variables of module M (the program's own by default)
  :load FILE     read FILE as an import from its directory; :reload reads the files loaded again
  :show          the program so far
  :set time on   the time of each item (off: no times)
  :{ ... :}      the lines between as one block of items
  :q             end; :help this text
";

/// A line read, or why none was.
enum Input {
    Line(String),
    /// Ctrl-C at the prompt: the input under way is dropped.
    #[cfg(feature = "repl")]
    Cancel,
    End,
}

/// Where the lines come from: an editor on a terminal, else stdin read plainly, each line written
/// after its prompt so that the output reads as the session typed.
trait Lines {
    fn read(&mut self, prompt: &str) -> Input;
    /// The names `Tab` completes, after the session read an item.
    fn names(&mut self, _names: Vec<String>) {}
}

struct Plain(std::io::StdinLock<'static>);

impl Lines for Plain {
    fn read(&mut self, prompt: &str) -> Input {
        let mut line = String::new();
        match std::io::BufRead::read_line(&mut self.0, &mut line) {
            Ok(0) | Err(_) => Input::End,
            Ok(_) => {
                let line = line.trim_end_matches(['\n', '\r']).to_string();
                println!("{prompt}{line}");
                Input::Line(line)
            }
        }
    }
}

#[cfg(feature = "repl")]
mod editor {
    use super::{Input, Lines};
    use rustyline::completion::Completer;
    use rustyline::error::ReadlineError;
    use rustyline::history::DefaultHistory;

    /// Completes the word before the cursor from the names the session sees and the commands.
    pub(super) struct Names(Vec<String>);

    impl Completer for Names {
        type Candidate = String;

        fn complete(&self, line: &str, pos: usize, _: &rustyline::Context<'_>) -> rustyline::Result<(usize, Vec<String>)> {
            let start = line[..pos].rfind(|c: char| !(c.is_alphanumeric() || "_.:".contains(c))).map_or(0, |i| i + 1);
            let word = &line[start..pos];
            Ok((start, self.0.iter().filter(|n| n.starts_with(word)).cloned().collect()))
        }
    }

    impl rustyline::hint::Hinter for Names {
        type Hint = String;
    }
    impl rustyline::highlight::Highlighter for Names {}
    impl rustyline::validate::Validator for Names {}
    impl rustyline::Helper for Names {}

    pub(super) struct Editor {
        ed: rustyline::Editor<Names, DefaultHistory>,
        history: Option<std::path::PathBuf>,
    }

    const COMMANDS: [&str; 11] = [":t", ":i", ":browse", ":load", ":reload", ":show", ":set", ":{", ":}", ":q", ":help"];

    impl Editor {
        pub(super) fn new() -> Option<Editor> {
            let mut ed = rustyline::Editor::<Names, DefaultHistory>::new().ok()?;
            ed.set_helper(Some(Names(Vec::new())));
            let home = std::env::var_os("HOME").or_else(|| std::env::var_os("USERPROFILE"));
            let history = home.map(|h| std::path::PathBuf::from(h).join(".tenon_history"));
            if let Some(h) = &history {
                let _ = ed.load_history(h);
            }
            Some(Editor { ed, history })
        }
    }

    impl Lines for Editor {
        fn read(&mut self, prompt: &str) -> Input {
            match self.ed.readline(prompt) {
                Ok(line) => {
                    if !line.trim().is_empty() {
                        let _ = self.ed.add_history_entry(line.as_str());
                        if let Some(h) = &self.history {
                            let _ = self.ed.save_history(h);
                        }
                    }
                    Input::Line(line)
                }
                Err(ReadlineError::Interrupted) => Input::Cancel,
                Err(_) => Input::End,
            }
        }

        fn names(&mut self, mut names: Vec<String>) {
            names.extend(COMMANDS.iter().map(|c| c.to_string()));
            if let Some(h) = self.ed.helper_mut() {
                h.0 = names;
            }
        }
    }
}

fn lines() -> Box<dyn Lines> {
    #[cfg(feature = "repl")]
    if std::io::IsTerminal::is_terminal(&std::io::stdin())
        && let Some(e) = editor::Editor::new()
    {
        return Box::new(e);
    }
    Box::new(Plain(std::io::stdin().lock()))
}

/// Whether the items `text` continue on the next line: a parenthesis open, or a last line
/// that ends in `|`.
fn open(text: &str) -> bool {
    let depth: i32 = text.lines().map(|l| crate::depth_of(crate::code_part(l))).sum();
    let last = text.lines().map(|l| crate::code_part(l).trim()).rfind(|l| !l.is_empty());
    depth > 0 || last.is_some_and(|l| l.ends_with('|'))
}

/// `tenon repl`: a session (`Session`) fed the items read, values and the output of commands
/// written to stdout, warnings and errors to stderr.
fn repl(libs: Vec<Library>) -> ExitCode {
    let mut session = match Session::new(libs) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(1);
        }
    };
    let mut input = lines();
    input.names(session.complete(""));
    let (mut text, mut block, mut time) = (String::new(), false, false);
    let mut loaded: Vec<String> = Vec::new();
    loop {
        let prompt = if block || !text.is_empty() { MORE } else { PROMPT };
        let line = match input.read(prompt) {
            Input::Line(l) => l,
            #[cfg(feature = "repl")]
            Input::Cancel => {
                (text, block) = (String::new(), false);
                continue;
            }
            Input::End => break,
        };
        let command = line.trim();
        if block {
            match command == ":}" {
                true => block = false,
                false => {
                    text += &line;
                    text.push('\n');
                    continue;
                }
            }
        } else if text.is_empty() && command.starts_with(':') {
            let (name, arg) = command.split_once(char::is_whitespace).map_or((command, ""), |(n, a)| (n, a.trim()));
            let r = match (name, arg) {
                (":q" | ":quit", _) => break,
                (":help", _) => Ok(HELP.to_string()),
                (":{", "") => {
                    block = true;
                    continue;
                }
                (":t", e) if !e.is_empty() => session.type_of(e).map(|t| format!("{t}\n")),
                (":i", n) if !n.is_empty() => session.info(n),
                (":browse", m) => session.browse(Some(m).filter(|m| !m.is_empty())),
                (":show", "") => Ok(session.show()),
                (":set", "time on") | (":set", "time off") => {
                    time = arg.ends_with("on");
                    Ok(String::new())
                }
                (":load", f) if !f.is_empty() => {
                    let r = timed(time, || session.load(f));
                    if r && !loaded.iter().any(|l| l == f) {
                        loaded.push(f.to_string());
                    }
                    input.names(session.complete(""));
                    continue;
                }
                (":reload", "") => {
                    for f in &loaded {
                        timed(time, || session.load(f));
                    }
                    input.names(session.complete(""));
                    continue;
                }
                _ => Err(crate::Error::new(format!("unknown command or missing argument: {command}; :help lists the commands"))),
            };
            match r {
                Ok(out) => print!("{out}"),
                Err(e) => eprintln!("error: {e}"),
            }
            let _ = std::io::stdout().flush();
            continue;
        } else {
            text += &line;
            text.push('\n');
            if open(&text) {
                continue;
            }
        }
        let items = std::mem::take(&mut text);
        if !items.trim().is_empty() {
            timed(time, || session.feed(&items));
            input.names(session.complete(""));
        }
    }
    ExitCode::SUCCESS
}

/// Runs `f`, an item fed to the session, and writes what it gave, and its time where `time`;
/// whether it was read.
fn timed(time: bool, f: impl FnOnce() -> Result<crate::Reply, crate::Error>) -> bool {
    let start = std::time::Instant::now();
    let r = f();
    let took = start.elapsed();
    let ok = match r {
        Ok(reply) => {
            reply.warnings.iter().for_each(|w| eprintln!("warning: {w}"));
            if let Some(s) = reply.shown {
                println!("{s}");
            }
            true
        }
        Err(e) => {
            eprintln!("error: {e}");
            false
        }
    };
    if time {
        println!("time: {:.4}s", took.as_secs_f64());
    }
    let _ = std::io::stdout().flush();
    ok
}
