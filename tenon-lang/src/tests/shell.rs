//! The loop of `tenon repl` driven by lines given in advance, and its line editor's completion.

use crate::session::Session;
use crate::shell::{Input, Lines, session_loop};

/// The inputs in order, then the end; the names `Tab` would complete after each item.
struct Given {
    inputs: std::vec::IntoIter<Input>,
    prompts: Vec<String>,
    names: Vec<Vec<String>>,
}

impl Lines for Given {
    fn read(&mut self, prompt: &str) -> Input {
        self.prompts.push(prompt.to_string());
        self.inputs.next().unwrap_or(Input::End)
    }

    fn names(&mut self, names: Vec<String>) {
        self.names.push(names);
    }
}

fn line(l: &str) -> Input {
    Input::Line(l.to_string())
}

/// Stdout and stderr of the loop over `inputs`, and the input it read.
fn drive(inputs: Vec<Input>) -> (String, String, Given) {
    let mut s = Session::new(vec![super::table::library()]).unwrap();
    s.feed("(def @junction (apply step x) (step x))\n(def (inc n:num) n + 1)").unwrap();
    let mut given = Given { inputs: inputs.into_iter(), prompts: Vec::new(), names: Vec::new() };
    let (mut out, mut err) = (Vec::new(), Vec::new());
    session_loop(&mut s, &mut given, &mut out, &mut err);
    (String::from_utf8(out).unwrap(), String::from_utf8(err).unwrap(), given)
}

#[test]
fn items_and_commands() {
    let (out, err, given) = drive(vec![line("20"), line("inc"), line("(def (dbl n:num)"), line("  n * 2)"), line(":t dbl"), line("dbl"), line(":nosuch"), line("3 |")]);
    assert_eq!(out, "20\n21\nnum->num\n42\n");
    assert_eq!(err, "error: unknown command or missing argument: :nosuch; :help lists the commands\n");
    assert_eq!(given.prompts, ["> ", "> ", "> ", "  .. ", "> ", "> ", "> ", "> ", "  .. "], "a line ending in | continues");
    assert!(given.names.last().unwrap().contains(&"dbl".to_string()), "Tab completes a name defined since");
}

#[test]
fn ctrl_c_at_the_prompt_drops_the_input_under_way() {
    let (out, err, given) = drive(vec![line("(inc"), Input::Cancel, line("5"), line(":{"), line("6"), Input::Cancel, line("7 | inc"), line(":{"), line("8"), line("| inc"), line(":}")]);
    assert_eq!((out.as_str(), err.as_str()), ("5\n8\n9\n", ""));
    assert_eq!(given.prompts, ["> ", "  .. ", "> ", "> ", "  .. ", "  .. ", "> ", "> ", "  .. ", "  .. ", "  .. ", "> "]);
}

#[test]
fn the_end_of_input_or_q_ends_the_loop() {
    let (out, _, given) = drive(vec![line("(inc"), Input::End, line("3")]);
    assert_eq!(out, "");
    assert_eq!(given.inputs.len(), 1);
    let (out, _, given) = drive(vec![line("2"), line(":q"), line("3")]);
    assert_eq!(out, "2\n");
    assert_eq!(given.inputs.len(), 1);
}

#[test]
fn save_writes_the_items_read_and_replays_alike() {
    let dir = std::env::temp_dir().join(format!("tenon-save-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (lib, saved) = (dir.join("lib.tn"), dir.join("saved.txt"));
    std::fs::write(&lib, "(def (dbl n:num) n * 2)\n").unwrap();
    let (lib, saved) = (lib.to_str().unwrap(), saved.to_str().unwrap());
    let inputs = [&format!(":load {lib}"), "(dbl 3)", ":t dbl", "nosuch", ":show", "(def (q n:num)", "  n | dbl | dbl)", "q", ":{", "1", "| inc", ":}", &format!(":save {saved}")];
    let (out, err, _) = drive(inputs.iter().map(|l| line(l)).collect());
    assert_eq!(err, "error: unknown name nosuch\n");
    let history = std::fs::read_to_string(saved).unwrap();
    let block = ":{\n(def @junction (apply step x) (step x))\n(def (inc n:num) n + 1)\n:}\n";
    assert_eq!(history, format!("{block}:load {lib}\n(dbl 3)\n(def (q n:num)\n  n | dbl | dbl)\nq\n:{{\n1\n| inc\n:}}\n"));
    let mut s = Session::new(vec![super::table::library()]).unwrap();
    let mut replay = Given { inputs: history.lines().map(line).collect::<Vec<_>>().into_iter(), prompts: Vec::new(), names: Vec::new() };
    let (mut again, mut again_err) = (Vec::new(), Vec::new());
    session_loop(&mut s, &mut replay, &mut again, &mut again_err);
    assert_eq!(String::from_utf8(again_err).unwrap(), "");
    let values: String = out.lines().filter(|l| ["6", "24", "2"].contains(l)).map(|l| format!("{l}\n")).collect();
    assert_eq!(String::from_utf8(again).unwrap(), values);
    assert_eq!(s.history(), history);
    std::fs::remove_dir_all(&dir).unwrap();
}

#[cfg(feature = "repl")]
mod editor {
    use crate::shell::Input;
    use crate::shell::editor::{Names, input_of};
    use rustyline::completion::Completer;
    use rustyline::error::ReadlineError;

    fn complete(names: &Names, line: &str) -> (usize, Vec<String>) {
        let history = rustyline::history::DefaultHistory::new();
        names.complete(line, line.len(), &rustyline::Context::new(&history)).unwrap()
    }

    #[test]
    fn tab_completes_the_word_before_the_cursor() {
        let names = Names::new(["inc", "index", "mba.max_leaves", "union"].map(String::from).to_vec());
        assert_eq!(complete(&names, "(union (in"), (8, vec!["inc".to_string(), "index".to_string()]));
        assert_eq!(complete(&names, "x | mba.m"), (4, vec!["mba.max_leaves".to_string()]));
        assert_eq!(complete(&names, ":sh"), (0, vec![":show".to_string()]));
        assert_eq!(complete(&names, ":re").1, [":reload"]);
        assert_eq!(complete(&names, "(zz").1, Vec::<String>::new());
    }

    #[test]
    fn ctrl_c_cancels_and_other_errors_end() {
        assert!(matches!(input_of(Ok("1".into())), Input::Line(l) if l == "1"));
        assert!(matches!(input_of(Err(ReadlineError::Interrupted)), Input::Cancel));
        assert!(matches!(input_of(Err(ReadlineError::Eof)), Input::End));
    }
}
