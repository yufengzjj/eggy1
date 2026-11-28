//! The command line as a program of the language: `-n`, `-m`, `-i` and `--trace` as
//! assignments after `(import "default")`, the `--passes` items as the source they stand for
//! (`passes::translate`), then the statement that simplifies the expression; and the listing of
//! `--show-builtins`.

use crate::Cli;
use crate::lang::Program;
use crate::lang::builtins::all;
use crate::lang::lexer::quoted;
use crate::lang::types::Kind;
use crate::passes::Passes;

pub mod passes;

/// Every declaration with its description, grouped by calling kind (`--show-builtins`).
pub fn listing() -> String {
    let mut out = String::from("# The built-in functions (src/builtins.pipe), by how they are called.\n");
    for (kind, title) in Kind::ALL {
        let sigs: Vec<_> = all().iter().filter(|s| s.kind() == kind).collect();
        if sigs.is_empty() {
            continue;
        }
        out += &format!("\n# --- {title}\n");
        for s in sigs {
            out += &format!("# {}\n{}\n", s.doc, s.decl());
        }
    }
    out
}

/// The items the program starts with: the import of `default`, then the numeric type, the
/// rounds, the iteration limit and the trace of `cli`.
pub fn preamble(cli: &Cli) -> String {
    let mut out = format!("(import \"default\")\nnum_type = {}\nrestarts = {}\niter_limit = {}\n", cli.num_type, cli.max_restarts, cli.iter_limit);
    if cli.trace {
        out += "trace = 1\n";
    }
    out
}

/// The statement that simplifies `expr` (infix or an egglog term) and gives the infix of the
/// result; with `cut_note`, writing to stderr when the time limit cut the run short.
pub fn statement(expr: &str, cut_note: bool) -> String {
    let input = format!("(parse {})", quoted(&expr.replace(['\n', '\r'], " ")));
    match cut_note {
        true => format!("{input} | simplify | time_limit = none | (if was_cut (print \"time limit reached: the result is the smallest form found by then\")) | main | show\n"),
        false => format!("{input} | simplify | main | show\n"),
    }
}

/// The program `cli` stands for, read and checked: `preamble`, the `--passes` items, then
/// `statement` when given; its warnings; its source text.
pub fn parse(cli: &Cli, statement: Option<&str>) -> Result<(Passes, Vec<String>, String), String> {
    let (spec, schedule) = passes::translate(&cli.passes)?;
    let preamble = preamble(cli);
    let mut prog = Program::new();
    prog.read(&preamble)?;
    prog.passes.shown_from = prog.passes.program.len();
    prog.read(&spec)?;
    schedule.into_iter().for_each(|edit| edit(&mut prog.passes.schedule));
    if let Some(s) = statement {
        prog.read(s)?;
    }
    let (passes, warnings) = prog.finish()?;
    Ok((passes, warnings, [preamble, spec, statement.unwrap_or("").to_string()].concat()))
}

/// The program text `text` on one line, its items separated by `; `.
pub fn one_line(text: &str) -> String {
    let mut items: Vec<String> = Vec::new();
    let mut depth = 0;
    for line in text.lines().map(str::trim).filter(|l| !l.is_empty()) {
        match items.last_mut() {
            Some(last) if depth > 0 || last.ends_with('|') => *last = format!("{last} {line}"),
            _ => items.push(line.to_string()),
        }
        depth += crate::lang::lexer::depth_of(line);
    }
    items.join("; ")
}

/// `eggy1 run FILE`, `eggy1 run -e SOURCE` or `eggy1 run -` (the program from stdin): runs
/// the program (a file's imports relative to its directory, the others' to the current one)
/// and writes its warnings and errors to stderr and its value to stdout; the exit code.
pub fn run(args: &[String]) -> i32 {
    let text = match args {
        [flag, source] if flag == "-e" => source.clone(),
        [dash] if dash == "-" => {
            let mut t = String::new();
            if let Err(e) = std::io::Read::read_to_string(&mut std::io::stdin(), &mut t) {
                eprintln!("error: cannot read stdin: {}", e.kind());
                return 1;
            }
            t
        }
        [file] if !file.starts_with('-') => {
            let path = std::path::Path::new(file);
            let t = match std::fs::read_to_string(path) {
                Ok(t) => t,
                Err(e) => {
                    eprintln!("error: cannot read {}: {}", path.display(), e.kind());
                    return 1;
                }
            };
            if let Some(dir) = path.parent().filter(|d| !d.as_os_str().is_empty()) {
                if let Err(e) = std::env::set_current_dir(dir) {
                    eprintln!("error: cannot enter {}: {}", dir.display(), e.kind());
                    return 1;
                }
            }
            t
        }
        _ => {
            eprintln!("usage: eggy1 run FILE.pipe | eggy1 run -e SOURCE | eggy1 run -");
            return 2;
        }
    };
    let mut prog = Program::new();
    let read = prog.read(&text).and_then(|_| prog.finish());
    let (passes, warnings) = match read {
        Ok(r) => r,
        Err(e) => {
            eprintln!("error: {e}");
            return 1;
        }
    };
    for w in warnings {
        eprintln!("warning: {w}");
    }
    match crate::lang::run::execute_then(&passes, &[], crate::rust_vars::num_type) {
        Ok((Some(v), ty)) => {
            println!("{}", shown(&v, ty));
            0
        }
        Ok((None, _)) => 0,
        Err(e) => {
            eprintln!("error: {e}");
            1
        }
    }
}

/// A program's value as `run` writes it: a group's elements in infix in the program's
/// `num_type`, one per line.
fn shown(v: &crate::lang::Value, ty: &str) -> String {
    use crate::lang::Value;
    match v {
        Value::Num(u64::MAX) => "none".into(),
        Value::Num(n) => n.to_string(),
        Value::Text(t) => t.clone(),
        Value::Group(g) => g.iter().map(|c| crate::egglog_to_infix(c.term(), &|n| crate::norm_const(n, ty))).collect::<Vec<_>>().join("\n"),
        Value::Fn(_) => "function".into(),
        Value::Tuple(vs) => format!("({})", vs.iter().map(|v| shown(v, ty)).collect::<Vec<_>>().join(", ")),
    }
}
