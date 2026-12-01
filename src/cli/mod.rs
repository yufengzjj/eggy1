//! The command line as a program of the language: `-n`, `-m`, `-i` and `--trace` as
//! assignments after `(import "mba")`, the `--passes` items as the source they stand for
//! (`passes::translate`), then the statement that simplifies the expression; and the listing of
//! `--show-builtins`.

use crate::Cli;
use crate::lang::Program;
use crate::lang::builtins::all;
use crate::lang::lexer::quoted;
use crate::passes::Passes;

pub mod passes;

/// Every declaration with its description by module, in each in the order of its source, the
/// foreign types first, and the forms (`--show-builtins`); the functions `passes` defines
/// follow, by module.
pub fn listing(passes: &Passes) -> String {
    let mut out = String::from("# The foreign types and built-in functions by module, in each in the order of its source, the functions written with their full names.\n");
    for m in crate::lang::names::CORE.iter().chain(["mba"].iter()) {
        let by = match *m {
            "term" => " (the host's element type, which every program opens)",
            "mba" => " (the library of the simplification, which (import \"mba\") reads)",
            _ => " (the language, which every program opens)",
        };
        out += &format!("\n# --- module {m}{by}\n");
        for t in crate::lang::types::foreign_types().iter().filter(|t| t.module == *m) {
            out += &format!("# {}\n{}\n", t.doc, t.decl());
        }
        for s in all().iter().filter(|s| s.module == *m) {
            out += &format!("# {}\n{}\n", s.doc, s.decl_full());
        }
        if crate::lang::names::FORMS.contains(&(*m, "index")) {
            out += "# a form: the position i of the tuple t, a number written out, whose type is that of the position\n(tuple.index i t)\n";
        }
        let defs: Vec<_> = passes.defs.iter().filter(|d| d.module == *m && !d.method).collect();
        if !defs.is_empty() {
            out += "# defined by def:\n";
            for d in defs {
                out += &format!("{}\n", crate::lang::defs::sig_comment(d, true));
            }
        }
    }
    let rest: Vec<_> = passes.defs.iter().filter(|d| !crate::lang::names::CORE.contains(&d.module.as_str()) && d.module != "mba" && !d.method).collect();
    if !rest.is_empty() {
        out += "\n# --- defined by def in the program\n";
        for d in rest {
            out += &format!("{}\n", crate::lang::defs::sig_comment(d, true));
        }
    }
    out
}

/// The items the program starts with: the import of `mba`, then the numeric type, the
/// rounds, the iteration limit and the trace of `cli`.
pub fn preamble(cli: &Cli) -> String {
    let mut out = format!("(import \"mba\")\nmba.num_type = {}\nmba.restarts = {}\nmba.iter_limit = {}\n", quoted(&cli.num_type), cli.max_restarts, cli.iter_limit);
    if cli.trace {
        out += "mba.trace = 1\n";
    }
    out
}

/// The statement that simplifies `expr` (infix or an egglog term) and gives the infix of the
/// result.
pub fn statement(expr: &str) -> String {
    format!("(parse num_type {}) | simplify | main | show\n", quoted(&expr.replace(['\n', '\r'], " ")))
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
    if let Some(s) = statement {
        prog.read(s)?;
    }
    let (compiled, warnings) = prog.finish()?;
    let mut passes = Passes::new(compiled);
    schedule.into_iter().for_each(|edit| edit(&mut passes.schedule));
    Ok((passes, warnings, [preamble, spec, statement.unwrap_or("").to_string()].concat()))
}

/// The program text `text` on one line, its items separated by `; `.
pub fn comment_lines(text: &str) -> String {
    let mut items: Vec<String> = Vec::new();
    let mut depth = 0;
    for line in text.lines().map(|l| crate::lang::lexer::code_part(l).trim()).filter(|l| !l.is_empty()) {
        match items.last_mut() {
            Some(last) if depth > 0 || last.ends_with('|') || line.starts_with('|') => *last = format!("{last} {line}"),
            _ => items.push(line.to_string()),
        }
        depth += crate::lang::lexer::depth_of(line);
    }
    items.iter().map(|i| format!("# {i}
")).collect()
}

/// `eggy1 run FILE`, `eggy1 run -e SOURCE` or `eggy1 run -` (the program from stdin): runs
/// the program (in the module the file's name without `.pipe` names, else `program`) (a file's imports relative to its directory, the others' to the current one)
/// and writes its warnings and errors to stderr and its value to stdout; the exit code.
pub fn run(args: &[String]) -> i32 {
    let mut prog = Program::new();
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
            prog = match Program::of_file(path) {
                Ok(p) => p,
                Err(e) => {
                    eprintln!("error: {e}");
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
    match crate::lang::run::execute(&passes, &[]) {
        Ok(crate::lang::Ran { value: Some(v), .. }) => {
            println!("{}", shown(&v));
            0
        }
        Ok(_) => 0,
        Err(e) => {
            eprintln!("error: {e}");
            1
        }
    }
}

/// A program's value as `run` writes it: a list as `[a, b, ...]`, an element in infix in its
/// type.
fn shown(v: &crate::lang::Value) -> String {
    use crate::lang::Value;
    match v {
        Value::Num(u64::MAX) => "inf".into(),
        Value::Num(n) => n.to_string(),
        Value::Text(t) => t.to_string(),
        Value::List(g) => format!("[{}]", g.iter().map(shown).collect::<Vec<_>>().join(", ")),
        Value::Fn(c) => c.ty().map_or_else(|| "function".into(), |t| t.to_string()),
        Value::Foreign(o) => o.show(),
        Value::None => "none".into(),
        Value::Tuple(vs) => format!("({})", vs.iter().map(shown).collect::<Vec<_>>().join(", ")),
        Value::Sum(..) => crate::lang::builtins::shown(v, None),
    }
}
