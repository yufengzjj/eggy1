//! The command line as a program of the language: `-n`, `-m`, `-i` and `--trace` as
//! assignments after `(import "mba")`, the `--passes` items as the source they stand for
//! (`passes::translate`), then the statement that simplifies the expression; and the listing of
//! `--show-builtins`.

use crate::Cli;
use tenon_lang::Program;
use tenon_lang::quoted;
use crate::passes::Passes;

pub mod passes;

/// Every declaration with its description by module, in each in the order of its source, the
/// foreign types first (`--show-builtins`); the functions `passes` defines follow, by module.
pub fn listing(passes: &Passes) -> String {
    let mut out = String::from(
        "# The foreign types and built-in functions by module, in each in the order of its \
         source, the functions written with their full names.\n",
    );
    let registry = tenon_lang::installed();
    let modules = registry.modules();
    for m in &modules {
        let (name, about) = (m.name, m.about);
        let how = match m.opened {
            true => "which every program opens".to_string(),
            false => format!("which (import {}) reads", quoted(name)),
        };
        out += &format!("\n# --- module {name} ({about}, {how})\n");
        out += &registry.module_listing(name, passes);
    }
    let rest = passes.def_signatures(|d| !modules.iter().any(|m| m.name == d));
    if !rest.is_empty() {
        out += "\n# --- defined by def in the program\n";
        rest.iter().for_each(|d| out += &format!("{d}\n"));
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
    let expr = quoted(&expr.replace(['\n', '\r'], " "));
    format!("(parse num_type {expr}) | simplify | main | show\n")
}

/// The program `cli` stands for, read and checked: `preamble`, the `--passes` items, then
/// `statement` when given; its warnings; its source text.
pub fn parse(cli: &Cli, statement: Option<&str>) -> Result<(Passes, Vec<String>, String), String> {
    crate::install();
    let (spec, schedule) = passes::translate(&cli.passes)?;
    let preamble = preamble(cli);
    let mut prog = Program::new();
    prog.read(&preamble).map_err(|e| e.to_string())?;
    prog.show_from_here();
    prog.read(&spec).map_err(|e| e.to_string())?;
    if let Some(s) = statement {
        prog.read(s).map_err(|e| e.to_string())?;
    }
    let (compiled, warnings) = prog.finish().map_err(|e| e.to_string())?;
    let mut passes = Passes::new(compiled);
    schedule.into_iter().for_each(|edit| edit(&mut passes.schedule));
    Ok((passes, warnings, [preamble, spec, statement.unwrap_or("").to_string()].concat()))
}

/// The program text `text` on one line, its items separated by `; `.
pub fn comment_lines(text: &str) -> String {
    let mut items: Vec<String> = Vec::new();
    let mut depth = 0;
    for line in text.lines().map(|l| tenon_lang::code_part(l).trim()).filter(|l| !l.is_empty()) {
        match items.last_mut() {
            Some(last) if depth > 0 || last.ends_with('|') || line.starts_with('|') => *last = format!("{last} {line}"),
            _ => items.push(line.to_string()),
        }
        depth += tenon_lang::depth_of(line);
    }
    items.iter().map(|i| format!("# {i}
")).collect()
}
