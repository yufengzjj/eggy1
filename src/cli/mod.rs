//! The command line as a program of the language: `-n`, `-m`, `-i`, `--trace` and
//! `--time-limit` as definitions after `(import "mba")`, the items of `--program`, then the
//! statement that simplifies the expression; and the listing of `--show-builtins`.

use crate::Cli;
use tenon_lang::{Compiled, Program, quoted};

/// Every declaration with its description by module, in each in the order of its source, the
/// foreign types first (`--show-builtins`); the functions `program` defines follow, by module.
pub fn listing(program: &Compiled) -> String {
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
        out += &registry.module_listing(name, program);
    }
    let rest = program.def_signatures(|d| !modules.iter().any(|m| m.name == d));
    if !rest.is_empty() {
        out += "\n# --- defined by def in the program\n";
        rest.iter().for_each(|d| out += &format!("{d}\n"));
    }
    out
}

/// The items the program starts with: the import of `mba`, then the numeric type, the
/// rounds, the iteration limit, the trace and the time limit of `cli`.
pub fn preamble(cli: &Cli) -> String {
    let mut out = format!("(import \"mba\")\nmba.num_type = {}\nmba.restarts = {}\nmba.iter_limit = {}\n", quoted(&cli.num_type), cli.max_restarts, cli.iter_limit);
    if cli.trace {
        out += "mba.trace = 1\n";
    }
    match cli.time_limit {
        Some(ms) if ms > crate::UNLIMITED - tenon_lang::std::time::clock() => out += "mba.time_limit = unlimited\n",
        Some(ms) => out += &format!("mba.time_limit = clock + {ms}\n"),
        None => {}
    }
    out
}

/// The statement that simplifies `expr` (infix or an egglog term) and gives the infix of the
/// result.
pub fn statement(expr: &str) -> String {
    let expr = quoted(&expr.replace(['\n', '\r'], " "));
    format!("(parse num_type {expr}) |> simplify |> main |> show\n")
}

/// The program `cli` stands for, read and checked: `preamble`, the items of `--program`, then
/// `statement` when given; and its warnings.
pub fn parse(cli: &Cli, statement: Option<&str>) -> Result<(Compiled, Vec<String>), String> {
    crate::install();
    let mut prog = Program::new();
    for text in [Some(preamble(cli).as_str()), cli.program.as_deref(), statement].into_iter().flatten() {
        prog.read(text).map_err(|e| e.to_string())?;
    }
    prog.finish().map_err(|e| e.to_string())
}
