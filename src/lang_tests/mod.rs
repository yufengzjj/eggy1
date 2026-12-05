//! Tests of mba's library through the public interface of `tenon_lang`: its declarations, its
//! variables, the command line's program and the passes' behaviour in programs.

mod builtins;
mod compiled;
mod elab;
mod eval;
mod passes;

/// The value of the program `source` after `(import "mba")`, as its `show` writes it.
fn value(source: &str) -> Result<Option<String>, String> {
    crate::install();
    let ran = tenon_lang::execute(&read(source)?, &tenon_lang::Options::default());
    ran.map(|r| r.written).map_err(|e| e.to_string())
}

/// The program `source` after `(import "mba")`, read and checked.
fn read(source: &str) -> Result<tenon_lang::Compiled, String> {
    crate::install();
    let mut prog = tenon_lang::Program::new();
    prog.read(&format!("(import \"mba\")\n{source}")).map_err(|e| e.to_string())?;
    prog.finish().map(|(c, _)| c).map_err(|e| e.to_string())
}

/// The elements of the list the program `source` gives after `(import "mba")`.
fn elems(source: &str) -> Vec<tenon_lang::Value> {
    let ran = tenon_lang::execute(&read(source).unwrap(), &tenon_lang::Options::default()).unwrap_or_else(|e| panic!("{source}: {e}"));
    ran.value.expect("a value").into_elems()
}
