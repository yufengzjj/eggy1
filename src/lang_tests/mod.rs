//! Tests of the language with mba: what programs read, print and do, through the public
//! interface of `tenon_lang`.

mod builtins;
mod defs;
mod elab;
mod eval;
mod passes;
mod run;
mod tuples;

use crate::passes::Passes;

/// The program of `(def (probe probe_in:IN) probe_in | s)` after `(import "mba")`.
fn probe_on(input: &str, s: &str) -> Result<Passes, String> {
    Passes::parse(&format!("(def (probe probe_in:{input}) probe_in |\n{s}\n)"))
}

/// The pipeline `s` on `input`, read with the names `mba.tn` defines and written back; the
/// text read again gives the same program.
fn written_on(input: &str, s: &str) -> Result<String, String> {
    let p = probe_on(input, s)?;
    let text = p.def_body("program.probe").expect("the def probe").text();
    let again = probe_on(input, &text).unwrap_or_else(|e| panic!("{s} written {text}: {e}"));
    assert_eq!(again.def_body("program.probe").unwrap().text(), text, "{s}");
    assert!(again == p || text != s, "{s}: written as read, it reads back to the same program");
    Ok(text)
}

/// `written_on` a term.
fn written(s: &str) -> Result<String, String> {
    written_on("term", s)
}

/// `written_on` a list of terms.
fn written_list(s: &str) -> Result<String, String> {
    written_on("[term]", s)
}

/// Asserts that `a` and `b`, pipelines on a term, are read alike: written back the same.
fn same(a: &str, b: &str) {
    assert_eq!(written(a).unwrap_or_else(|e| panic!("{a}: {e}")), written(b).unwrap_or_else(|e| panic!("{b}: {e}")), "{a}");
}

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
