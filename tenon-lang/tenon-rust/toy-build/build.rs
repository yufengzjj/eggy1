//! Compiles the programs of `programs/` on the toy host to Rust, the host declared by its sources
//! alone: no code of the toy runs here.

#![forbid(unsafe_code)]

fn main() {
    let toy = tenon_rust::declared("toy", &[("sym", "../../tests/toy/sym.tn"), ("toy", "../../tests/toy/toy.tn")], &["sym"]);
    toy.and_then(|toy| {
        tenon_rust::build(tenon_rust::Build {
            libraries: vec![tenon_lang::std::library(), toy],
            programs: &[("memo", "programs/memo.tn"), ("steps", "programs/steps.tn"), ("limit", "programs/limit.tn"), ("loops", "programs/loops.tn"), ("globals", "programs/globals.tn"), ("binds", "programs/binds.tn"), ("words", "programs/words.tn")],
            out: "programs.rs",
            registration: None,
        })
    })
    .unwrap_or_else(|e| panic!("{e}"));
}
