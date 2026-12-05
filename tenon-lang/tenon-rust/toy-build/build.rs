//! Compiles the programs of `programs/` on the toy host to Rust, the host declared by its sources
//! alone: no code of the toy runs here.

fn main() {
    tenon_rust::build(&tenon_rust::Build {
        library: "toy",
        sources: &[("sym", "../../tests/toy/sym.tn"), ("toy", "../../tests/toy/toy.tn")],
        opens: &["sym"],
        programs: &[("memo", "programs/memo.tn"), ("steps", "programs/steps.tn"), ("limit", "programs/limit.tn"), ("loops", "programs/loops.tn"), ("globals", "programs/globals.tn"), ("binds", "programs/binds.tn")],
        out: "programs.rs",
    })
    .unwrap_or_else(|e| panic!("{e}"));
}
