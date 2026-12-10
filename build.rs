//! Compiles the program the command line runs (`src/command.tn`) on mba to Rust and writes the
//! code registering mba's items (`builtin_passes::library`), mba declared by its sources alone:
//! no code of eggy1 runs here.

fn main() {
    let mba = tenon_rust::declared("mba", &[("term", "src/term.tn"), ("mba", "src/mba.tn")], &["term"]);
    mba.and_then(|mba| {
        tenon_rust::build(tenon_rust::Build {
            libraries: vec![tenon_lang::std::library(), mba],
            programs: &[("command", "src/command.tn")],
            out: "compiled.rs",
            registration: Some((&["term", "mba"], "registered.rs")),
        })
    })
    .unwrap_or_else(|e| panic!("{e}"));
}
