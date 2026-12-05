//! Compiles the program the command line runs (`src/command.tn`) on mba to Rust, mba declared
//! by its sources alone: no code of eggy1 runs here.

fn main() {
    tenon_rust::build(&tenon_rust::Build {
        library: "mba",
        sources: &[("term", "src/term.tn"), ("mba", "src/mba.tn")],
        opens: &["term"],
        programs: &[("command", "src/command.tn")],
        out: "compiled.rs",
    })
    .unwrap_or_else(|e| panic!("{e}"));
}
