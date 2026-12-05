//! Tenon programs compiled to Rust: a checked program (`tenon_lang::Compiled`) lowered to the
//! owned, monomorphic IR (`tenon_lang::ir::compile`) and written as Rust source (`generate`),
//! which calls the language's run-time support `tenon_lang::rt`. The generated module has
//! `pub fn run(cx: &Cx) -> Result<Option<String>, Error>`: the program's value as its `show`
//! writes it, none where it has none.

mod generate;

pub use generate::{HOST, generate};

use tenon_lang::{Compiled, Error, Program};

/// The lints the generated code does not keep to, for the module or crate that holds it.
pub const ALLOW: &str = "unused, unreachable_code, unreachable_patterns, non_snake_case, non_camel_case_types, clippy::all";

/// Reads and checks the program `source`, its imports relative to the current directory.
pub fn read(source: &str) -> Result<Compiled, Error> {
    let mut prog = Program::new();
    prog.read(source)?;
    prog.finish().map(|(c, _)| c)
}

/// The Rust module of the checked program `c`.
pub fn compile(c: &Compiled) -> Result<String, Error> {
    let p = tenon_lang::ir::compile(c)?;
    generate(&p).map_err(Error::new)
}

/// A crate's `main.rs` holding `module`: it runs the program and writes its value to stdout, its
/// error to stderr, as `tenon` does.
pub fn main_source(module: &str) -> String {
    format!(
        "#![allow({ALLOW})]\nmod program {{\n{module}\n}}\n\nfn main() -> std::process::ExitCode {{\n    match tenon_lang::rt::run(&tenon_lang::Options::default(), program::run) {{\n        Ok(v) => {{\n            if let Some(v) = v {{\n                println!(\"{{v}}\");\n            }}\n            std::process::ExitCode::SUCCESS\n        }}\n        Err(e) => {{\n            eprintln!(\"error: {{e}}\");\n            std::process::ExitCode::from(1)\n        }}\n    }}\n}}\n"
    )
}
