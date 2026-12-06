//! Tenon programs compiled to Rust: a checked program (`tenon_lang::Compiled`) lowered to the
//! owned, monomorphic IR (`tenon_lang::ir::compile`) and written as Rust source (`generate`),
//! which calls the language's run-time support `tenon_lang::rt` and the hosts' Rust functions.
//! The generated module has `pub fn run(cx: &Cx) -> Result<Option<String>, Error>`: the
//! program's value as its `show` writes it, none where it has none; `run_with(cx, &settings)`,
//! the `Settings` giving global variables of a type carried by `word` or `str` values their
//! definitions bind in place of their right sides; and `global(full)`, a global variable hosts read. A host's
//! `build.rs` makes the modules of its programs with `build`.

mod generate;

pub use generate::generate;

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

/// What a host's `build.rs` compiles to Rust (`build`): its library, declared by its sources
/// alone (`Library::declared`: no host code runs in `build.rs`), and the programs on it.
pub struct Build<'a> {
    /// The library's name.
    pub library: &'static str,
    /// Its sources: each module and the path of its file, relative to the package's root.
    pub sources: &'a [(&'static str, &'a str)],
    /// The modules of its sources every program opens.
    pub opens: &'a [&'static str],
    /// The programs: the name of the Rust module each becomes and the path of its file.
    pub programs: &'a [(&'a str, &'a str)],
    /// The file of `OUT_DIR` the modules are written to, which the crate `include!`s.
    pub out: &'a str,
}

/// Reads and checks each program of `b` with its library installed as declared, and writes its
/// Rust module (`pub mod NAME`, with `run`) to `OUT_DIR/OUT`; the generated code calls the
/// library's Rust functions by the paths its sources declare, `crate::` the crate built.
pub fn build(b: &Build) -> Result<(), Error> {
    let read = |path: &str| -> Result<&'static str, Error> {
        println!("cargo:rerun-if-changed={path}");
        let text = std::fs::read_to_string(path).map_err(|e| Error::new(format!("cannot read {path}: {}", e.kind())))?;
        Ok(Box::leak(text.replace("\r\n", "\n").into_boxed_str()))
    };
    let mut lib = tenon_lang::Library::declared(b.library);
    for (module, path) in b.sources {
        lib.source(module, read(path)?, "");
    }
    for module in b.opens {
        lib.opens(module);
    }
    tenon_lang::install(vec![lib])?;
    let mut out = String::new();
    for (name, path) in b.programs {
        let c = self::read(read(path)?).map_err(|e| Error::new(format!("{path}: {e}")))?;
        let module = compile(&c).map_err(|e| Error::new(format!("{path}: {e}")))?;
        out += &format!("#[allow({ALLOW})]\npub mod {name} {{\n{module}\n}}\n\n");
    }
    let dir = std::env::var("OUT_DIR").map_err(|_| Error::new("OUT_DIR is not set: build runs in a build script"))?;
    let file = std::path::Path::new(&dir).join(b.out);
    std::fs::write(&file, out).map_err(|e| Error::new(format!("cannot write {}: {}", file.display(), e.kind())))
}
