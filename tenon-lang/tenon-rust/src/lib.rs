//! Tenon programs compiled to Rust: a checked program (`tenon_lang::Compiled`) lowered to the
//! owned, monomorphic IR (`tenon_lang::ir::compile`) and written as Rust source (`generate`),
//! which calls the language's run-time support `tenon_lang::rt` and the hosts' Rust functions.
//! The generated module has `pub fn run(cx: &Cx) -> Result<Option<String>, Error>`: the
//! program's value as its `show` writes it, none where it has none; `run_with(cx, &settings)`,
//! the `Settings` giving global variables of a type carried by `word` or `str` values their
//! definitions bind in place of their right sides; and `global(full)`, a global variable hosts read. A host's
//! `build.rs` makes the modules of its programs with `build`.

#![forbid(unsafe_code)]

pub mod diagnose;
mod generate;

pub use generate::{Source, generate, host_registration, registration};

use tenon_lang::{Compiled, Error, Library, Program, Text};

/// The lints the generated code does not keep to, for the module or crate that holds it.
pub const ALLOW: &str = "unused, unreachable_code, unreachable_patterns, non_snake_case, non_camel_case_types, clippy::all";

/// Reads and checks the program `source` (a `String` moved in, a `&'static str` borrowed), its
/// imports relative to the current directory.
pub fn read(source: impl Into<Text>) -> Result<Compiled, Error> {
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

/// What a host's `build.rs` compiles to Rust (`build`): the libraries the programs are checked
/// with, and the programs.
pub struct Build<'a> {
    /// The libraries installed, in order: `tenon_lang::std::library()` where the programs use
    /// std, a host's own declared by its sources alone (`declared`: no host code runs in
    /// `build.rs`).
    pub libraries: Vec<Library>,
    /// The programs: the name of the Rust module each becomes and the path of its file.
    pub programs: &'a [(&'a str, &'a str)],
    /// The file of `OUT_DIR` the modules are written to, which the crate `include!`s.
    pub out: &'a str,
    /// The modules of a library of the host's own and the file of `OUT_DIR` its registration
    /// (`host_registration`) is written to, which the crate `include!`s where it builds the
    /// library.
    pub registration: Option<(&'a [&'a str], &'a str)>,
}

/// The library `name` declared by its sources alone (`Library::declared`): each module and the
/// path of its file, relative to the package's root; `opens` the modules every program opens.
pub fn declared(name: &'static str, sources: &[(&'static str, &str)], opens: &[&'static str]) -> Result<Library, Error> {
    let mut lib = Library::declared(name);
    for (module, path) in sources {
        lib.source(module, read_file(path)?.leak(), "");
    }
    for module in opens {
        lib.opens(module);
    }
    Ok(lib)
}

/// The libraries of the sources of libraries the program in the file `path` imports
/// (`tenon_lang::library_files`, not `path` itself), each declared by its source alone, named by
/// its module, in the order they are installed after std.
pub fn file_libraries(path: &std::path::Path) -> Result<Vec<Library>, Error> {
    let root = std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    let files = tenon_lang::library_files(path)?;
    Ok(files
        .into_iter()
        .filter(|f| f.path != root)
        .map(|f| {
            let module: &'static str = f.module.leak();
            let text = match f.text.contains('\r') {
                true => f.text.replace("\r\n", "\n"),
                false => f.text,
            };
            let mut lib = Library::declared(module);
            lib.source_file(module, &f.path, text.leak());
            lib
        })
        .collect())
}

/// The text of the file `path`, which the build script is run again for when it changes.
fn read_file(path: &str) -> Result<String, Error> {
    println!("cargo:rerun-if-changed={path}");
    let text = std::fs::read_to_string(path).map_err(|e| Error::new(format!("cannot read {path}: {}", e.kind())))?;
    Ok(match text.contains('\r') {
        true => text.replace("\r\n", "\n"),
        false => text,
    })
}

/// Reads and checks each program of `b` with its libraries installed, and writes its Rust module
/// (`pub mod NAME`, with `run`) to `OUT_DIR/OUT`, and the registration of the host's library where
/// `b` asks for it; the generated code calls the libraries' Rust functions by the paths their
/// sources declare, `crate::` the crate built.
pub fn build(b: Build) -> Result<(), Error> {
    tenon_lang::install(b.libraries)?;
    let mut out = String::new();
    for (name, path) in b.programs {
        let c = self::read(read_file(path)?).map_err(|e| Error::new(format!("{path}: {e}")))?;
        let module = compile(&c).map_err(|e| Error::new(format!("{path}: {e}")))?;
        out += &format!("#[allow({ALLOW})]\npub mod {name} {{\n{module}\n}}\n\n");
    }
    let dir = std::env::var("OUT_DIR").map_err(|_| Error::new("OUT_DIR is not set: build runs in a build script"))?;
    let write = |name: &str, text: String| {
        let file = std::path::Path::new(&dir).join(name);
        std::fs::write(&file, text).map_err(|e| Error::new(format!("cannot write {}: {}", file.display(), e.kind())))
    };
    if let Some((modules, file)) = b.registration {
        write(file, host_registration(modules).map_err(Error::new)?)?;
    }
    write(b.out, out)
}
