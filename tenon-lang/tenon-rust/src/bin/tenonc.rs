//! `tenonc FILE.tn [-o OUT.rs] [--ir] [--main]`: the Rust module of a program (`tenon_rust::compile`),
//! to stdout or `OUT.rs`; `--ir` writes its IR instead, `--main` a crate's `main.rs` that runs it.
//! `tenonc build FILE.tn [-o DIR] [--debug]`: the crate of the program in `DIR` (default `./NAME`,
//! `NAME` the program's module), built by `cargo build --release` (`--debug` without
//! `--release`); the path of its executable to stdout. The program uses std and the sources of
//! libraries it imports (files with `(crate ...)` or `(rust ...)`), each declared by its source.
//! `tenonc tenon FILE.tn ... [--name NAME] [-o DIR] [--debug]`: the crate `NAME` (default
//! `tenon`) in `DIR` (default `./NAME`), built the same way: `tenon` with std and the libraries
//! the files are or import installed, their code registered by `tenon_rust::registration`.
//! `tenonc python FILE.tn ... [--name NAME] [-o DIR] [--debug]`: the same libraries in the Python
//! module `NAME` (default `tenon`; `tenon_py::module`), a crate in `DIR` built by `cargo build`;
//! the module file, copied into `DIR` under the name Python imports, to stdout.
//! A build's compiler errors in a call of a library's Rust function are written as the `extern`
//! item it does not fit and why (`tenon_rust::diagnose`).

#![forbid(unsafe_code)]

use std::path::{Path, PathBuf};
use std::process::ExitCode;

const USAGE: &str = "usage: tenonc FILE.tn [-o OUT.rs] [--ir] [--main]\n       tenonc build FILE.tn [-o DIR] [--debug]\n       tenonc tenon FILE.tn ... [--name NAME] [-o DIR] [--debug]\n       tenonc python FILE.tn ... [--name NAME] [-o DIR] [--debug]";

#[derive(PartialEq)]
enum Command {
    Module,
    Build,
    Tenon,
    Python,
}

fn main() -> ExitCode {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let command = match args.first().map(String::as_str) {
        Some("build") => Command::Build,
        Some("tenon") => Command::Tenon,
        Some("python") => Command::Python,
        _ => Command::Module,
    };
    if command != Command::Module {
        args.remove(0);
    }
    let (mut files, mut out, mut ir, mut main, mut debug) = (Vec::new(), None, false, false, false);
    let mut name = String::from("tenon");
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "-o" => out = it.next().cloned(),
            "--name" if matches!(command, Command::Tenon | Command::Python) => match it.next() {
                Some(n) => name = n.clone(),
                None => {
                    eprintln!("{USAGE}");
                    return ExitCode::from(2);
                }
            },
            "--ir" if command == Command::Module => ir = true,
            "--main" if command == Command::Module => main = true,
            "--debug" if command != Command::Module => debug = true,
            f if !f.starts_with('-') && (files.is_empty() || matches!(command, Command::Tenon | Command::Python)) => files.push(f.to_string()),
            _ => {
                eprintln!("{USAGE}");
                return ExitCode::from(2);
            }
        }
    }
    let Some(file) = files.first().cloned() else {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    };
    let built = match command {
        Command::Build => Some(build_crate(Path::new(&file), out.as_deref(), !debug)),
        Command::Tenon => Some(tenon_crate(&files, &name, out.as_deref(), !debug)),
        Command::Python => Some(python_crate(&files, &name, out.as_deref(), !debug)),
        Command::Module => None,
    };
    if let Some(built) = built {
        return match built {
            Ok(exe) => {
                println!("{}", exe.display());
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("error: {e}");
                ExitCode::from(1)
            }
        };
    }
    match run(&file, ir, main) {
        Ok(text) => match out {
            Some(o) => match std::fs::write(&o, text) {
                Ok(()) => ExitCode::SUCCESS,
                Err(e) => {
                    eprintln!("error: cannot write {o}: {}", e.kind());
                    ExitCode::from(1)
                }
            },
            None => {
                print!("{text}");
                ExitCode::SUCCESS
            }
        },
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::from(1)
        }
    }
}

/// The program in the file `file` read and checked, with std and the libraries whose sources it
/// imports installed, and its module.
fn read(file: &str) -> Result<(tenon_lang::Compiled, String), String> {
    let path = Path::new(file);
    let mut libs = vec![tenon_lang::std::library()];
    libs.extend(tenon_rust::file_libraries(path).map_err(|e| e.to_string())?);
    tenon_lang::install(libs).map_err(|e| e.to_string())?;
    let text = std::fs::read_to_string(path).map_err(|e| format!("cannot read {file}: {}", e.kind()))?;
    let mut prog = tenon_lang::Program::of_file(path).map_err(|e| e.to_string())?;
    let source = std::env::current_dir().ok();
    if let Some(dir) = path.parent().filter(|d| !d.as_os_str().is_empty()) {
        std::env::set_current_dir(dir).map_err(|e| format!("cannot enter {}: {}", dir.display(), e.kind()))?;
    }
    let read = prog.read(text).and_then(|_| prog.finish());
    if let Some(d) = source {
        let _ = std::env::set_current_dir(d);
    }
    let (c, _) = read.map_err(|e| e.to_string())?;
    let module = path.file_name().map(|n| n.to_string_lossy().trim_end_matches(".tn").to_string()).unwrap_or_default();
    Ok((c, module))
}

fn run(file: &str, ir: bool, main: bool) -> Result<String, String> {
    let (c, _) = read(file)?;
    if ir {
        let p = tenon_lang::ir::compile(&c).map_err(|e| e.to_string())?;
        return Ok(tenon_lang::ir::dump(&p));
    }
    let module = tenon_rust::compile(&c).map_err(|e| e.to_string())?;
    Ok(match main {
        true => tenon_rust::main_source(&module),
        false => module,
    })
}

/// Writes the crate of the program in `file` to `out` (default `./NAME`) and builds it; gives the
/// path of its executable.
fn build_crate(file: &Path, out: Option<&str>, release: bool) -> Result<PathBuf, String> {
    let (c, name) = read(&file.to_string_lossy())?;
    let module = tenon_rust::compile(&c).map_err(|e| e.to_string())?;
    cargo_build(&name, out, &Kind::Bin(tenon_rust::main_source(&module)), release)
}

/// Writes the crate `name`, `tenon` with the libraries the files `files` are or import, to `out`
/// (default `./NAME`) and builds it; gives the path of its executable.
fn tenon_crate(files: &[String], name: &str, out: Option<&str>, release: bool) -> Result<PathBuf, String> {
    if name.is_empty() || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_') {
        return Err(format!("--name {name}: a package's name is ASCII letters, digits, - and _"));
    }
    let (items, libs) = registered(files)?;
    let main = format!(
        "#![allow({})]\n\n{items}fn main() -> std::process::ExitCode {{\n    let args: Vec<String> = std::env::args().skip(1).collect();\n    tenon_lang::shell::main(vec![{libs}], &args)\n}}\n",
        tenon_rust::ALLOW
    );
    cargo_build(name, out, &Kind::Bin(main), release)
}

/// Writes the crate `name`, the Python module `name` with the libraries the files `files` are or
/// import, to `out` (default `./NAME`) and builds it; gives the path of the module file, copied
/// into `out`.
fn python_crate(files: &[String], name: &str, out: Option<&str>, release: bool) -> Result<PathBuf, String> {
    let ident = name.chars().next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_') && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
    if !ident {
        return Err(format!("--name {name}: a Python module's name is ASCII letters, digits and _, not starting with a digit"));
    }
    let (items, libs) = registered(files)?;
    let lib = format!(
        "#![allow({})]\n\nuse pyo3::prelude::*;\n\n{items}#[pymodule]\n#[pyo3(name = \"{name}\")]\nfn py_module(m: &Bound<'_, PyModule>) -> PyResult<()> {{\n    tenon_py::module(m, || vec![{libs}])\n}}\n",
        tenon_rust::ALLOW
    );
    cargo_build(name, out, &Kind::Python(lib), release)
}

/// The registration of the libraries the files `files` are or import, installed here: its items
/// (`library_M()` per library) and the expression of every library to install, std first.
fn registered(files: &[String]) -> Result<(String, String), String> {
    let mut found: Vec<tenon_lang::LibraryFile> = Vec::new();
    for f in files {
        for l in tenon_lang::library_files(Path::new(f)).map_err(|e| e.to_string())? {
            if !found.iter().any(|x| x.path == l.path) {
                found.push(l);
            }
        }
    }
    if found.is_empty() {
        return Err(format!("{} declare and import no library source (a file with (crate ...) or (rust ...))", files.join(" ")));
    }
    let texts: Vec<String> = found.iter().map(|f| f.text.replace("\r\n", "\n")).collect();
    let mut libs = vec![tenon_lang::std::library()];
    for (f, text) in found.iter().zip(&texts) {
        let module: &'static str = f.module.clone().leak();
        let mut lib = tenon_lang::Library::declared(module);
        lib.source_file(module, &f.path, text.clone().leak());
        libs.push(lib);
    }
    tenon_lang::install(libs).map_err(|e| e.to_string())?;
    let sources: Vec<tenon_rust::Source> = found.iter().zip(&texts).map(|(f, text)| tenon_rust::Source { module: &f.module, file: &f.path, text }).collect();
    let items = tenon_rust::registration(&sources).map_err(|e| e.to_string())?;
    let calls: Vec<String> = std::iter::once("tenon_lang::std::library()".to_string()).chain(found.iter().map(|f| format!("library_{}()", f.module))).collect();
    Ok((items, calls.join(", ")))
}

/// What a crate builds: an executable from its `main.rs`, or a Python module from its `lib.rs`.
enum Kind {
    Bin(String),
    Python(String),
}

/// Writes the crate `name` of the kind `kind` to `out` (default `./NAME`) and builds it; gives the
/// path of its executable, or of its Python module copied into `out`.
fn cargo_build(name: &str, out: Option<&str>, kind: &Kind, release: bool) -> Result<PathBuf, String> {
    let dir = PathBuf::from(out.unwrap_or(name));
    std::fs::create_dir_all(dir.join("src")).map_err(|e| format!("cannot make {}: {}", dir.join("src").display(), e.kind()))?;
    let manifest = manifest(name, &tenon_lang::installed().crates(), kind)?;
    write(&dir.join("Cargo.toml"), &manifest)?;
    match kind {
        Kind::Bin(main) => write(&dir.join("src").join("main.rs"), main)?,
        Kind::Python(lib) => {
            write(&dir.join("src").join("lib.rs"), lib)?;
            write(&dir.join("build.rs"), "fn main() {\n    pyo3_build_config::add_extension_module_link_args();\n}\n")?;
            let project = format!(
                "[build-system]\nrequires = [\"maturin>=1.8,<2\"]\nbuild-backend = \"maturin\"\n\n[project]\nname = \"{name}\"\nversion = \"0.1.0\"\nrequires-python = \">=3.8\"\n\n[tool.maturin]\nmodule-name = \"{name}\"\n"
            );
            write(&dir.join("pyproject.toml"), &project)?;
        }
    }
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    let mut cmd = std::process::Command::new(&cargo);
    cmd.args(["build", "--message-format=json"]).current_dir(&dir).stdout(std::process::Stdio::piped()).stderr(std::process::Stdio::piped());
    if release {
        cmd.arg("--release");
    }
    let mut child = cmd.spawn().map_err(|e| format!("cannot run {cargo}: {}", e.kind()))?;
    // Cargo's count of the compiler's errors is not the count of those written below.
    let progress = child.stderr.take().map(|err| {
        std::thread::spawn(move || {
            for line in std::io::BufRead::lines(std::io::BufReader::new(err)).map_while(Result::ok) {
                if !line.starts_with("error: could not compile") {
                    eprintln!("{line}");
                }
            }
        })
    });
    let built = child.wait_with_output().map_err(|e| format!("cannot run {cargo}: {}", e.kind()))?;
    if let Some(p) = progress {
        let _ = p.join();
    }
    let (src, text) = match kind {
        Kind::Bin(main) => ("main.rs", main),
        Kind::Python(lib) => ("lib.rs", lib),
    };
    let (messages, errors) = tenon_rust::diagnose::diagnose(&String::from_utf8_lossy(&built.stdout), &dir.join("src").join(src), text);
    eprint!("{messages}");
    if !built.status.success() {
        return Err(match errors {
            0 => format!("cargo build of {} failed", dir.display()),
            n => format!("cargo build of {} failed: {n} error{}", dir.display(), if n == 1 { "" } else { "s" }),
        });
    }
    let target = match std::env::var_os("CARGO_TARGET_DIR") {
        Some(t) => dir.join(t),
        None => dir.join("target"),
    };
    let built = target.join(if release { "release" } else { "debug" });
    let made = match kind {
        Kind::Bin(_) => built.join(format!("{name}{}", std::env::consts::EXE_SUFFIX)),
        Kind::Python(_) => {
            let lib = built.join(format!("{}{name}{}", std::env::consts::DLL_PREFIX, std::env::consts::DLL_SUFFIX));
            let module = dir.join(if cfg!(windows) { format!("{name}.pyd") } else { format!("{name}.abi3.so") });
            std::fs::copy(&lib, &module).map_err(|e| format!("cannot copy {} to {}: {}", lib.display(), module.display(), e.kind()))?;
            module
        }
    };
    Ok(std::fs::canonicalize(&made).map(|p| plain(&p)).unwrap_or(made))
}

fn write(path: &Path, text: &str) -> Result<(), String> {
    std::fs::write(path, text).map_err(|e| format!("cannot write {}: {}", path.display(), e.kind()))
}

/// The `Cargo.toml` of the crate `name` of the kind `kind`: `tenon-lang` (and for a Python module
/// `tenon-py`) from the tree this `tenonc` was built from, and the packages the libraries'
/// `(crate ...)` items name.
fn manifest(name: &str, crates: &[tenon_lang::Crate], kind: &Kind) -> Result<String, String> {
    let lang = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let lang = std::fs::canonicalize(&lang).map(|p| plain(&p)).unwrap_or(lang);
    let mut deps = format!("tenon-lang = {{ path = {}, default-features = false }}\n", toml_str(&lang.to_string_lossy()));
    let mut written: Vec<&tenon_lang::Crate> = Vec::new();
    for c in crates {
        if let Some(w) = written.iter().find(|w| w.name == c.name) {
            if (&w.version, &w.path) != (&c.version, &c.path) {
                return Err(format!("crate \"{}\" is declared differently by {} and {}", c.name, w.module, c.module));
            }
            continue;
        }
        written.push(c);
        let mut fields = Vec::new();
        if let Some(p) = &c.path {
            let p = std::fs::canonicalize(p).map(|p| plain(&p)).map_err(|e| format!("crate \"{}\" of {}: @path {}: {}", c.name, c.module, p.display(), e.kind()))?;
            fields.push(format!("path = {}", toml_str(&p.to_string_lossy())));
        }
        if let Some(v) = &c.version {
            fields.push(format!("version = {}", toml_str(v)));
        }
        deps += &format!("{} = {{ {} }}\n", toml_str(&c.name), fields.join(", "));
    }
    let mut lib = String::new();
    if let Kind::Python(_) = kind {
        let py = toml_str(&lang.join("tenon-py").to_string_lossy());
        deps += &format!("tenon-py = {{ path = {py}, default-features = false, features = [\"extension-module\"] }}\npyo3 = {{ version = \"0.29\", features = [\"abi3-py38\"] }}\n");
        lib = format!("[lib]\nname = \"{name}\"\ncrate-type = [\"cdylib\"]\n\n[build-dependencies]\npyo3-build-config = \"0.29\"\n\n");
    }
    Ok(format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n{lib}[dependencies]\n{deps}\n[profile.release]\nlto = \"thin\"\n\n[workspace]\n"))
}

/// A TOML basic string of `s`.
fn toml_str(s: &str) -> String {
    let mut out = String::from('"');
    for c in s.chars() {
        match c {
            '"' => out += "\\\"",
            '\\' => out += "\\\\",
            c if c.is_control() => out += &format!("\\u{:04x}", c as u32),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// `p` without Windows' `\\?\` prefix, which `canonicalize` gives and Cargo does not read.
fn plain(p: &Path) -> PathBuf {
    let s = p.to_string_lossy();
    match s.strip_prefix(r"\\?\") {
        Some(rest) if !rest.starts_with("UNC") => PathBuf::from(rest),
        _ => p.to_path_buf(),
    }
}
