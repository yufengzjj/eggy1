//! `tenonc FILE.tn [-o OUT.rs] [--ir] [--main]`: the Rust module of a program (`tenon_rust::compile`),
//! to stdout or `OUT.rs`; `--ir` writes its IR instead, `--main` a crate's `main.rs` that runs it.
//! `tenonc build FILE.tn [-o DIR] [--debug]`: the crate of the program in `DIR` (default `./NAME`,
//! `NAME` the program's module), built by `cargo build --release` (`--debug` without
//! `--release`); the path of its executable to stdout. The program uses std and the sources of
//! libraries it imports (files with `(crate ...)` or `(rust ...)`), each declared by its source.

#![forbid(unsafe_code)]

use std::path::{Path, PathBuf};
use std::process::ExitCode;

const USAGE: &str = "usage: tenonc FILE.tn [-o OUT.rs] [--ir] [--main]\n       tenonc build FILE.tn [-o DIR] [--debug]";

fn main() -> ExitCode {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let build = args.first().is_some_and(|a| a == "build");
    if build {
        args.remove(0);
    }
    let (mut file, mut out, mut ir, mut main, mut debug) = (None, None, false, false, false);
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "-o" => out = it.next().cloned(),
            "--ir" if !build => ir = true,
            "--main" if !build => main = true,
            "--debug" if build => debug = true,
            f if !f.starts_with('-') && file.is_none() => file = Some(f.to_string()),
            _ => {
                eprintln!("{USAGE}");
                return ExitCode::from(2);
            }
        }
    }
    let Some(file) = file else {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    };
    if build {
        return match build_crate(Path::new(&file), out.as_deref(), !debug) {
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
    let dir = PathBuf::from(out.unwrap_or(&name));
    std::fs::create_dir_all(dir.join("src")).map_err(|e| format!("cannot make {}: {}", dir.join("src").display(), e.kind()))?;
    let manifest = manifest(&name, &tenon_lang::installed().crates())?;
    write(&dir.join("Cargo.toml"), &manifest)?;
    write(&dir.join("src").join("main.rs"), &tenon_rust::main_source(&module))?;
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    let mut cmd = std::process::Command::new(&cargo);
    cmd.arg("build").current_dir(&dir).stdout(std::io::stderr());
    if release {
        cmd.arg("--release");
    }
    let status = cmd.status().map_err(|e| format!("cannot run {cargo}: {}", e.kind()))?;
    if !status.success() {
        return Err(format!("cargo build of {} failed", dir.display()));
    }
    let target = match std::env::var_os("CARGO_TARGET_DIR") {
        Some(t) => dir.join(t),
        None => dir.join("target"),
    };
    let exe = target.join(if release { "release" } else { "debug" }).join(format!("{name}{}", std::env::consts::EXE_SUFFIX));
    Ok(std::fs::canonicalize(&exe).map(|p| plain(&p)).unwrap_or(exe))
}

fn write(path: &Path, text: &str) -> Result<(), String> {
    std::fs::write(path, text).map_err(|e| format!("cannot write {}: {}", path.display(), e.kind()))
}

/// The `Cargo.toml` of the crate `name`: `tenon-lang` from the tree this `tenonc` was built from,
/// and the packages the libraries' `(crate ...)` items name.
fn manifest(name: &str, crates: &[tenon_lang::Crate]) -> Result<String, String> {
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
    Ok(format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\n{deps}\n[profile.release]\nlto = \"thin\"\n\n[workspace]\n"))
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
