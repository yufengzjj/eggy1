//! `tenonc FILE.tn [-o OUT.rs] [--ir] [--main]`: the Rust module of a program that uses the
//! language's modules alone (`tenon_rust::compile`), to stdout or `OUT.rs`; `--ir` writes its IR
//! instead, `--main` a crate's `main.rs` that runs it.

#![forbid(unsafe_code)]

use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (mut file, mut out, mut ir, mut main) = (None, None, false, false);
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "-o" => out = it.next().cloned(),
            "--ir" => ir = true,
            "--main" => main = true,
            f if !f.starts_with('-') && file.is_none() => file = Some(f.to_string()),
            _ => {
                eprintln!("usage: tenonc FILE.tn [-o OUT.rs] [--ir] [--main]");
                return ExitCode::from(2);
            }
        }
    }
    let Some(file) = file else {
        eprintln!("usage: tenonc FILE.tn [-o OUT.rs] [--ir] [--main]");
        return ExitCode::from(2);
    };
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

fn run(file: &str, ir: bool, main: bool) -> Result<String, String> {
    tenon_lang::install(vec![tenon_lang::std::library()]).map_err(|e| e.to_string())?;
    let path = std::path::Path::new(file);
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
