//! The command line `tenon`, for any set of libraries: `tenon FILE`, `tenon -e SOURCE` or `tenon -`
//! (the program from stdin).

use crate::{Library, Options, Program, Ran, execute, install};
use std::process::ExitCode;

/// Installs `libs` and runs the program `args` name (the command line without the program's
/// name): a file is the module its name without `.tn` names and its imports are relative to
/// its directory; the others are module `program`, their imports relative to the current
/// directory. Warnings and errors go to stderr, the program's value to stdout.
pub fn main(libs: Vec<Library>, args: &[String]) -> ExitCode {
    if let Err(e) = install(libs) {
        eprintln!("error: {e}");
        return ExitCode::from(1);
    }
    let mut prog = Program::new();
    let text = match args {
        [flag, source] if flag == "-e" => source.clone(),
        [dash] if dash == "-" => {
            let mut t = String::new();
            if let Err(e) = std::io::Read::read_to_string(&mut std::io::stdin(), &mut t) {
                eprintln!("error: cannot read stdin: {}", e.kind());
                return ExitCode::from(1);
            }
            t
        }
        [file] if !file.starts_with('-') => {
            let path = std::path::Path::new(file);
            let t = match std::fs::read_to_string(path) {
                Ok(t) => t,
                Err(e) => {
                    eprintln!("error: cannot read {}: {}", path.display(), e.kind());
                    return ExitCode::from(1);
                }
            };
            prog = match Program::of_file(path) {
                Ok(p) => p,
                Err(e) => {
                    eprintln!("error: {e}");
                    return ExitCode::from(1);
                }
            };
            if let Some(dir) = path.parent().filter(|d| !d.as_os_str().is_empty())
                && let Err(e) = std::env::set_current_dir(dir)
            {
                eprintln!("error: cannot enter {}: {}", dir.display(), e.kind());
                return ExitCode::from(1);
            }
            t
        }
        _ => {
            eprintln!("usage: tenon FILE.tn | tenon -e SOURCE | tenon -");
            return ExitCode::from(2);
        }
    };
    let (compiled, warnings) = match prog.read(&text).and_then(|_| prog.finish()) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(1);
        }
    };
    for w in warnings {
        eprintln!("warning: {w}");
    }
    match execute(&compiled, &Options::default()) {
        Ok(Ran { written, .. }) => {
            if let Some(v) = written {
                println!("{v}");
            }
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::from(1)
        }
    }
}
