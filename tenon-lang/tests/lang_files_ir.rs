//! `lang_files` with the programs that call no host's built-in run by the code made from the IR
//! (`TENON_IR=1`), until it replaces the closure compilation.

mod toy;

use std::process::ExitCode;

fn main() -> ExitCode {
    // SAFETY: no other thread runs yet.
    unsafe { std::env::set_var("TENON_IR", std::env::var("TENON_IR").ok().filter(|m| !m.is_empty()).unwrap_or_else(|| "1".into())) };
    let dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let child = std::env::args().any(|a| a == "--run-file");
    let dirs = if child { &["tests/lang"][..] } else { &["tests/lang", "tests/bench"][..] };
    let results: Vec<ExitCode> = dirs.iter().map(|d| {
        tenon_lang::testing::lang_files(&tenon_lang::testing::LangFiles {
            dir: dir.join(d),
            libs: || vec![toy::library()],
            show_obj: tenon_lang::Obj::show,
        })
    }).collect();
    match results.iter().all(|r| *r == ExitCode::SUCCESS) {
        true => ExitCode::SUCCESS,
        false => ExitCode::FAILURE,
    }
}
