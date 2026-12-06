//! The language files of `tests/lang/` and the benchmark programs of `tests/bench/` at their
//! small sizes (`tenon_lang::testing::lang_files`) with the toy host installed.

mod toy;

use std::process::ExitCode;

fn main() -> ExitCode {
    let dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let child = std::env::args().any(|a| a == "--run-file");
    let dirs = if child { &["tests/lang"][..] } else { &["tests/lang", "tests/bench"][..] };
    let results: Vec<ExitCode> = dirs.iter().map(|d| {
        tenon_lang::testing::lang_files(&tenon_lang::testing::LangFiles {
            dir: dir.join(d),
            libs: || vec![tenon_lang::std::library(), toy::library()],
            show_obj: tenon_lang::Obj::show,
        })
    }).collect();
    match results.iter().all(|r| *r == ExitCode::SUCCESS) {
        true => ExitCode::SUCCESS,
        false => ExitCode::FAILURE,
    }
}
