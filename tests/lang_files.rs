//! The language files of `tests/lang/` (`tenon_lang::testing::lang_files`) with mba installed.

fn main() -> std::process::ExitCode {
    tenon_lang::testing::lang_files(&tenon_lang::testing::LangFiles {
        dir: std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/lang"),
        libs: || vec![tenon_std::library(), eggy1::builtin_passes::library()],
        naive: false,
    })
}
