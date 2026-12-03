//! The language files of `tests/lang/` (`tenon_lang::testing::lang_files`) with the toy host
//! installed.

mod toy;

fn main() -> std::process::ExitCode {
    tenon_lang::testing::lang_files(&tenon_lang::testing::LangFiles {
        dir: std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/lang"),
        libs: || vec![toy::library()],
        show_obj: tenon_lang::Obj::show,
    })
}
