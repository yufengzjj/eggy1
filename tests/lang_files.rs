//! The language files of `tests/lang/` (`tenon_lang::testing::lang_files`) with mba installed, a
//! term written as its egglog form.

fn main() -> std::process::ExitCode {
    tenon_lang::testing::lang_files(&tenon_lang::testing::LangFiles {
        dir: std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/lang"),
        libs: || vec![tenon_lang::std::library(), eggy1::builtin_passes::library()],
        show_obj: |o| o.get::<eggy1::cand::Cand>().map_or_else(|| o.show(), |c| c.term().to_string()),
    })
}
