//! The language files of `tests/lang/` (`pipe_lang::testing::lang_files`) with std alone.

fn main() -> std::process::ExitCode {
    pipe_lang::testing::lang_files(&pipe_lang::testing::LangFiles {
        dir: std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/lang"),
        libs: Vec::new,
        show_obj: pipe_lang::Obj::show,
    })
}
