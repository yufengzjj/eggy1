//! `lang_files` with every program run by the code made from the IR (`TENON_IR=all`), until it
//! replaces the closure compilation.

fn main() -> std::process::ExitCode {
    // SAFETY: no other thread runs yet.
    unsafe { std::env::set_var("TENON_IR", "all") };
    tenon_lang::testing::lang_files(&tenon_lang::testing::LangFiles {
        dir: std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/lang"),
        libs: || vec![eggy1::builtin_passes::library()],
        show_obj: |o| o.get::<eggy1::cand::Cand>().map_or_else(|| o.show(), |c| c.term().to_string()),
    })
}
