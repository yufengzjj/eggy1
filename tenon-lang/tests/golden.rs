//! Snapshots of the `tenon` command (`tests/golden/cases.txt`, `tenon_lang::testing::golden`).

#![forbid(unsafe_code)]

#[test]
fn golden() {
    let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let g = tenon_lang::testing::Golden {
        dir: root.join("tests/golden"),
        root,
        name: "tenon",
        command: || std::process::Command::new(env!("CARGO_BIN_EXE_tenon")),
        cut: None,
    };
    tenon_lang::testing::golden(&g).unwrap_or_else(|e| panic!("{e}"));
}
