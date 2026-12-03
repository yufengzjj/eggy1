//! Snapshots of eggy1's command lines (`tests/golden/cases.txt`, `tenon_lang::testing::golden`).

#[test]
fn golden() {
    let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let g = tenon_lang::testing::Golden {
        dir: root.join("tests/golden"),
        root,
        name: "eggy1",
        command: || std::process::Command::new(env!("CARGO_BIN_EXE_eggy1")),
        cut: Some("time limit reached"),
    };
    tenon_lang::testing::golden(&g).unwrap_or_else(|e| panic!("{e}"));
}
