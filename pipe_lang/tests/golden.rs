//! Snapshots of the `pipe` command (`tests/golden/cases.txt`, `pipe_lang::testing::golden`).

#[test]
fn golden() {
    let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let g = pipe_lang::testing::Golden {
        dir: root.join("tests/golden"),
        root,
        name: "pipe",
        command: || std::process::Command::new(env!("CARGO_BIN_EXE_pipe")),
        cut: None,
    };
    pipe_lang::testing::golden(&g).unwrap_or_else(|e| panic!("{e}"));
}
