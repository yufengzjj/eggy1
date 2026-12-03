//! Snapshots of the `pipe` command with mba installed (`tests/pipe/cases.txt`): this test runs
//! itself with `--pipe ARGS` in place of the binary that feature `pipe` builds, both
//! `pipe_lang::shell::main` with the same libraries.

use std::process::{Command, ExitCode};

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.first().is_some_and(|a| a == "--pipe") {
        return pipe_lang::shell::main(vec![eggy1::builtin_passes::library()], &args[1..]);
    }
    let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let g = pipe_lang::testing::Golden {
        dir: root.join("tests/pipe"),
        root,
        name: "pipe",
        command: || {
            let mut c = Command::new(std::env::current_exe().unwrap());
            c.arg("--pipe");
            c
        },
        cut: Some("time limit reached"),
    };
    match pipe_lang::testing::golden(&g) {
        Ok(n) => {
            println!("\ntest result: ok. {n} passed");
            ExitCode::SUCCESS
        }
        Err(e) => {
            println!("\n{e}");
            ExitCode::FAILURE
        }
    }
}
