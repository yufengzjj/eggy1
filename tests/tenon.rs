//! Snapshots of the `tenon-mba` command (`tests/tenon/cases.txt`): this test runs
//! itself with `--tenon ARGS` in place of the `tenon-mba` binary that feature `tenon` builds, both
//! `tenon_lang::shell::main` with the same libraries.

use std::process::{Command, ExitCode};

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.first().is_some_and(|a| a == "--tenon") {
        return tenon_lang::shell::main(vec![tenon_lang::std::library(), eggy1::builtin_passes::library()], &args[1..]);
    }
    let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let g = tenon_lang::testing::Golden {
        dir: root.join("tests/tenon"),
        root,
        name: "tenon-mba",
        command: || {
            let mut c = Command::new(std::env::current_exe().unwrap());
            c.arg("--tenon");
            c
        },
        cut: Some("time limit reached"),
    };
    match tenon_lang::testing::golden(&g) {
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
