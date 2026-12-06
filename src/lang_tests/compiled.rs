//! The command line's compiled program against the program `cli::parse` writes for it.

use crate::{Cli, compiled};

/// What the closure compilation of the command line `cli` gives for `expr`.
fn closure(expr: &str, cli: &Cli) -> Result<(String, bool), String> {
    let (program, _) = crate::cli::parse(cli, Some(&crate::cli::statement(expr)))?;
    match tenon_lang::execute(&program, &tenon_lang::Options::default()).map_err(|e| e.to_string())? {
        tenon_lang::Ran { value: Some(tenon_lang::Value::Str(t)), .. } => Ok((t.to_string(), crate::builtin_passes::skips() > 0)),
        _ => Err("the program gave no text".into()),
    }
}

#[test]
fn settings_run_what_the_closure_compilation_runs() {
    let expr = "((x ^ y) + 2*(x & y)) * z + ((z << 3) >> 1) - (z >> 2)";
    let u32 = |trace| Cli { num_type: "u32".into(), trace, ..Cli::default() };
    let cases = [
        u32(true),
        Cli { num_type: "u8".into(), ..Cli::default() },
        Cli { max_restarts: 1, iter_limit: 3, ..u32(false) },
        Cli { time_limit: Some(tenon_lang::std::num::INF), ..u32(false) },
        Cli { time_limit: Some(0), ..u32(false) },
        Cli { time_limit: Some(60_000), ..u32(false) },
    ];
    for cli in cases {
        let s = compiled::settings(&cli, expr).expect("settings");
        assert_eq!(compiled::run(&s), closure(expr, &cli), "-n {} -m {} -i {} {:?}", cli.num_type, cli.max_restarts, cli.iter_limit, cli.time_limit);
    }
    let cli = Cli { program: Some("mba.max_leaves = 4".into()), ..u32(false) };
    assert!(compiled::settings(&cli, expr).is_none(), "--program runs the closure compilation");
    assert!(closure(expr, &cli).is_ok());
}
