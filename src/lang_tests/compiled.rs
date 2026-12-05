//! The command line's compiled program against the program `cli::parse` writes for it.

use crate::{Cli, compiled};

/// What the closure compilation of the command line `cli` gives for `expr`.
fn closure(expr: &str, cli: &Cli) -> Result<(String, bool), String> {
    let (passes, _, _) = crate::cli::parse(cli, Some(&crate::cli::statement(expr)))?;
    match passes.execute(&tenon_lang::Options::default()).map_err(|e| e.to_string())? {
        tenon_lang::Ran { value: Some(tenon_lang::Value::Str(t)), .. } => Ok((t.to_string(), crate::builtin_passes::skips() > 0)),
        _ => Err("the program gave no text".into()),
    }
}

#[test]
fn settings_run_what_the_closure_compilation_runs() {
    let expr = "((x ^ y) + 2*(x & y)) * z + ((z << 3) >> 1) - (z >> 2)";
    let cases = [
        ("", true),
        ("extra=0 off=relate,tfunc", true),
        ("max_leaves=5 pre-=halve_input off+=simba", true),
        ("time_limit=inf", true),
        ("time_limit=0", true),
        ("mba.max_leaves = 4", true),
        ("num_type=\"u8\"", true),
        ("max_leaves=99", true),
        ("split_runs=(extra + 1)*3", false),
        ("rewrite=id", false),
        ("schedule-=run:simplify", false),
        ("max_leaves = 4", false),
        ("program.expression=\"x\"", false),
        ("off=nothing", false),
    ];
    for (passes, given) in cases {
        let cli = Cli { num_type: "u32".into(), trace: passes.is_empty(), passes: passes.into(), ..Cli::default() };
        let settings = compiled::settings(&cli, expr);
        assert_eq!(settings.is_some(), given, "{passes}");
        if let Some(s) = settings {
            assert_eq!(compiled::run(&s), closure(expr, &cli), "{passes}");
        }
    }
}
