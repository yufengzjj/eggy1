//! The program the command line runs, compiled to Rust by `build.rs` (`src/cli/command.tn`, the
//! module `command`), and how a command line runs it: its numbers and texts as `Settings` in
//! place of the right sides of the variables' definitions, as the program `cli::parse` writes
//! for it does. A command line with `--program`, and `EGGY_CLOSURE=1`, runs the closure
//! compilation instead.

include!(concat!(env!("OUT_DIR"), "/compiled.rs"));

use crate::Cli;
use crate::builtin_passes::{TIME_LIMIT, skips};
use command::Settings;

/// The settings that run `expr` as the command line `cli` does; `None` where only the closure
/// compilation can: `--program`, or `EGGY_CLOSURE=1`.
pub fn settings(cli: &Cli, expr: &str) -> Option<Settings> {
    if cli.program.is_some() || std::env::var_os("EGGY_CLOSURE").is_some_and(|v| v == "1") {
        return None;
    }
    let mut s = Settings::default();
    let given = s.set_str("program.expression", &expr.replace(['\n', '\r'], " "))
        && s.set_str("mba.num_type", &cli.num_type)
        && s.set_word("mba.restarts", cli.max_restarts as i64)
        && s.set_word("mba.iter_limit", cli.iter_limit as i64)
        && (!cli.trace || s.set_word("mba.trace", 1i64))
        && cli.time_limit.is_none_or(|ms| s.set_word(TIME_LIMIT, crate::builtin_passes::clock().saturating_add(ms)));
    given.then_some(s)
}

/// Runs the compiled program with `settings`: its text, and whether a step was skipped past the
/// time limit.
pub fn run(settings: &Settings) -> Result<(String, bool), String> {
    crate::builtin_passes::begin(command::global(crate::builtin_passes::time_limit()));
    match tenon_lang::rt::run(&tenon_lang::Options::default(), |cx| command::run_with(cx, settings)) {
        Ok(Some(t)) => Ok((t, skips() > 0)),
        Ok(None) => Err("the program gave no text".into()),
        Err(e) => Err(e.report()),
    }
}
