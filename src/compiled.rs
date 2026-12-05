//! The program the command line runs, compiled to Rust by `build.rs` (`src/command.tn`, the
//! module `command`), and how a command line runs it: its numbers and texts as `Settings` in
//! place of the right sides of the variables' definitions, as the program `cli::parse` writes
//! for it does. A command line that gives anything else, and `EGGY_CLOSURE=1`, runs the closure
//! compilation instead.

include!(concat!(env!("OUT_DIR"), "/compiled.rs"));

use crate::Cli;
use crate::builtin_passes::{TIME_LIMIT, skips};
use crate::cli::passes::{PIPELINES, items};
use command::{GLOBALS, Settings};
use tenon_lang::{INF, top_assignment};

/// The settings that run `expr` as the command line `cli` does; `None` where only the closure
/// compilation can: an item of `--passes` that gives no variable of mba a number or a text,
/// a `schedule` item, or `EGGY_CLOSURE=1`.
pub fn settings(cli: &Cli, expr: &str) -> Option<Settings> {
    if std::env::var_os("EGGY_CLOSURE").is_some_and(|v| v == "1") {
        return None;
    }
    let mut s = Settings::default();
    let given = s.set_text("program.expression", &expr.replace(['\n', '\r'], " "))
        && s.set_text("mba.num_type", &cli.num_type)
        && s.set_num("mba.restarts", cli.max_restarts as u64)
        && s.set_num("mba.iter_limit", cli.iter_limit as u64)
        && (!cli.trace || s.set_num("mba.trace", 1));
    if !given {
        return None;
    }
    for item in items(&cli.passes) {
        set(&mut s, &item)?;
    }
    Some(s)
}

/// Gives `s` the values the `--passes` item `item` assigns, as `cli::passes::translate` writes it.
fn set(s: &mut Settings, item: &str) -> Option<()> {
    if item.starts_with('(') {
        return None;
    }
    if let Some((n, v)) = top_assignment(item).filter(|(n, _)| item[n.len()..].starts_with(char::is_whitespace)) {
        return library(n).then(|| value(s, n, v, false)).flatten();
    }
    let (key, op, val) = ["+=", "-=", "="].iter().find_map(|op| item.split_once(op).map(|(k, v)| (k, *op, v)))?;
    match key {
        "off" | "pre" => {
            let prefix = if key == "off" { "mba.use_" } else { "mba.pre_" };
            let all: Vec<&str> = GLOBALS.iter().filter_map(|(n, _)| n.strip_prefix(prefix)).collect();
            let named: Vec<&str> = val.split(',').filter(|n| !n.is_empty()).collect();
            if !named.iter().all(|n| all.contains(n)) {
                return None;
            }
            let on = |n: &str| match (key, op) {
                ("off", "=") => !named.contains(&n),
                ("pre", "=") => named.contains(&n),
                (_, "+=") => key == "pre",
                _ => key == "off",
            };
            let set: Vec<&str> = if op == "=" { all } else { named.clone() };
            set.into_iter().all(|n| s.set_num(&format!("{prefix}{n}"), u64::from(on(n)))).then_some(())
        }
        _ if op != "=" || ["file", "polish", "schedule"].contains(&key) || PIPELINES.iter().any(|(n, _)| *n == key) => None,
        _ => value(s, &variable(key)?, val, true),
    }
}

/// The full name of the variable `key` names, as `--passes` reads it after `(import "mba")`:
/// `key` with its module, or the one variable of that name the library has.
fn variable(key: &str) -> Option<String> {
    if key.contains('.') {
        return library(key).then(|| key.to_string());
    }
    let mut found = GLOBALS.iter().map(|(n, _)| *n).filter(|n| library(n) && n.rsplit_once('.').is_some_and(|(_, k)| k == key));
    match (found.next(), found.next()) {
        (Some(n), None) => Some(n.to_string()),
        _ => None,
    }
}

/// Whether `full` is the full name of a variable of a library: the compiled program's own
/// variables are not those of the program `cli::parse` writes.
fn library(full: &str) -> bool {
    full.contains('.') && !full.starts_with("program.")
}

/// Gives the variable `full` the literal `v`: a number, `inf` or a text; a `key=value` item
/// (`item`) for `time_limit` gives the milliseconds from now.
fn value(s: &mut Settings, full: &str, v: &str, item: bool) -> Option<()> {
    let v = v.trim();
    let num = match v {
        "inf" => Some(INF),
        _ if !v.is_empty() && v.bytes().all(|b| b.is_ascii_digit()) => Some(v.parse().ok()?),
        _ => None,
    };
    let given = match (num, v.strip_prefix('"').and_then(|t| t.strip_suffix('"'))) {
        (Some(ms), _) if item && full == TIME_LIMIT => s.set_num(full, tenon_lang::rt::time::clock().saturating_add(ms)),
        (Some(n), _) => s.set_num(full, n),
        (None, Some(t)) if !t.contains(['"', '\\']) => s.set_text(full, t),
        _ => false,
    };
    given.then_some(())
}

/// Runs the compiled program with `settings`: its text, and whether a step was skipped past the
/// time limit.
pub fn run(settings: &Settings) -> Result<(String, bool), String> {
    crate::builtin_passes::begin(command::global(TIME_LIMIT));
    match tenon_lang::rt::run(&tenon_lang::Options::default(), |cx| command::run_with(cx, settings)) {
        Ok(Some(t)) => Ok((t, skips() > 0)),
        Ok(None) => Err("the program gave no text".into()),
        Err(e) => Err(e.to_string()),
    }
}
