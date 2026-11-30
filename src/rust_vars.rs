//! The variables the Rust code of the passes reads, at fixed positions below `RUST_VARS`:
//! the `SETTINGS`, the `RUN` settings and the deadline; and the accessors the passes read
//! them by.

use crate::lang::vars::{VarKind, get};

/// `semi_leaves` (most leaves of a semi-linear region rebuilt).
pub const SETTINGS: [&str; 1] = ["semi_leaves"];

/// Settings of a run the Rust code reads: `keep` (pre-pass rebuilds unioned into a round,
/// read as at least 1), `match_limit` and `ban_length` (the back-off scheduler of the next
/// egglog round), `restarts` (`-m`), `iter_limit` (`-i`, schedule repetitions of an egglog
/// round), `num_type` (the numeric type, a position in `NUM_TYPES`; `inf` is `i64`) and
/// `trace` (`--trace`: candidates and round sizes to stderr).
pub const RUN: [&str; 7] = ["keep", "match_limit", "ban_length", "restarts", "iter_limit", "num_type", "trace"];

/// The numeric types, the values of `num_type` by position.
pub const NUM_TYPES: [&str; 8] = ["i64", "u64", "i32", "u32", "i16", "u16", "i8", "u8"];

pub const SEMI_LEAVES: usize = 0;
const RUN0: usize = SETTINGS.len();
pub const KEEP: usize = RUN0;
pub const MATCH_LIMIT: usize = RUN0 + 1;
pub const BAN_LENGTH: usize = RUN0 + 2;
pub const RESTARTS: usize = RUN0 + 3;
pub const ITER_LIMIT: usize = RUN0 + 4;
pub const NUM_TYPE: usize = RUN0 + 5;
pub const TRACE: usize = RUN0 + 6;
pub const DEADLINE: usize = RUN0 + RUN.len();
/// The variables the Rust code reads; those the source files define besides follow them.
pub const RUST_VARS: usize = DEADLINE + 1;

/// The name and kind of the variable at position `i` below `RUST_VARS`.
pub(crate) const fn rust_var(i: usize) -> (&'static str, VarKind) {
    match i {
        _ if i < RUN0 => (SETTINGS[i], VarKind::Setting),
        _ if i < DEADLINE => (RUN[i - RUN0], VarKind::Setting),
        _ => ("time_limit", VarKind::Deadline),
    }
}

/// The module of the variable at position `i` below `RUST_VARS`: `time` for the deadline, which
/// the language defines, `mba` for the others.
pub(crate) const fn rust_module(i: usize) -> &'static str {
    if i == DEADLINE { "time" } else { "mba" }
}

/// The name of the numeric type `num_type` holds on this thread.
pub fn num_type() -> &'static str {
    NUM_TYPES.get(get(NUM_TYPE) as usize).copied().unwrap_or(NUM_TYPES[0])
}

/// `f` after the program `(import "mba")`, for code called outside any pipeline: there
/// every variable is `inf`.
#[cfg(test)]
pub(crate) fn in_default_run<R>(f: impl FnOnce() -> R) -> R {
    crate::lang::run::within(&crate::passes::Passes::default(), f)
}

/// The value of the variable `mba.NAME` on this thread, for tests that read one the Rust code
/// does not.
#[cfg(test)]
pub(crate) fn mba_var(name: &str) -> u64 {
    crate::lang::vars::position(&format!("mba.{name}")).map_or(crate::lang::vars::INF, get)
}

/// `f` with the variables `mba.NAME` bound to the values given, as `(NAME = V | ... | f)` would
/// run it.
#[cfg(test)]
pub(crate) fn with_vars<R>(vars: &[(&str, u64)], f: impl FnOnce() -> R) -> R {
    crate::lang::vars::in_scope(|| {
        vars.iter().for_each(|(n, v)| crate::lang::vars::bind(crate::lang::vars::position(&format!("mba.{n}")).expect("a variable of mba"), crate::lang::eval::Value::Num(*v)));
        f()
    })
}
