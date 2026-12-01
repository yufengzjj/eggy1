//! The egglog schedule each repetition of a round runs: the default one, a `--passes`
//! `schedule` item's, and the one the rounds of the run under way use (`with`).

use std::cell::RefCell;

/// The rulesets of `make_egg`.
pub const RULESETS: [&str; 6] = ["default-ruleset", "canonicalization", "constant-folding", "analysis", "identity-zero-element", "simplify"];

/// How one step of a round's egglog schedule runs its ruleset.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Step {
    /// Once, with the back-off scheduler (`run:` in a spec).
    Run,
    /// Once, matching everything (`once:`).
    Once,
    /// Until nothing changes (`sat:`).
    Saturate,
}

pub(crate) const STEPS: [(Step, &str); 3] = [(Step::Run, "run"), (Step::Once, "once"), (Step::Saturate, "sat")];

/// The steps of a schedule, in order.
pub type Schedule = Vec<(Step, &'static str)>;

/// The schedule of a program without `schedule` items.
pub const DEFAULT: [(Step, &str); 6] = [
    (Step::Run, "default-ruleset"),
    (Step::Run, "canonicalization"),
    (Step::Saturate, "constant-folding"),
    (Step::Saturate, "analysis"),
    (Step::Saturate, "identity-zero-element"),
    (Step::Run, "simplify"),
];

thread_local! {
    static CURRENT: RefCell<Option<Schedule>> = const { RefCell::new(None) };
}

/// `f` with `s` the schedule of the egglog rounds it runs on this thread.
pub fn with<R>(s: &[(Step, &'static str)], f: impl FnOnce() -> R) -> R {
    let outer = CURRENT.with(|c| c.replace(Some(s.to_vec())));
    let r = f();
    CURRENT.with(|c| c.replace(outer));
    r
}

/// The `run-schedule` command of an egglog round: `iter_limit` repetitions of the steps `s`,
/// the back-off scheduler with `match_limit` and `ban_length`.
pub fn command(s: &[(Step, &'static str)], iter_limit: u64, match_limit: u64, ban_length: u64) -> String {
    let steps: String = s
        .iter()
        .map(|(step, rs)| match step {
            Step::Run => format!("\n            (run-with babibo {rs})"),
            Step::Once => format!("\n            (run {rs})"),
            Step::Saturate => format!("\n            (saturate (run {rs}))"),
        })
        .collect();
    format!("(run-schedule\n    (let-scheduler babibo (back-off :match-limit {match_limit} :ban-length {ban_length}))\n    (repeat {iter_limit}\n        (seq{steps}\n        )\n    )\n)")
}

/// `command` of the schedule of the run under way (`with`), the default one outside any.
pub fn current_command(iter_limit: u64, match_limit: u64, ban_length: u64) -> String {
    CURRENT.with(|c| match c.borrow().as_deref() {
        Some(s) => command(s, iter_limit, match_limit, ban_length),
        None => command(&DEFAULT, iter_limit, match_limit, ban_length),
    })
}
