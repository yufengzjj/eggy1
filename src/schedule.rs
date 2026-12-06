//! The egglog schedule each repetition of a round runs.

/// How one step of a round's egglog schedule runs its ruleset.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Step {
    /// Once, with the back-off scheduler.
    Run,
    /// Until nothing changes.
    Saturate,
}

/// The steps of a round, in order.
pub const DEFAULT: [(Step, &str); 6] = [
    (Step::Run, "default-ruleset"),
    (Step::Run, "canonicalization"),
    (Step::Saturate, "constant-folding"),
    (Step::Saturate, "analysis"),
    (Step::Saturate, "identity-zero-element"),
    (Step::Run, "simplify"),
];

/// The `run-schedule` command of an egglog round: `iter_limit` repetitions of `DEFAULT`, the
/// back-off scheduler with `match_limit` and `ban_length`.
pub fn command(iter_limit: u64, match_limit: u64, ban_length: u64) -> String {
    let steps: String = DEFAULT
        .iter()
        .map(|(step, rs)| match step {
            Step::Run => format!("\n            (run-with babibo {rs})"),
            Step::Saturate => format!("\n            (saturate (run {rs}))"),
        })
        .collect();
    format!("(run-schedule\n    (let-scheduler babibo (back-off :match-limit {match_limit} :ban-length {ban_length}))\n    (repeat {iter_limit}\n        (seq{steps}\n        )\n    )\n)")
}
