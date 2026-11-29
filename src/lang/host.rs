//! What the language reads of the simplification, which embeds it: the candidate terms, the
//! passes and their variables, the built-in functions it implements, the sources it
//! registers. Every use of it in `lang` goes through here.

pub(crate) use crate::{Error, stats, width_of};
pub(crate) use crate::builtin_passes::{FEATURES, Fns, Won, count_won, implementation, skipped, start, term_pass};
pub(crate) use crate::cand::Cand;
pub(crate) use crate::eval::{FastMap, NumType, Term};
pub(crate) use crate::linear_mba::Ctx;
pub(crate) use crate::passes::{DEFAULT, Import, Passes, set_current};
pub(crate) use crate::rust_vars::{DEADLINE, LIMIT0, NUM_TYPE, NUM_TYPES, RUST_VARS, SETTING0, TRACE, is_unread, num_type, rust_module, rust_var};

/// The sources the host registers, by module name: `term`, the functions of its element type,
/// which every program opens, and the library `mba`, which `(import "mba")` reads.
pub(crate) const SOURCES: [(&str, &str); 2] = [("term", include_str!("../term.pipe")), ("mba", include_str!("../mba.pipe"))];

/// The text of the source the host registers as `name` for `(import "name")`.
pub(crate) fn source(name: &str) -> Option<&'static str> {
    SOURCES.iter().find(|(n, _)| *n == name && *n != "term").map(|(_, t)| *t)
}
