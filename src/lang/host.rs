//! What the language reads of the simplification, which embeds it: the built-in functions it
//! implements, the variables the Rust code reads, what a program start and a skipped step
//! mean to it, and the sources it registers. Every use of it in `lang` goes through here.

pub(crate) use crate::width_of;
pub(crate) use crate::builtin_passes::{implementation, skipped, start};
pub(crate) use crate::eval::{FastMap, NumType};
pub(crate) use crate::rust_vars::{DEADLINE, LIMIT0, NUM_TYPE, NUM_TYPES, RUST_VARS, SETTING0, TRACE, num_type, rust_module, rust_var};

/// The foreign types the host registers, by name: its terms (`cand::Cand`) and the counters of
/// the budgets (`counter::Counter`).
pub(crate) const ELEMENTS: [&str; 2] = ["term", "counter"];

/// The sources the host registers, by module name: `term`, the functions of its element type,
/// which every program opens, and the library `mba`, which `(import "mba")` reads.
pub(crate) const SOURCES: [(&str, &str); 2] = [("term", include_str!("../term.pipe")), ("mba", include_str!("../mba.pipe"))];

/// The text of the source the host registers as `name` for `(import "name")`.
pub(crate) fn source(name: &str) -> Option<&'static str> {
    SOURCES.iter().find(|(n, _)| *n == name && *n != "term").map(|(_, t)| *t)
}
