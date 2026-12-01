//! What the language reads of the simplification, which embeds it: the built-in functions it
//! implements, what a program start and a skipped step mean to it, and the sources it
//! registers. Every use of it in `lang` goes through here.

pub(crate) use crate::builtin_passes::{skipped, start};
pub(crate) use crate::eval::FastMap;

/// The sources the host registers, by module name: `term`, its element type and its functions,
/// which every program opens, and the library `mba`, which `(import "mba")` reads; they declare
/// the host's foreign types (`(foreign ...)`) and built-in functions.
const HOST: [(&str, &str); 2] = [("term", include_str!("../term.pipe")), ("mba", include_str!("../mba.pipe"))];

#[cfg(not(test))]
pub(crate) const SOURCES: &[(&str, &str)] = &HOST;

/// In the unit tests, also the module `table` of `lang_tests::table`, a foreign type with
/// parameters.
#[cfg(test)]
pub(crate) const SOURCES: &[(&str, &str)] = &[HOST[0], HOST[1], crate::lang_tests::table::SOURCE];

/// The Rust code of the built-in function `sig` the host implements.
pub(crate) fn implementation(sig: &'static super::types::Sig) -> Option<super::builtins::Impl> {
    #[cfg(test)]
    if sig.module == "table" {
        return crate::lang_tests::table::implementation(sig);
    }
    crate::builtin_passes::implementation(sig)
}

/// The text of the source the host registers as `name` for `(import "name")`.
pub(crate) fn source(name: &str) -> Option<&'static str> {
    SOURCES.iter().find(|(n, _)| *n == name && *n != "term").map(|(_, t)| *t)
}
