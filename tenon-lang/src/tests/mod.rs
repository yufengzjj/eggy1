//! Unit tests of the language that read its internals, with the library `table` of the tests.

mod builtins;
mod eval;
mod live;
mod lower;
mod run;
mod session;
mod shell;
mod std_surface;
mod syntax;
pub(crate) mod table;

/// Installs the language's library and `table`; again does nothing.
pub(crate) fn install() {
    crate::install(vec![crate::std::library(), table::library()]).unwrap_or_else(|e| panic!("{e}"));
}
