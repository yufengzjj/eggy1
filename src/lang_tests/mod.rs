mod builtins;
mod defs;
mod elab;
mod eval;
mod passes;
mod run;
mod tuples;
pub(crate) mod table;

use crate::lang::Compiled;
use crate::lang::ast::Pipe;
use crate::lang::defs::Defs;

/// The names `mba.pipe` defines for the items after `(import "mba")`.
pub(crate) static MBA_DEFS: std::sync::LazyLock<Defs> = std::sync::LazyLock::new(|| {
    crate::install();
    let mut prog = crate::lang::Program::new();
    prog.read_registered("mba").unwrap_or_else(|e| panic!("src/{e}"));
    prog.defs().clone()
});

/// Makes the names a program sees after `(import "mba")` those a lookup outside a parse sees
/// on this thread, for the rest of a test.
pub(crate) fn mba_names() {
    let names = crate::passes::DEFAULT.globals.clone();
    crate::lang::names::forget_all();
    crate::lang::vars::PARSED.with(|p| {
        p.borrow_mut().get_or_insert(names);
    });
}

/// The bodies of the functions `mba.pipe` defines without parameters, by the names of their
/// `--passes` items (`cli::passes::PIPELINES`).
impl Compiled {
    fn named(&self, item: &str) -> Pipe {
        let (_, def) = crate::cli::passes::PIPELINES.iter().find(|(n, _)| *n == item).unwrap();
        self.body(def).unwrap_or_else(|| panic!("no {def}")).clone()
    }
    pub(crate) fn pipeline(&self) -> Pipe {
        self.named("pipeline")
    }
    pub(crate) fn prepass(&self) -> Pipe {
        self.named("prepass")
    }
    pub(crate) fn polish(&self) -> Pipe {
        self.named("polish")
    }
    pub(crate) fn rewrite(&self) -> Pipe {
        self.named("rewrite")
    }
    pub(crate) fn simba(&self) -> Pipe {
        self.named("simba")
    }
}
