//! Checked terms made into code: a step's code takes the value it is given and gives its value.
//! The object that holds a term holds its code (`CodeSlot`), compiled where it first runs.

use super::ast::Pipe;
use super::error::Error;
use super::eval::{Env, Value};
use super::live::{Counted, Kind};
use std::borrow::Borrow;
use std::sync::{Arc, OnceLock};

/// The code of a step: what it gives on the value it is given, in the run `Env`.
pub(crate) type Code = Arc<dyn Fn(&Env, Value) -> Result<Value, Error> + Send + Sync>;

/// The code of the step `p`.
pub(crate) fn step<P: Borrow<Pipe> + Send + Sync + 'static>(p: P) -> Code {
    #[cfg(feature = "testing")]
    if old() {
        return interpreted(p);
    }
    node(p)
}

/// The code of the body `p` of an `@inline` call, whose steps run in the caller's sequence.
pub(crate) fn inline_body(p: Arc<Pipe>) -> Code {
    let count = Counted::new(Kind::Code);
    Arc::new(move |env, v| {
        let _ = &count;
        match &*p {
            Pipe::Seq(ps) => ps.iter().try_fold(v, |v, q| super::eval::step(q, v, env)),
            q => super::eval::step(q, v, env),
        }
    })
}

fn node<P: Borrow<Pipe> + Send + Sync + 'static>(p: P) -> Code {
    interpreted(p)
}

/// The code that has the evaluator run `p`.
fn interpreted<P: Borrow<Pipe> + Send + Sync + 'static>(p: P) -> Code {
    let count = Counted::new(Kind::Code);
    Arc::new(move |env, v| {
        let _ = &count;
        super::eval::step(p.borrow(), v, env)
    })
}

/// The code of the term an object holds, made the first time it runs; copies and comparisons
/// of the object do not look at it.
#[derive(Default)]
pub(crate) struct CodeSlot(OnceLock<Code>);

impl CodeSlot {
    #[inline]
    pub(crate) fn get(&self, make: impl FnOnce() -> Code) -> &Code {
        self.0.get_or_init(make)
    }
}

impl Clone for CodeSlot {
    fn clone(&self) -> CodeSlot {
        CodeSlot::default()
    }
}

impl PartialEq for CodeSlot {
    fn eq(&self, _: &CodeSlot) -> bool {
        true
    }
}

impl std::fmt::Debug for CodeSlot {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str("CodeSlot")
    }
}

#[cfg(feature = "testing")]
static OLD: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Whether the code made runs every term by the evaluator: the other way the language files
/// run, to be compared (`testing::lang_files`).
#[cfg(feature = "testing")]
fn old() -> bool {
    OLD.load(std::sync::atomic::Ordering::Relaxed)
}

#[cfg(feature = "testing")]
pub(crate) fn set_old(on: bool) {
    OLD.store(on, std::sync::atomic::Ordering::Relaxed);
}
