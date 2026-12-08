//! What the nodes and functions of the IR are written as: the part of the source text a node is
//! read from, else a text made from its term only where it is read (an error, `dump`, the Rust a
//! program is compiled to).

use crate::sema::ast::{self, Pipe};
use crate::sema::defs::Def;
use crate::interp::vars::Parsed;
use std::sync::{Arc, OnceLock};

/// The text of a term, empty by default.
#[derive(Clone, Default)]
pub struct Text(Made);

#[derive(Clone, Default)]
enum Made {
    #[default]
    Empty,
    Plain(&'static str),
    Source(crate::parse::source::Written),
    Lazy(Arc<Lazy>),
}

struct Lazy {
    src: Src,
    names: Arc<Names>,
    made: OnceLock<Arc<str>>,
}

/// What a text is made from where its node is no part of a source text.
pub(crate) enum Src {
    /// A name alone, or a node the language makes.
    Step(Pipe),
    Def(Arc<Def>),
    /// A `@junction` or `@convert` chosen at a site: the attribute and the definition.
    Role(&'static str, Arc<Def>),
}

impl Text {
    pub(crate) fn new(src: Src, names: &Arc<Names>) -> Text {
        Text(Made::Lazy(Arc::new(Lazy { src, names: names.clone(), made: OnceLock::new() })))
    }

    pub(crate) fn plain(t: &'static str) -> Text {
        Text(Made::Plain(t))
    }

    /// The text of the node `p`: where it is written, else its term written out.
    pub(crate) fn of(p: &Pipe, names: &Arc<Names>) -> Text {
        match p.at() {
            Some(w) => Text(Made::Source(w.clone())),
            None => Text::new(Src::Step(p.clone()), names),
        }
    }

    /// The source text it is a part of and where in it, for a text read from a source.
    pub fn source(&self) -> Option<(&str, usize, usize)> {
        match &self.0 {
            Made::Source(w) => Some(w.parts()),
            _ => None,
        }
    }

    pub fn as_str(&self) -> &str {
        match &self.0 {
            Made::Empty => "",
            Made::Plain(t) => t,
            Made::Source(w) => w.as_str(),
            Made::Lazy(l) => l.made.get_or_init(|| l.names.enter(|| l.src.write())),
        }
    }
}

impl Src {
    fn write(&self) -> Arc<str> {
        match self {
            Src::Step(p) => ast::show(p).into(),
            Src::Def(d) => format!("(def ({}))", d.full()).into(),
            Src::Role(attr, d) => format!("{attr} {}", d.full()).into(),
        }
    }
}

impl std::fmt::Display for Text {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

impl std::fmt::Debug for Text {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        std::fmt::Debug::fmt(self.as_str(), f)
    }
}

/// The names of the program a text is written with (`Compiled::in_names`).
pub(crate) struct Names {
    parsed: Parsed,
    /// A copy `enter` lends the parse while no other enter on any thread holds it.
    lent: std::sync::Mutex<Parsed>,
}

thread_local! {
    /// The `Names` whose `enter` is under way.
    static ENTERED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

impl Names {
    pub(crate) fn new(p: Parsed) -> Arc<Names> {
        Arc::new(Names { lent: std::sync::Mutex::new(p.clone()), parsed: p })
    }

    /// `f` with these names those of the parse under way; inside an `enter` of the same names, `f`.
    pub(crate) fn enter<R>(&self, f: impl FnOnce() -> R) -> R {
        let me = std::ptr::from_ref(self) as usize;
        if ENTERED.with(|e| e.get()) == me {
            return f();
        }
        struct Back(usize);
        impl Drop for Back {
            fn drop(&mut self) {
                ENTERED.with(|e| e.set(self.0));
            }
        }
        let _back = Back(ENTERED.with(|e| e.replace(me)));
        match self.lent.try_lock() {
            Ok(mut p) => crate::interp::vars::parsing(&mut p, f),
            Err(_) => crate::interp::vars::parsing(&mut self.parsed.clone(), f),
        }
    }
}

impl std::fmt::Debug for Names {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str("Names")
    }
}
