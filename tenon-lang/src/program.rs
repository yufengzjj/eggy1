//! A program read and checked (`source::Program::finish`): its top-level steps, the functions
//! it defines, the variables its sources define and the imports of its own text.

use super::ast::{Holds, Pipe, Slot};
use super::vars::var;
use super::defs::Def;
use super::run::Top;

#[derive(Clone, Debug, PartialEq, Default)]
pub struct Compiled {
    /// The top-level steps of the program, in order, imports in place: the first `defaults`
    /// from the library it starts with; `items` gives those from `shown_from` on.
    pub(crate) program: Vec<Top>,
    pub(crate) defaults: usize,
    pub(crate) shown_from: usize,
    /// The functions `(def ...)` defines, in order (`Def::slot`); a later definition of a
    /// function without parameters takes the place of the earlier one. The first
    /// `default_defs` come from the library it starts with.
    pub(crate) defs: Vec<std::sync::Arc<Def>>,
    pub(crate) default_defs: usize,
    /// Where `items` lists each of `defs`: the number of top-level steps read before it was
    /// first defined.
    pub(crate) def_at: Vec<usize>,
    /// The variables the source files define (`NAME = VALUE` items), in order; the first
    /// `default_globals` in the library it starts with.
    pub(crate) globals: super::vars::Parsed,
    pub(crate) default_globals: usize,
    /// The positions in `program` of the items past the library that define a variable.
    pub(crate) defines: Vec<usize>,
    /// The imports of the program's own text, in order.
    pub(crate) imports: Vec<Import>,
    /// The modules read, in order, each the sequence of its top-level statements (`Top::seq`).
    pub(crate) seqs: Vec<String>,
    /// The dictionary of `show` by which its value is written, which the check gives.
    pub(crate) shows: super::ast::Cell,
    /// The type of its value, which the check gives.
    pub(crate) value_ty: super::ast::TyCell,
    /// How its function arguments are told apart (`Fun::id`).
    pub(crate) ids: super::fun::Ids,
    /// The layouts of the frames of its sequences of top-level steps (`Top::seq`).
    pub(crate) frames: Frames,
    /// Its IR as far as it is lowered.
    pub(crate) lowered: super::ir::Lowered,
    /// The code of its functions made from the IR so far (`exec`).
    pub(crate) made: super::exec::Made,
}

/// The layout of the frame of each sequence of top-level steps, by `Top::seq`; the copies of a
/// program share them, so a step copied from one compiles as it did there.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Frames(Vec<super::compile::Lay>);

impl Default for Frames {
    fn default() -> Frames {
        Frames(vec![super::compile::Layout::new()])
    }
}

impl Frames {
    #[inline]
    pub(crate) fn at(&self, seq: usize) -> &super::compile::Lay {
        &self.0[seq]
    }

    /// A layout for the next module's statements.
    pub(crate) fn module(&mut self) {
        self.0.push(super::compile::Layout::new());
    }

    /// A layout of its own for the program's own statements, for a program that starts from a
    /// copy of another.
    pub(crate) fn own(&mut self) {
        self.0[0] = super::compile::Layout::new();
    }
}

/// An import of the program's own text: the path as written, `@qualified`, the positions in
/// `program` of the steps its items gave, and the functions it added to `defs` from
/// `defs_from` on, as it left them.
#[derive(Clone, Debug, PartialEq)]
pub struct Import {
    pub(crate) path: String,
    pub(crate) qualified: bool,
    pub(crate) steps: std::ops::Range<usize>,
    pub(crate) defs_from: usize,
    pub(crate) defs: Vec<std::sync::Arc<Def>>,
}

impl Compiled {
    /// The definition at place `i` of `defs`, which a late call (`Def::late`) of the function
    /// `module.name` runs.
    #[inline]
    pub(crate) fn def_at(&self, i: usize, name: &str, module: &str) -> &std::sync::Arc<Def> {
        let d = &self.defs[i];
        debug_assert!(d.name == name && d.module == module, "place {i} holds {}, not {module}.{name}", d.full());
        d
    }

    /// The body of the function of the full name `name`, without the last parameter it starts from.
    pub(crate) fn body(&self, name: &str) -> Option<&super::ast::Pipe> {
        self.defs.iter().find(|d| d.is(name)).map(|d| &*d.pipeline)
    }

    /// The signature of the latest `def` named `name` (short or full), as `--show-passes`
    /// writes it, else the type of the global variable a top-level item of that name defines or of the
    /// function variable a top-level step binds.
    pub fn signature(&self, name: &str) -> Option<String> {
        self.in_names(|| {
            if let Some(d) = self.defs.iter().rev().find(|d| !d.method && (d.name == name || d.full() == name)) {
                return Some(super::defs::sig_comment(d, false));
            }
            self.program.iter().rev().find_map(|t| match &t.pipe {
                Pipe::Bind(Slot::Global(i), _, _) if t.defines && (var(*i).name == name || var(*i).full() == name) => super::vars::type_of(*i).map(|t| t.to_string()),
                Pipe::Bind(Slot::Local(n, Holds::Fn(t, _)), _, _) if n == name => Some(t.to_string()),
                _ => None,
            })
        })
    }
}
