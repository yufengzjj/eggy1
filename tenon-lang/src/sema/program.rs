//! A program read and checked (`source::Program::finish`): its top-level steps, the functions
//! it defines, the variables its sources define and the imports of its own text.

use super::ast::{Holds, Pipe, Slot};
use crate::interp::vars::var;
use super::defs::Def;
use crate::interp::run::Top;

#[derive(Clone, Debug, PartialEq, Default)]
pub struct Compiled {
    /// The top-level steps of the program, in order, imports in place: the first `defaults`
    /// from the library it starts with, which `items` leaves out.
    pub(crate) program: Vec<Top>,
    pub(crate) defaults: usize,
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
    pub(crate) globals: crate::interp::vars::Parsed,
    pub(crate) default_globals: usize,
    /// The positions in `program` of the items past the library that define a variable.
    pub(crate) defines: Vec<usize>,
    /// The imports of the program's own text, in order.
    pub(crate) imports: Vec<Import>,
    /// The modules read, in order, each the sequence of its top-level statements (`Top::seq`).
    pub(crate) seqs: Vec<crate::sym::Sym>,
    /// The dictionary of `show` by which its value is written, which the check gives.
    pub(crate) shows: super::ast::Cell,
    /// The type of its value, which the check gives.
    pub(crate) value_ty: super::ast::TyCell,
    /// How its function arguments are told apart (`Fun::id`).
    pub(crate) ids: crate::host::fun::Ids,
    /// Its IR as far as it is lowered.
    pub(crate) lowered: crate::ir::Lowered,
    /// The code of its functions made from the IR so far (`exec`).
    pub(crate) made: crate::interp::exec::Made,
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
    /// The body of the function of the full name `name`, without the last parameter it starts from.
    pub(crate) fn body(&self, name: &str) -> Option<&super::ast::Pipe> {
        let name = crate::sym::Full::find(name)?;
        self.defs.iter().find(|d| d.is_full(name)).map(|d| &*d.pipeline)
    }

    /// The signature of the latest `def` named `name` (short or full), else the type of the global variable a top-level item of that name defines or of the
    /// function variable a top-level step binds.
    pub fn signature(&self, name: &str) -> Option<String> {
        let full = crate::sym::Full::find(name);
        self.in_names(|| {
            if let Some(d) = self.defs.iter().rev().find(|d| !d.method && (d.name == name || Some(d.full()) == full)) {
                return Some(super::defs::sig_comment(d, false));
            }
            self.program.iter().rev().find_map(|t| match &*t.pipe {
                Pipe::Bind(Slot::Global(i), _, _) if t.defines && (var(*i).name == name || Some(var(*i).full()) == full) => crate::interp::vars::type_of(*i).map(|t| t.to_string()),
                Pipe::Bind(Slot::Local(n, Holds::Fn(t, _)), _, _) if n == name => Some(t.to_string()),
                _ => None,
            })
        })
    }
}
