//! A program read and checked (`source::Program::finish`): its top-level steps, the functions
//! it defines, the variables its sources define and the imports of its own text.

use super::ast::{Fun, Head, Holds, Pipe, RoleCall, Slot, WRAPPED};
use super::defs::{Call, Def};
use super::run::Top;
use super::vars::var;
use std::sync::Arc;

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
    /// Where `items` lists each of `defs`: the number of top-level steps read before it, and
    /// the number of definitions placed before it.
    pub(crate) def_at: Vec<(usize, usize)>,
    pub(crate) placed: usize,
    /// The `@inline`, `@junction` and `@convert` definitions of the program's own that a later
    /// one replaced and that the items `items` lists still read (`Compiled::prune_replaced`).
    pub(crate) replaced: Replaced,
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
}

/// Definitions a later one replaced, each with where it is listed.
#[derive(Clone, Debug, Default)]
pub(crate) struct Replaced(pub(crate) Vec<Old>);

#[derive(Clone, Debug)]
pub(crate) struct Old {
    pub(crate) at: (usize, usize),
    pub(crate) def: std::sync::Arc<Def>,
}

impl PartialEq for Replaced {
    fn eq(&self, o: &Replaced) -> bool {
        self.0.len() == o.0.len() && self.0.iter().zip(&o.0).all(|(a, b)| a.at == b.at && std::sync::Arc::ptr_eq(&a.def, &b.def))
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

/// What a node refers to apart from its parts: a `@junction` or `@convert` chosen for it, the
/// function it calls, the function variable it reads.
enum Ref<'p> {
    Role(Arc<RoleCall>),
    Call(&'p Arc<Call>),
    FnVar(&'p str),
}

fn refs(p: &Pipe) -> Vec<Ref<'_>> {
    let mut out = Vec::new();
    nodes(p, &mut |q| {
        if let Some(c) = q.cell() {
            if let Some(j) = c.joint() {
                out.extend(j.junction.iter().chain(&j.convert).map(|r| Ref::Role(r.clone())));
            }
            out.extend((0..WRAPPED).filter_map(|i| c.wrap_arc(i)).map(Ref::Role));
        }
        match q {
            Pipe::App(Fun::Def(c), _) => out.push(Ref::Call(c)),
            Pipe::Var(Slot::Local(n, Holds::Fn(..))) => out.push(Ref::FnVar(n)),
            _ => {}
        }
    });
    out
}

/// `f` on `p` and on every node inside it, not inside the bodies of the functions it calls.
fn nodes<'p>(p: &'p Pipe, f: &mut dyn FnMut(&'p Pipe)) {
    f(p);
    match p {
        Pipe::App(_, args) => args.iter().for_each(|a| nodes(a, f)),
        Pipe::Seq(ps) => ps.iter().for_each(|q| nodes(q, f)),
        Pipe::Bind(_, q, _) | Pipe::FnValue(q) | Pipe::Unpack(_, q) => nodes(q, f),
        Pipe::Tuple(ps, _) => ps.iter().for_each(|(q, _)| nodes(q, f)),
        Pipe::Apply(a) => match &a.head {
            Head::Call { call, .. } => nodes(call, f),
            Head::Value(h, args) => {
                nodes(h, f);
                args.iter().for_each(|(q, _)| nodes(q, f));
            }
        },
        Pipe::Choice(c) => match c.pick().and_then(|k| c.reading(k).ok()) {
            Some(q) => nodes(q, f),
            None => c.readings.iter().flatten().for_each(|q| nodes(q, f)),
        },
        Pipe::Lit(_) | Pipe::Name(_) | Pipe::Var(_) | Pipe::Step(_) => {}
    }
}

fn first(seen: &mut Vec<*const ()>, k: *const ()) -> bool {
    let new = !seen.contains(&k);
    if new {
        seen.push(k);
    }
    new
}

impl Compiled {
    /// Whether the function at `j` of `defs` is as an import of the program's own text left
    /// it, which reading the import again gives.
    pub(crate) fn imported(&self, j: usize) -> bool {
        self.imports.iter().any(|m| j >= m.defs_from && m.defs.get(j - m.defs_from) == Some(&self.defs[j]))
    }

    /// Whether a run of the step at `at` of `program` may call a late-bound function at one of
    /// `slots` of `defs`: through the bodies it calls, the junctions chosen in them and the
    /// function variables the steps before it bind.
    pub(crate) fn reaches(&self, at: usize, slots: &[usize]) -> bool {
        self.reaches_in(&self.program[at].pipe, at, slots, &mut Vec::new())
    }

    fn reaches_in(&self, p: &Pipe, at: usize, slots: &[usize], seen: &mut Vec<*const ()>) -> bool {
        refs(p).into_iter().any(|r| match r {
            Ref::Role(r) => first(seen, Arc::as_ptr(&r).cast()) && self.reaches_in(&r.call.body, at, slots, seen),
            Ref::Call(c) if c.def.late() => {
                let d = c.latest_def(&self.defs);
                d.slot.is_some_and(|i| slots.contains(&i)) || first(seen, Arc::as_ptr(d).cast()) && self.reaches_in(&d.body, at, slots, seen)
            }
            Ref::Call(c) => self.reaches_in(&c.own, at, slots, seen),
            Ref::FnVar(n) => {
                let mut bound = Vec::new();
                for t in &self.program[..at] {
                    nodes(&t.pipe, &mut |q| {
                        if let Pipe::Bind(Slot::Local(m, Holds::Fn(..)), v, _) = q
                            && m == n
                        {
                            bound.push(v.clone());
                        }
                    });
                }
                bound.iter().any(|v| first(seen, Arc::as_ptr(v).cast()) && self.reaches_in(v, at, slots, seen))
            }
        })
    }

    /// Which of `replaced` the items `items` lists read, the steps for which `apart` holds left
    /// out: each item needs, where it is read, the definitions it expands or chooses, and so do
    /// the definitions it needs.
    pub(crate) fn needed(&self, apart: &dyn Fn(usize) -> bool) -> Vec<bool> {
        let old = |d: &Def| self.replaced.0.iter().position(|o| std::ptr::eq(&*o.def, d));
        let mut need = vec![false; self.replaced.0.len()];
        let mut work = Vec::new();
        let read = |p: &Pipe, out: Option<&Arc<RoleCall>>, need: &mut Vec<bool>, work: &mut Vec<usize>| {
            let held = refs(p).into_iter().filter_map(|r| match r {
                Ref::Role(r) => old(&r.def),
                Ref::Call(c) if !c.def.late() => old(&c.def),
                Ref::Call(_) | Ref::FnVar(_) => None,
            });
            for k in held.chain(out.and_then(|r| old(&r.def))) {
                if !need[k] {
                    need[k] = true;
                    work.push(k);
                }
            }
        };
        for (j, d) in self.defs.iter().enumerate().skip(self.default_defs) {
            if !d.method && !self.imported(j) {
                read(&d.body, d.out.as_ref(), &mut need, &mut work);
            }
        }
        for (i, t) in self.program.iter().enumerate().skip(self.shown_from) {
            if !apart(i) {
                read(&t.pipe, None, &mut need, &mut work);
            }
        }
        while let Some(k) = work.pop() {
            let d = self.replaced.0[k].def.clone();
            read(&d.body, d.out.as_ref(), &mut need, &mut work);
        }
        need
    }

    /// Keeps of `replaced` the definitions the items listed read (`needed`).
    pub(crate) fn prune_replaced(&mut self) {
        if self.replaced.0.is_empty() {
            return;
        }
        let mut need = self.needed(&|_| false).into_iter();
        self.replaced.0.retain(|_| need.next() == Some(true));
    }
}
