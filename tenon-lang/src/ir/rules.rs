//! The rules lowering decides on terms as written: what a parameter's argument is read as,
//! what a call of a `def` that is not `@inline` is given, tail calls and the scopes of global
//! variables.

use crate::sema::ast::{Args, Facts, Fun, Head, Holds, Pipe, Slot};
use crate::host::builtins::{BuiltinRef, Impl};
use crate::sema::defs::Def;
use crate::types::{Param, Ty};

/// How an argument of a parameter of a type is read: as a value, a tuple or a function.
pub(crate) enum ArgKind {
    Plain,
    Tuple,
    Function,
}

impl ArgKind {
    pub(crate) fn of(t: &Ty) -> ArgKind {
        match t {
            Ty::Foreign(..) | Ty::Sum(_) | Ty::Rec(_) | Ty::Var(_) => ArgKind::Plain,
            Ty::Tuple(_) => ArgKind::Tuple,
            _ => ArgKind::Function,
        }
    }
}

/// What a call of a `def` that is not `@inline` is given.
pub(crate) struct DefFrame {
    /// A call has a frame: it has a function parameter, or the body reads a parameter by its
    /// argument (`Slot::Param`).
    pub(crate) fns: bool,
    /// A call that leaves out its last parameter is given the value it is fed for it: the body
    /// takes no step's value, and that parameter takes no value of a type a step passes on.
    pub(crate) fills: bool,
    /// That parameter is a function parameter.
    pub(crate) fns_last: bool,
    /// The body may bind a global variable in the call's scope (`may_bind`).
    binds: bool,
}

impl DefFrame {
    pub(crate) fn of(d: &Def) -> DefFrame {
        let fns = d.params.iter().any(|p| matches!(p.ty, Ty::Fn(..))) || crate::sema::defs::any(&d.body, false, &mut |q| matches!(q, Pipe::Var(Slot::Param(..))));
        let fills = !d.step() && d.params.last().is_some_and(|p| !p.ty.is_value());
        let fns_last = d.params.last().is_some_and(|p| matches!(p.ty, Ty::Fn(..)));
        // A sequence scopes itself where it needs to (`Fb::seq`).
        let binds = !matches!(*d.body, Pipe::Seq(_)) && may_bind(&d.body, &mut Facts::default());
        DefFrame { fns, fills, fns_last, binds }
    }

    /// The body may bind a global variable in the call's scope.
    pub(crate) fn binds(&self) -> bool {
        self.binds
    }
}

/// Whether the call `args` of `b` in tail position makes its branches or the arguments of its
/// `@tail` parameters in tail position too: a `case` or a built-in with `@tail` parameters, fed
/// as it is, giving a value, not run in place.
pub(crate) fn tail_builtin(b: &BuiltinRef, args: &Args) -> bool {
    let plain = args.cell.joint().is_none_or(|j| j.plain);
    if !plain || b.sig.gives_nothing() || crate::interp::eval::same_call(b, args) {
        return false;
    }
    let written = crate::sema::flow::written_last_at(b, args).is_some();
    if !written && crate::interp::eval::compares_structurally(b, args) {
        return false;
    }
    matches!(b.imp, Impl::Case(_)) || b.sig.params.iter().any(|p| p.tail)
}

/// Whether `p` may call `d` in tail position.
pub(crate) fn calls_itself(p: &Pipe, d: &Def) -> bool {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| calls_itself(p, d));
    }
    match p {
        Pipe::Seq(ps) => ps.last().is_some_and(|q| calls_itself(q, d)),
        Pipe::Choice(c) => matches!(c.pick().map(|k| c.reading(k)), Some(Ok(q)) if calls_itself(q, d)),
        Pipe::App(Fun::Def(c), args) if c.def.inline => calls_itself(&c.body, d) || args.iter().any(|a| calls_itself(a, d)),
        Pipe::App(Fun::Def(c), _) => c.def.name == d.name && c.def.module == d.module,
        Pipe::App(Fun::Builtin(b), args) => {
            let tail = matches!(b.imp, Impl::Case(_)) || b.sig.params.iter().any(|p| p.tail);
            tail && args.iter().any(|a| calls_itself(a, d))
        }
        _ => false,
    }
}

/// Whether a call of `d` is one of `me` by name, which a late call resolves to `me` itself
/// where `me` is the definition its name has.
pub(crate) fn is_self_call(d: &Def, me: &Def) -> bool {
    !d.inline && d.name == me.name && d.module == me.module
}

/// Whether the call of `d` whose first `n` arguments are `args` passes each function parameter
/// of the function it is written in on as it is, at its own place and fed as it is.
pub(crate) fn passes_through(d: &Def, args: &Args, n: usize) -> bool {
    d.params.iter().enumerate().filter(|(_, p)| matches!(p.ty, Ty::Fn(..))).all(|(i, _)| {
        i < n && args.cell.wrap(i).is_none() && matches!(&args[i], Pipe::Var(Slot::Param(j, _, cell)) if *j == i && cell.joint().is_none_or(|j| j.plain))
    })
}

/// Whether running `p` as a step of a sequence may bind a global variable in that sequence's
/// scope: an assignment there, in the body of an `@inline` call or in an argument it reads
/// there, or in a function parameter, function variable or function value it applies.
/// `found` holds what it found of the nodes before.
pub(crate) fn may_bind(p: &Pipe, found: &mut Facts<bool>) -> bool {
    binds_in(p, &Inside(None), &Holes(None), found)
}

/// `may_bind` of `p` written in the body of an `@inline` call with the arguments `args`.
pub(crate) fn may_bind_inside(p: &Pipe, args: &[Pipe], found: &mut Facts<bool>) -> bool {
    let args: Vec<bool> = args.iter().map(|a| may_bind(a, found)).collect();
    binds_in(p, &Inside(Some(&args)), &Holes(None), found)
}

/// Whether each argument of the `@inline` call whose body is under way may bind where it is written.
struct Inside<'p>(Option<&'p [bool]>);

/// The parameters left of the applications (`Apply`) whose calls are under way, innermost first.
struct Holes<'p>(Option<(&'p [Param], &'p Holes<'p>)>);

impl Holes<'_> {
    /// The argument `Slot::Given(k)` reads may be a function, which may bind where it runs.
    fn function(&self, k: usize) -> bool {
        let mut at = self;
        let mut any = false;
        while let Some((hs, outer)) = at.0 {
            any = true;
            if hs.get(k).is_none_or(|p| matches!(ArgKind::of(&p.ty), ArgKind::Function)) {
                return true;
            }
            at = outer;
        }
        !any
    }
}

// A junction or conversion runs as a call of a `def`, which scopes its own body, or of a
// built-in given the site as a step: only the site's arguments may bind here.
fn binds_in(p: &Pipe, inside: &Inside, holes: &Holes, found: &mut Facts<bool>) -> bool {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| binds_in(p, inside, holes, found));
    }
    let alone = inside.0.is_none() && holes.0.is_none();
    if alone && let Some(b) = found.get(p) {
        return b;
    }
    let b = match p {
        Pipe::Bind(Slot::Global(_), ..) => true,
        Pipe::Apply(a) => match &a.head {
            Head::Call { call, .. } => binds_in(call, inside, &Holes(Some((&a.holes, holes))), found),
            Head::Value(..) => true,
        },
        Pipe::FnValue(q) => binds_in(q, inside, holes, found),
        Pipe::Var(Slot::Param(i, ..)) => inside.0.is_none_or(|args| args.get(*i).is_some_and(|b| *b)),
        Pipe::Var(Slot::Given(k)) => holes.function(*k),
        Pipe::Var(Slot::Local(_, Holds::Fn(..))) => true,
        Pipe::App(Fun::Def(c), args) if c.def.inline => {
            let args: Vec<bool> = args.iter().map(|q| binds_in(q, inside, holes, found)).collect();
            args.iter().any(|b| *b) || binds_in(&c.body, &Inside(Some(&args)), holes, found)
        }
        Pipe::App(_, args) => args.iter().any(|q| binds_in(q, inside, holes, found)),
        Pipe::Seq(ps) => ps.iter().any(|q| binds_in(q, inside, holes, found)),
        Pipe::Tuple(ps, _) => ps.iter().any(|(q, _)| binds_in(q, inside, holes, found)),
        Pipe::Bind(_, q, _) | Pipe::Unpack(_, q) => binds_in(q, inside, holes, found),
        Pipe::Choice(c) => c.readings.iter().flatten().any(|q| binds_in(q, inside, holes, found)),
        Pipe::Lit(_) | Pipe::Name(_) | Pipe::Var(_) => false,
    };
    if alone {
        found.put(p, b);
    }
    b
}
