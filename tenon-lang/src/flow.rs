//! The check of a pipeline by types: what each step gives, of which type, and how each value
//! is fed to the function it goes to (`infer::Infer::junction`), written into the node's cell
//! for the run (`ast::Joint`). The same walk infers the types of a function's parameters: a
//! junction whose rule depends on a type not known yet waits until a later use fixes it.

use super::ast::{Apply, Args, Cell, Choice, Fun, Head, Holds, On, Pipe, Slot, show_expr};
use super::builtins::{Builtin, BuiltinRef};
use super::defs::Call;
use super::infer::{Allow, At, Fault, Infer, Inst, Kind, Own, Rule, Take, TupleUse, Who};
use super::sym::{Name, Sym};
use super::types::{Rep, Sig, Ty};

/// The function a call calls, for the messages of its junctions.
#[derive(Clone, Copy)]
enum Callee<'a> {
    Builtin(&'a BuiltinRef),
    Def(&'a Call),
}

impl<'a> Callee<'a> {
    fn name(self) -> &'a str {
        match self {
            Callee::Builtin(b) => b.name.as_str(),
            Callee::Def(c) => &c.def.name,
        }
    }

    /// The parameter an argument at position `i` is for, as its signature writes it.
    fn param(self, cx: &Infer, i: usize) -> String {
        match self {
            Callee::Builtin(b) => b.sig.param(i).map(|p| p.to_string()).unwrap_or_default(),
            Callee::Def(c) => def_sig(cx, c).0.param(i).map(|p| p.to_string()).unwrap_or_default(),
        }
    }

    fn sig(self, cx: &Infer) -> String {
        match self {
            Callee::Builtin(b) => b.sig.to_string(),
            Callee::Def(c) => def_sig(cx, c).0.to_string(),
        }
    }
}

/// The parameter an argument goes to, for messages: `f takes p:TYPE`.
#[derive(Clone)]
enum Owner<'a> {
    Param(Callee<'a>, usize),
    Last(&'a Call),
    Apply(&'a Apply, Ty),
}

impl Owner<'_> {
    fn show(&self, cx: &Infer) -> String {
        match self {
            Owner::Param(c, i) => format!("{} takes {}", c.name(), c.param(cx, *i)),
            Owner::Last(c) => format!("{} takes {}", c.def.name, def_sig(cx, c).0.last.as_ref().unwrap()),
            Owner::Apply(a, t) => format!("{} takes {}", a.name(), cx.zonk(t)),
        }
    }
}

/// The error where `g`, the function value of a call with no previous step's output to fill
/// it, goes where `wanted` (`size takes t:term`, `+ needs a num`).
fn no_output(cx: &Infer, g: &Ty, wanted: &str) -> String {
    format!("{} gives {} here, where {wanted} {}", cx.unfilled_name(g).unwrap_or_default(), cx.zonk(g), no_output_note(cx))
}

/// Why a step has no previous output: it starts a function's body, a module's statements or the
/// program.
pub(crate) fn no_output_note(cx: &Infer) -> String {
    match (&cx.module, cx.own.is_empty()) {
        (_, false) => "(the body starts with no previous output)".into(),
        (Some(m), true) => format!("(module {m} starts with no previous output)"),
        (None, true) => "(the program starts with no previous output)".into(),
    }
}

/// Whether messages name `t` by a noun, `a NAME` (`a num`, `a term`): a foreign type without
/// parameters, which an error for a value given where it is read says the value is not.
fn noun(cx: &Infer, t: &Ty) -> bool {
    matches!(&cx.resolve(t), Ty::Foreign(_, ts) if ts.is_empty())
}

/// `, not a NAME` where `t` is a type `noun` names, else nothing.
fn not_what(cx: &Infer, t: &Ty) -> String {
    match noun(cx, t) {
        true => format!(", not {}", what(cx, t)),
        false => String::new(),
    }
}

/// `a gives g` where `w` is taken, and why where `a` is the function value of a step no junction
/// fills.
fn step_gives(cx: &Infer, a: &Pipe, g: &Ty, w: &Ty) -> String {
    format!("{} gives {}{}{}", super::ast::stage(a), cx.zonk(g), not_what(cx, w), unfed(cx, a, g, None))
}

/// Why `a`, or the last step of `a`, gives the function value `g`: no junction fills it, or it is
/// a call with no previous output, which `start` (`no_output_note`) then says.
pub(crate) fn unfed(cx: &Infer, a: &Pipe, g: &Ty, start: Option<&str>) -> String {
    let last = match a {
        Pipe::Seq(ps) => ps.last(),
        a => Some(a),
    };
    if last.and_then(|a| a.cell()).is_some_and(|c| c.unfilled()) {
        return " (no @junction here hands it the value it reads)".into();
    }
    match (start, a, cx.resolve(g)) {
        (Some(s), Pipe::App(..) | Pipe::Apply(_), Ty::Fn(..)) => format!(" {s}"),
        _ => String::new(),
    }
}

/// A value of type `t`, for messages: `a num`, `a list`, ...
fn what(cx: &Infer, t: &Ty) -> String {
    match &cx.resolve(t) {
        Ty::Fn(..) => "a function".into(),
        Ty::Nothing => "none".into(),
        t if t.elem().is_some_and(|e| matches!(cx.resolve(e), Ty::Foreign(..) | Ty::Var(_))) => "a list".into(),
        Ty::Foreign(e, ts) if ts.is_empty() => format!("a {}", e.name()),
        t => cx.zonk(t).to_string(),
    }
}

/// The error where the step after one that gives `given` (`f gives num`, `f got 1 of its 2
/// arguments, so it gives num->num`) does not take it (`g takes t:term`).
pub(crate) fn mismatch(given: &str, takes: &str) -> String {
    format!("{given}; {takes}")
}

/// The error where `e` gives `g`, of a type with a `@default` (`X?`), where what it holds is
/// needed.
fn opt_needed(cx: &Infer, e: &str, g: &Ty) -> String {
    let g = cx.zonk(g);
    let x = super::sums::defaulted(&g).map_or_else(|| g.clone(), |(x, _)| x);
    let x = x.to_string();
    let an = if matches!(x.as_str(), "a" | "e" | "i" | "o") { "an" } else { "a" };
    format!("{e} gives {g}, where {an} {x} is needed: {}", write_default(cx, &g, e))
}

/// The hint that writes the `@default` of the type of `g` around `e`: `write (else D e)`.
fn write_default(cx: &Infer, g: &Ty, e: &str) -> String {
    let g = cx.zonk(g);
    let f = super::sums::defaulted(&g).map_or_else(String::new, |(_, f)| super::names::shown(f.module, f.name));
    format!("write ({f} D {e})")
}

/// `t` with fresh variables of `cx` for its type variables.
pub(crate) fn fresh_vars(cx: &mut Infer, t: &Ty) -> Ty {
    match t.has_vars() {
        true => seed(cx, t),
        false => t.clone(),
    }
}

/// Whether the types `a` and `b`, their variables apart, can be the same type.
pub(crate) fn unifiable(a: &Ty, b: &Ty) -> bool {
    let mut cx = Infer::none();
    let a = fresh_vars(&mut cx, a);
    let b = fresh_vars(&mut cx, b);
    cx.unify(&a, &b)
}

/// The most general type both `a` and `b` are instances of, their variables apart; `None`
/// where they do not unify.
pub(crate) fn meet(a: &Ty, b: &Ty) -> Option<Ty> {
    let mut cx = Infer::none();
    let a = fresh_vars(&mut cx, a);
    let b = fresh_vars(&mut cx, b);
    cx.unify(&a, &b).then(|| cx.zonk(&a))
}

/// Whether a value of type `have` goes where `want` is taken, the type variables of either
/// taken as unknown types: a function as a junction converts it.
pub(crate) fn fits(have: &Ty, want: &Ty) -> bool {
    let mut cx = Infer::none();
    let have = fresh_vars(&mut cx, have);
    let want = fresh_vars(&mut cx, want);
    match (&have, &want) {
        (Ty::Fn(..), Ty::Fn(..)) => cx.fn_fits(&have, &want),
        _ => cx.fits(&have, &want),
    }
}

/// Whether `a`, where a function is taken, is a function written alone, which is its function
/// value; not an `@inline` one, whose body is put in place.
fn bare(a: &Pipe) -> bool {
    if crate::eval::stack_low() {
        return crate::eval::on_new_stack(|| bare(a));
    }
    let given = |args: &[Pipe]| args.iter().all(|q| matches!(q, Pipe::Var(Slot::Given(_))));
    let inline = |f: &Fun| matches!(f, Fun::Def(c) if c.def.inline);
    match a {
        Pipe::App(f, args) => args.is_empty() && !inline(f),
        Pipe::Apply(x) => match &x.head {
            Head::Call { call: Pipe::App(f, args), .. } => given(args) && !inline(f),
            Head::Value(f, args) => args.is_empty() && bare(f),
            _ => false,
        },
        Pipe::Var(Slot::Param(..) | Slot::Local(_, Holds::Fn(..))) => true,
        _ => false,
    }
}

/// The signature of a call of the `def` `c`; for a call of the function whose body is
/// checked, with the types it has there, and true.
fn def_sig<'c>(cx: &Infer, c: &'c Call) -> (std::borrow::Cow<'c, Sig>, bool) {
    let s = super::defs::sig_ref(&c.def);
    let Some(own) = cx.own.iter().find(|o| c.def.is_full(o.full)) else {
        let ws = c.def.wheres.get();
        return match ws.is_empty() {
            true => (std::borrow::Cow::Borrowed(s), false),
            false => (std::borrow::Cow::Owned(Sig { wheres: ws, ..s.clone() }), false),
        };
    };
    let mut s = super::types::Sig { settles: Default::default(), ..s.clone() };
    let k = s.params.len();
    let (params, previous) = match own.params.len() {
        n if n == k => (&own.params[..], own.last.clone()),
        n if n == k + 1 && s.last.is_some() => (&own.params[..k], own.params[k].clone()),
        _ => return (std::borrow::Cow::Owned(s), false),
    };
    for (p, t) in s.params.iter_mut().zip(params) {
        p.ty = cx.zonk(t);
    }
    if let Some(i) = s.last.as_mut() {
        i.ty = cx.zonk(&previous);
    }
    s.result = cx.zonk(&own.result);
    (std::borrow::Cow::Owned(s), true)
}

/// What the step `p` gives on a value of type `previous` (`Ty::Nothing` where the step has no
/// previous output: the top level of a program before a step gives a value).
pub(crate) fn step<'a>(cx: &mut Infer<'a>, p: &'a Pipe, previous: &Ty) -> Result<Ty, String> {
    if crate::eval::stack_low() {
        return crate::eval::on_new_stack(|| step(cx, p, previous));
    }
    let t = match p {
        Pipe::Seq(ps) => {
            let mut t = previous.clone();
            let mut before = None;
            for q in ps {
                t = step(cx, q, &t).map_err(|e| fn_given(cx, before, e))?;
                if super::eval::step_kind(q) != super::eval::StepKind::Nothing {
                    before = Some(q);
                }
            }
            Ok(t)
        }
        Pipe::App(Fun::Builtin(b), args) if b.sig.is_op() => {
            expression(cx, previous, p, &args.cell, |cx, on| infix_call(cx, b, args, on, p))
        }
        Pipe::App(Fun::Builtin(b), args) => builtin_call(cx, b, args, previous, None),
        Pipe::App(Fun::Def(c), args) => def_call(cx, c, args, previous, p),
        Pipe::Tuple(ps, cell) => positions(cx, ps, cell.clone(), previous),
        Pipe::Unpack(slots, e) => {
            let t = step(cx, e, previous)?;
            let mut takes = Vec::new();
            for (i, x) in slots.iter().enumerate() {
                match x {
                    Slot::Local(n, Holds::Value) => match cx.local(*n) {
                        None => {
                            let v = cx.fresh();
                            cx.bind_local(*n, v.clone());
                            takes.push((i, Take::New(v)));
                        }
                        Some(had) => takes.push((i, Take::Again(*n, had))),
                    },
                    Slot::Local(n, Holds::Fn(f, _)) => takes.push((i, Take::Fn(*n, f.clone()))),
                    _ => {}
                }
            }
            cx.tuple_use(TupleUse { ty: t, takes, slots, of: e })?;
            Ok(previous.clone())
        }
        Pipe::Var(Slot::Local(n, Holds::Value)) => match param_value(cx, n)? {
            Some(t) => Ok(t),
            None => Ok(cx.local(*n).unwrap_or_else(|| cx.fresh())),
        },
        Pipe::Var(Slot::Param(i, _, cell)) => param_step(cx, *i, previous, cell.clone(), p),
        Pipe::Var(Slot::Local(n, Holds::Fn(t, cell))) => {
            match t {
                _ if matches!(cx.resolve(previous), Ty::Nothing) => Ok(cx.unfilled(&n.to_string(), t)),
                Ty::Fn(a, r) if t.reads_given() => {
                    cx.site(Kind::Filled, None, || n.to_string());
                    let why = move |cx: &Infer, _, g: &Ty, a: &Ty| {
                        Some(format!("{n} takes {a}; here it gets {}", what(cx, g)))
                    };
                    cx.junction(Rule::Last, previous, a, r, At::Feed(cell.clone()), Allow::Any, None, why)
                }
                t => Ok(t.clone()),
            }
        }
        Pipe::Var(Slot::Global(i)) => Ok(global_type(cx, *i)),
        Pipe::Var(Slot::Given(_)) => Ok(cx.fresh()),
        Pipe::Bind(Slot::Local(n, Holds::Value), q, _) => {
            let t = value_step(cx, q, previous, |_| format!("{} is bound", n.written()))?;
            if cx.unfilled_name(&t).is_some() {
                let f = cx.zonk(&t);
                return Err(format!("{} gives {f}, a function value: a variable holds one where its type is written, as in {}:{f} = ...", super::ast::stage(q), n.written()));
            }
            bind_local(cx, *n, &t, &|| super::ast::stage(q))?;
            Ok(previous.clone())
        }
        Pipe::Bind(Slot::Local(n, Holds::Fn(t, _)), q, _) if super::ast::is_given(q) => {
            if !cx.fn_runs_as(previous, t) {
                return Err(format!("{} holds {t}; the value it is bound to is {}", n.written(), cx.zonk(previous)));
            }
            Ok(previous.clone())
        }
        Pipe::Bind(Slot::Local(_, Holds::Fn(t, _)), q, cell) if t.reads_given() => {
            let Ty::Fn(a, r) = t else { unreachable!("a function type") };
            let as_is = bare(q);
            if as_is {
                cx.bare_next();
            }
            let gives = step(cx, q, a);
            let as_is = as_is && cx.bare_done();
            let gives = gives?;
            cx.site(if as_is { Kind::FnValue } else { Kind::Result }, None, || super::ast::stage(q));
            cx.junction(Rule::Arg, &gives, r, r, At::Feed(cell.clone()), Allow::Any, None, move |cx, _, g, _| Some(format!("{} gives {}; it is bound to {t}", super::ast::stage(q), cx.zonk(g))))?;
            Ok(previous.clone())
        }
        Pipe::Bind(Slot::Local(n, Holds::Fn(t, _)), q, _) => {
            let g = step(cx, q, previous)?;
            if !cx.fn_runs_as(&g, t) {
                return Err(format!("{n} holds {t}; {} gives {}", super::ast::stage(q), cx.zonk(&g)));
            }
            Ok(previous.clone())
        }
        Pipe::Bind(Slot::Global(i), e, cell) => {
            let i = *i;
            let bound = move |_: &Infer| format!("{} is bound", super::vars::var(i).shown());
            match super::vars::type_of(i) {
                Some(had) => {
                    let t = value_step(cx, e, previous, bound)?;
                    let want = had.clone();
                    cx.site(Kind::Value, None, move || super::vars::var(i).shown());
                    cx.junction(Rule::Arg, &t, &had, &had, At::Feed(cell.clone()), Allow::Whole, None, move |cx, f, g, _| {
                        let g = cx.zonk(g);
                        let e = show_expr(e, 0);
                        let write = if f == Fault::Default { format!("; {}", write_default(cx, &g, &e)) } else { String::new() };
                        Some(format!("{} holds {want}, so it cannot be bound to {g}: {e} gives {g}{write}", super::vars::var(i).shown()))
                    })?;
                }
                None => cx.defined = Some(value_step(cx, e, previous, bound)?),
            }
            Ok(previous.clone())
        }
        Pipe::Bind(..) => unreachable!("a parameter is not assigned"),
        Pipe::Apply(a) => apply(cx, a, previous),
        Pipe::Choice(c) => previous_choice(cx, c, previous),
        Pipe::Lit(l) => Ok(l.ty().clone()),
        Pipe::Name(_) => Ok(previous.clone()),
        Pipe::FnValue(f) => match &**f {
            Pipe::App(Fun::Builtin(b), args) => {
                let inst = cx.instance(b.sig);
                if b.constrained {
                    cx.wants(&inst, args.cell.clone(), || Who::Named(super::sym::Full::new(b.module, b.name)));
                }
                Ok(inst.ty(&fn_type(b.sig)).into_owned())
            }
            Pipe::App(Fun::Def(c), args) => match def_sig(cx, c) {
                (s, true) => {
                    wants_call(cx, c, &Inst::plain(&s), true, args.cell.clone());
                    Ok(fn_type(&s))
                }
                (s, false) => {
                    let inst = cx.instance(&s);
                    if !c.def.inline {
                        wants_call(cx, c, &inst, false, args.cell.clone());
                    }
                    Ok(inst.ty(&fn_type(&s)).into_owned())
                }
            },
            _ => Ok(cx.fresh()),
        },
    }?;
    if cx.record
        && let Some(c) = p.cell()
    {
        cx.nodes.push((c, t.clone(), cx.body));
    }
    Ok(t)
}

/// The expression `e`, a call written with an operator whose cell is `cell`, given a value of
/// type `previous` and checked by `f` on the value it takes (`Infer::end_expression`).
fn expression<'a>(
    cx: &mut Infer<'a>, previous: &Ty, e: &'a Pipe, cell: &Cell,
    f: impl FnOnce(&mut Infer<'a>, &Ty) -> Result<Ty, String>,
) -> Result<Ty, String> {
    if matches!(cx.resolve(previous), Ty::Nothing) || cx.in_expression(previous) {
        return f(cx, previous);
    }
    let on = cx.start_expression();
    let t = f(cx, &on);
    let why = move |cx: &Infer, _, g: &Ty, p: &Ty| {
        Some(format!("{} takes {}; here it gets {}", show_expr(e, 0), cx.zonk(p), what(cx, g)))
    };
    cx.end_expression(previous, t, At::Feed(cell.clone()), || show_expr(e, 0), why)
}

/// The steps `ps` of a `@junction` or `@convert` body on `previous`: each after a step that
/// gives a value is checked on none, no value flowing between them.
fn separate_steps<'a>(cx: &mut Infer<'a>, ps: &'a [Pipe], previous: &Ty) -> Result<Ty, String> {
    let mut t = previous.clone();
    let mut flows = false;
    for q in ps {
        let got = step(cx, q, if flows { &super::types::NOTHING } else { &t })?;
        if super::eval::step_kind(q) != super::eval::StepKind::Nothing {
            (t, flows) = (got, true);
        } else if !flows {
            t = got;
        }
    }
    Ok(t)
}

/// The error `e` of a step given a function value by the step `before`, as that step says
/// what it gives: `f1 got 2 of its 3 arguments, so it gives ...; f2 takes g:[term]`.
pub(crate) fn fn_given(cx: &Infer, before: Option<&Pipe>, e: String) -> String {
    let Some((takes, _)) = e.split_once("; here it gets a function") else { return e };
    if let Some(Pipe::Var(Slot::Local(n, Holds::Fn(t, _)))) = before {
        return format!("{n} gives {t} here, where {takes} {}", no_output_note(cx));
    }
    let Some(p) = before.filter(|p| super::elab::gives_fn(p).is_some()) else { return e };
    match p {
        Pipe::Apply(a) if a.unfilled() => format!("{}, where {takes} {}", super::elab::says_fn(p), no_output_note(cx)),
        p => mismatch(&super::elab::says_fn(p), takes),
    }
}

/// What the steps `c` after a call that may give no value give on `previous`: those read
/// without a previous step's output where that is none, else those read with one; once that is
/// known, as the group's bodies are checked (`Infer::choose`). An argument's readings are
/// picked where the call is checked (`chosen`).
fn previous_choice<'a>(cx: &mut Infer<'a>, c: &'a Choice, previous: &Ty) -> Result<Ty, String> {
    if c.on == On::Arg {
        return Err(format!("internal error: the argument {} is read apart from its call", super::ast::show(&Pipe::Choice(std::sync::Arc::new(c.clone())))));
    }
    if let Some(k) = previous_reading(cx, previous) {
        c.picked.set_pick(k);
        return step(cx, c.reading(k)?, previous);
    }
    let out = cx.fresh();
    let (decide, on, gives) = (previous.clone(), previous.clone(), out.clone());
    cx.wait(Box::new(move |cx| previous_reading(cx, &decide)), Box::new(|_| Choice::PREVIOUS), Box::new(move |cx, k| {
        c.picked.set_pick(k);
        let q = c.reading(k)?;
        let t = step(cx, q, &on)?;
        match cx.unify(&gives, &t) {
            true => Ok(()),
            false => Err(format!("{} gives {}, where {} is taken", super::ast::stage(q), cx.zonk(&t), cx.zonk(&gives))),
        }
    }));
    Ok(out)
}

/// Whether a step on a value of type `t` has a previous step's output: `None` while `t` is not
/// known.
fn previous_reading(cx: &Infer, t: &Ty) -> Option<usize> {
    match cx.resolve(t) {
        Ty::Var(_) => None,
        Ty::Nothing => Some(Choice::NO_PREVIOUS),
        _ => Some(Choice::PREVIOUS),
    }
}

/// What the step `p`, written where a value is taken (`wanted`, `id takes x:a`), gives on
/// `previous`; an error where it gives none.
fn value_step<'a>(cx: &mut Infer<'a>, p: &'a Pipe, previous: &Ty, wanted: impl FnOnce(&Infer) -> String) -> Result<Ty, String> {
    if let Some(f) = super::ast::no_value_of(p) {
        return Err(format!("{f} gives no value, where {}", wanted(cx)));
    }
    if let Pipe::App(Fun::Def(c), _) = p
        && c.def.open
    {
        let r = def_sig(cx, c).0.result.clone();
        let error = format!("{} gives no value, where {}", c.def.shown(), wanted(cx));
        match cx.resolve(&r) {
            Ty::Nothing => return Err(error),
            Ty::Var(_) => {
                let decide = |cx: &Infer, r: &Ty| match cx.resolve(r) {
                    Ty::Var(_) => None,
                    Ty::Nothing => Some(0),
                    _ => Some(1),
                };
                cx.wait(Box::new(move |cx| decide(cx, &r)), Box::new(|_| 1), Box::new(move |_, k| if k == 0 { Err(error) } else { Ok(()) }));
            }
            _ => {}
        }
        return step(cx, p, previous);
    }
    let t = step(cx, p, previous)?;
    match p {
        Pipe::FnValue(f) if let Some(n) = super::ast::no_value_of(f) => Err(format!("{n} has no result, and a function without a result is no value, where {}", wanted(cx))),
        _ => Ok(t),
    }
}

/// The type of the function value of `s`: its parameters, its last parameter last, to its result.
pub(crate) fn fn_type(s: &Sig) -> Ty {
    let ps: Vec<Ty> = s.params.iter().chain(&s.last).map(|p| p.ty.clone()).collect();
    Ty::function(&ps, s.result.clone())
}

/// Binds the local variable `n` to a value of type `t`, which `q` gives: a variable has one
/// type, so a later binding gives that type too.
fn bind_local(cx: &mut Infer, n: Name, t: &Ty, from: &dyn Fn() -> String) -> Result<(), String> {
    match cx.local(n) {
        None => {
            cx.bind_local(n, t.clone());
            Ok(())
        }
        Some(had) => cx.rebind(n, &had, t, from),
    }
}

/// Why the value `e`, which gives `g`, does not go where `w` is read (`wanted`): an `X?` where an
/// `X` goes, a list a call gave by mapping where its element goes, or a value of another type.
fn value_error(cx: &Infer, f: Fault, g: &Ty, w: &Ty, e: &Pipe, wanted: &str) -> String {
    match e {
        e if f == Fault::Default => opt_needed(cx, &show_expr(e, 0), g),
        _ if f == Fault::NoPrevious => no_output(cx, g, wanted),
        _ if let Some(m) = mapped(cx, e, g, w) => m,
        Pipe::Apply(a) if a.unfilled() => format!("{} gives {} here, where {wanted} {}", a.name(), cx.zonk(g), no_output_note(cx)),
        Pipe::Apply(_) if matches!(cx.resolve(g), Ty::Fn(..)) => mismatch(&super::elab::says_fn(e), wanted),
        Pipe::Var(Slot::Local(n, _)) => format!("{} holds {}, not {}", n.written(), cx.zonk(g), what(cx, w)),
        Pipe::Var(Slot::Global(i)) => format!("{} holds {}, not {}", super::vars::var(*i).shown(), cx.zonk(g), what(cx, w)),
        e => format!("{} gives {}, not {}", show_expr(e, 0), cx.zonk(g), what(cx, w)),
    }
}

/// The error where the call `e` gave the list `g` by feeding each element of a list to its last
/// parameter, and its element type is the `w` taken: write the element.
fn mapped(cx: &Infer, e: &Pipe, g: &Ty, w: &Ty) -> Option<String> {
    let list = cx.resolve(g);
    let x = list.elem()?;
    if !unifiable(&cx.zonk(x), &cx.zonk(w)) {
        return None;
    }
    let each = |a: &Args| a.cell.joint().is_some_and(|j| j.junction.is_some() && !j.applies);
    match e {
        Pipe::App(Fun::Builtin(b), args) if each(args) && b.sig.last.is_some() => Some(element(b, &args[..written_last_at(b, args).unwrap_or(args.len())])),
        Pipe::App(Fun::Def(c), args) if each(args) => {
            let d = &c.def;
            let sig = def_sig(cx, c).0;
            Some(match d.implicit().is_some() {
                true => format!("{} takes one element and here it gets a list: write ({} ... X), X one element of it", d.name, d.name),
                false => format!("{} takes {} and gives {}; here it gets a list: write ({} X), X one element of it", d.name, sig.last.as_ref()?, sig.result, d.name),
            })
        }
        Pipe::Seq(ps) => ps.last().and_then(|q| mapped(cx, q, g, w)),
        // A name written alone is the same call as the name in parentheses.
        Pipe::Apply(a) if a.feed.joint().is_some_and(|j| j.junction.is_some() && !j.applies) => match &a.head {
            Head::Call { written: Pipe::App(Fun::Builtin(b), args), .. } if b.sig.last.is_some() => Some(element(b, args)),
            Head::Call { written: Pipe::App(Fun::Def(c), _), .. } => {
                let d = &c.def;
                let sig = def_sig(cx, c).0;
                Some(match d.implicit().is_some() {
                    true => format!("{} takes one element and here it gets a list: write ({} ... X), X one element of it", d.name, d.name),
                    false => format!("{} takes {} and gives {}; here it gets a list: write ({} X), X one element of it", d.name, sig.last.as_ref()?, sig.result, d.name),
                })
            }
            _ => None,
        },
        _ => None,
    }
}

/// The check of the call `e` of the built-in `b` written with an operator, with `args` on
/// `previous`: `==` with its sides of one type, compared by `Value::same` where the implementation
/// of `eq` it finds is structural; a method whose two operands are of its trait's type has
/// their types compared first, so an error names an operand; any other as a call without a
/// last parameter.
fn infix_call<'a>(cx: &mut Infer<'a>, b: &'a BuiltinRef, args: &'a Args, previous: &Ty, e: &'a Pipe) -> Result<Ty, String> {
    let (written, name) = cx.infix.unwrap_or_else(|| (e, super::lexer::written_name(&b.name)));
    let who = Who::Expr(written.clone());
    if super::traits::core(super::traits::Core::Eq).is_some_and(|t| *b == t.methods[0]) {
        let (x, y) = (step(cx, &args[0], previous)?, step(cx, &args[1], previous)?);
        // A side whose type is not known yet takes the other's, once the check tells it.
        let (g, w, first) = match cx.resolve(&x) {
            Ty::Var(_) => (x.clone(), y.clone(), true),
            _ => (y.clone(), x.clone(), false),
        };
        cx.site(Kind::Value, None, move || show_expr(written, 0));
        cx.junction(Rule::Arg, &g, &w, &w, At::Nowhere, Allow::AsIs, None, move |cx, _, g, w| Some(match first {
            true => compares(cx, &show_expr(written, 0), args, g, w),
            false => compares(cx, &show_expr(written, 0), args, w, g),
        }))?;
        cx.want(super::infer::Need::Compare, vec![x], args.cell.clone(), who);
        return Ok(b.sig.result.clone());
    }
    let [p, q] = &b.sig.params[..] else { return builtin_call(cx, b, args, previous, Some(who)) };
    if !matches!((&p.ty, &q.ty), (Ty::Var(i), Ty::Var(j)) if i == j) {
        return builtin_call(cx, b, args, previous, Some(who));
    }
    let wanted = |cx: &Infer| format!("{} takes {p}", b.name).replace(&format!("{p}"), &cx.zonk(&p.ty).to_string());
    let g0 = value_step(cx, &args[0], previous, wanted)?;
    let g1 = value_step(cx, &args[1], previous, wanted)?;
    for (g, w) in [(&g0, &g1), (&g1, &g0)] {
        if cx.unfilled_name(g).is_some() {
            let needs = match cx.resolve(w) {
                Ty::Var(_) => format!("{name} needs a value"),
                _ => format!("{name} needs {}", what(cx, w)),
            };
            return Err(no_output(cx, g, &needs));
        }
    }
    // An operand whose type is not known yet takes the other's as an argument does, once the
    // check of the group tells it.
    let (g, w) = match cx.resolve(&g0) {
        Ty::Var(_) => (g0.clone(), g1.clone()),
        _ => (g1.clone(), g0.clone()),
    };
    let first = matches!(cx.resolve(&g0), Ty::Var(_));
    cx.site(Kind::Value, None, move || show_expr(written, 0));
    cx.junction(Rule::Arg, &g, &w, &w, At::Nowhere, Allow::AsIs, None, move |cx, _, g, w| Some(match first {
        true => operands(cx, name, &show_expr(written, 0), args, g, w),
        false => operands(cx, name, &show_expr(written, 0), args, w, g),
    }))?;
    if let Some(err) = element_has(cx, b, name, args, &g0) {
        return Err(err);
    }
    let inst = cx.instance(b.sig);
    cx.wants(&inst, args.cell.clone(), || who);
    let a = inst.ty(&p.ty).into_owned();
    cx.unify(&a, &g0);
    Ok(inst.result().into_owned())
}

/// The error where the sides `args` of the comparison `shown` give `x` and `y`, two types: where
/// one is the `X?` of the other, how to write them of one type.
fn compares(cx: &Infer, shown: &str, args: &[Pipe], x: &Ty, y: &Ty) -> String {
    let (x, y) = (cx.zonk(x), cx.zonk(y));
    for (i, (g, other)) in [(&x, &y), (&y, &x)].into_iter().enumerate() {
        if let Some((v, _)) = super::sums::defaulted(g)
            && unifiable(&v, other)
        {
            return format!("{shown} compares {x} and {y}: {}", write_default(cx, g, &show_expr(written(cx, &args[i]), 0)));
        }
    }
    format!("{shown} compares {x} and {y}")
}

/// The error where the operands `args` of the call `shown` of `b`, which takes two values of one
/// type, give `g0` and `g1`: an `X?` or a list where the other gives `X`, a function value where
/// there is no previous output to fill it, or two types.
fn operands(cx: &Infer, name: &str, shown: &str, args: &[Pipe], g0: &Ty, g1: &Ty) -> String {
    let needs = |t: &Ty| match cx.resolve(t) {
        Ty::Var(_) => format!("{name} needs a value"),
        _ => format!("{name} needs {}", what(cx, t)),
    };
    for (a, g, other) in [(written(cx, &args[0]), g0, g1), (written(cx, &args[1]), g1, g0)] {
        match cx.resolve(g) {
            t if super::sums::defaulted(&t).is_some_and(|(x, _)| unifiable(&cx.zonk(&x), &cx.zonk(other))) => return opt_needed(cx, &show_expr(a, 0), g),
            ref t if t.elem().is_some_and(|x| unifiable(&cx.zonk(x), &cx.zonk(other))) => return value_error(cx, Fault::NoRule, g, other, a, &needs(other)),
            _ if cx.unfilled_name(g).is_some() => return no_output(cx, g, &needs(other)),
            _ => {}
        }
    }
    // The types in the order the operands are written, which the body of an `@inline`
    // function named by an operator may swap.
    let at = |a: &Pipe| cx.infix_args.and_then(|ops| ops.iter().position(|o| std::ptr::eq(o, written(cx, a))));
    let (g0, g1) = match (at(&args[0]), at(&args[1])) {
        (Some(i), Some(j)) if i > j => (g1, g0),
        _ => (g0, g1),
    };
    format!("{shown} has operands of two types: {} and {}", cx.zonk(g0), cx.zonk(g1))
}

/// The operand `a` as written: in the body of an `@inline` function named by an operator, the
/// operand of its call its parameter is named after (`Infer::infix_args`).
fn written<'s>(cx: &'s Infer<'_>, a: &'s Pipe) -> &'s Pipe {
    match (a, cx.infix_args) {
        (Pipe::Var(Slot::Local(n, Holds::Value)), Some(ops)) => ops.iter().find(|o| show_expr(o, super::ast::ATOM) == n.to_string()).unwrap_or(a),
        _ => a,
    }
}

/// For the operands `args` of `b`, of type `t`: where `t` is an `X?` or a list `[X]` that has no
/// implementation of the trait of `b` and `X` has one, the error that says to write the `X`.
fn element_has(cx: &Infer, b: &Builtin, name: &str, args: &[Pipe], t: &Ty) -> Option<String> {
    let tr = b.sig.wheres.first().map(|(_, t)| t.clone())?;
    let t = cx.zonk(t);
    let x = match &t {
        t if let Some(x) = t.elem().filter(|x| !x.has_vars()) => x.clone(),
        t if let Some((x, _)) = super::sums::defaulted(t).filter(|(x, _)| !x.has_vars()) => x,
        _ => return None,
    };
    if super::traits::find(&tr, &t).is_some() || super::traits::find(&tr, &x).is_none() {
        return None;
    }
    let a = written(cx, &args[0]);
    Some(match &t {
        t if super::sums::defaulted(t).is_some() => opt_needed(cx, &show_expr(a, 0), t),
        _ => value_error(cx, Fault::NoRule, &t, &x, a, &format!("{name} needs a {x}")),
    })
}

/// The type of the parameter `n` where a name reads it as a value; an error where it holds a
/// function.
fn param_value(cx: &mut Infer, n: &Name) -> Result<Option<Ty>, String> {
    let Some(i) = cx.names[cx.base..cx.base + cx.span].iter().position(|m| *n == *m).map(|i| cx.base + i) else { return Ok(None) };
    match cx.resolve(&cx.params[i].clone()) {
        // An operand of a call written with an operator, which the body reads, is a value
        // whatever it gives; the body's check says where that does not fit.
        Ty::Fn(..) if cx.infix.is_some() => Ok(Some(cx.params[i].clone())),
        // A parameter of an `@inline` call holds what its argument gives, a function value too.
        Ty::Fn(..) if !cx.expanding.is_empty() => Ok(Some(cx.params[i].clone())),
        t @ (Ty::Fn(..) | Ty::Returned(_)) => Err(format!("parameter {n} is used as a function, {}, and as a value", cx.zonk(&t))),
        t => {
            if !cx.values.contains(&i) {
                cx.values.push(i);
            }
            Ok(Some(t))
        }
    }
}

/// The parameter `i` written as a step on `previous`: a function of that value, fed as the junction
/// feeds it (`cell`).
fn param_step(cx: &mut Infer, i: usize, previous: &Ty, cell: Cell, at: &Pipe) -> Result<Ty, String> {
    let i = cx.base + i;
    let n = cx.names[i];
    if cx.values.contains(&i) {
        return Err(format!("parameter {n} is used as a value and as a function, the step {}", super::ast::show_stage(at)));
    }
    let t = cx.params[i].clone();
    let (a, r) = match param_fn(cx, &t) {
        Ok(ar) => ar,
        Err(t) => return Err(format!("parameter {n} is used as {} and as a step", cx.zonk(&t))),
    };
    if matches!(cx.resolve(previous), Ty::Nothing) {
        return Ok(cx.unfilled(&n, &Ty::func(a, r)));
    }
    cx.site(Kind::Filled, None, move || n.to_string());
    cx.junction(Rule::Last, previous, &a, &r, At::Feed(cell), Allow::Any, None, move |cx, _, g, _| Some(format!("parameter {} is used as {} and as a step on {}", cx.names[i], cx.zonk(&cx.params[i]), what(cx, g))))
}

/// The parameter and result types of the function the parameter of type `t` holds, else the type
/// it has. A parameter without a written type gives variables, which take what they are given
/// as it is, though another use bound them already.
fn param_fn(cx: &mut Infer, t: &Ty) -> Result<(Ty, Ty), Ty> {
    let resolved = cx.resolve(t);
    match (t, &resolved) {
        (Ty::Var(_), Ty::Var(_) | Ty::Fn(..)) => {
            let (a, r) = (cx.fresh(), cx.fresh());
            cx.unify(t, &Ty::func(a.clone(), r.clone()));
            Ok((a, r))
        }
        (_, Ty::Fn(a, r)) => Ok(((**a).clone(), (**r).clone())),
        _ => Err(resolved),
    }
}

/// The position of the last parameter of the call of `b` written in its arguments: after the
/// other parameters, or the text of `parse`.
pub(crate) fn written_last_at(b: &Builtin, args: &[Pipe]) -> Option<usize> {
    b.last_at(args)
}

/// What a call of the built-in `b` with `args` gives on `previous`; `who` the operator
/// expression it is written as, which errors of its constraints name.
fn builtin_call<'a>(cx: &mut Infer<'a>, b: &'a BuiltinRef, args: &'a Args, previous: &Ty, who: Option<Who>) -> Result<Ty, String> {
    if let Some(c) = super::sums::cases(b) {
        return case_call(cx, b, c, args, previous);
    }
    let written = written_last_at(b, args);
    let given = match written {
        Some(k) => value_step(cx, &args[k], previous, |_| format!("{} takes {}", b.shown(), b.sig.last.as_ref().map_or_else(String::new, |i| i.to_string())))?,
        None => previous.clone(),
    };
    let own = &args[..written.unwrap_or(args.len())];
    let inst = cx.instance(b.sig);
    if b.constrained {
        cx.wants(&inst, args.cell.clone(), || who.unwrap_or_else(|| Who::Named(super::sym::Full::new(b.module, b.name))));
    }
    let result = inst.result().into_owned();
    let Some(want) = inst.last().map(|t| t.into_owned()) else {
        call_args(cx, &inst, Callee::Builtin(b), own, previous, &args.cell, b.sig.gives_nothing())?;
        if own.is_empty() && b.sig.each().is_some() {
            cx.wants_each(b.sig, previous, args.cell.clone(), || format!("{} writes the previous step's output", b.shown()));
        }
        if let Some(p) = b.sig.params.last().filter(|p| b.sig.gives_nothing() && p.rep == Rep::One && own.len() + 1 == b.sig.params.len()) {
            let want = inst.ty(&p.ty).into_owned();
            cx.site(Kind::NoResult, Some(&inst), || b.shown());
            return cx.junction(Rule::Last, previous, &want, &Ty::Nothing, At::Feed(args.cell.clone()), Allow::Any, None, move |cx, _, g, _| Some(format!("{} takes {p}; here it gets {}: {}", b.shown(), what(cx, g), b.sig)));
        }
        return Ok(if b.sig.gives_nothing() { previous.clone() } else { result });
    };
    if matches!(cx.resolve(&given), Ty::Nothing) {
        let left: Vec<Ty> = inst.sig.params.iter().skip(own.len()).map(|p| inst.ty(&p.ty).into_owned()).chain([want]).collect();
        call_args(cx, &inst, Callee::Builtin(b), own, &given, &args.cell, false)?;
        return Ok(cx.unfilled(&b.shown(), &Ty::function(&left, result)));
    }
    // Beside a written last parameter the arguments read the previous step's output; else what
    // the junction gives the last parameter (each element where it maps).
    let reads = (!own.is_empty() && written.is_none()).then(|| cx.fresh());
    let kind = if written.is_some() { Kind::Written } else { Kind::Filled };
    cx.site(kind, Some(&inst), || b.shown());
    let gives = cx.junction(Rule::Last, &given, &want, &result, At::Feed(args.cell.clone()), Allow::Any, reads.as_ref(), move |cx, f, g, _| {
        Some(match f {
            Fault::Feed => element(b, own),
            Fault::NoPrevious => no_output(cx, g, &format!("{} takes {}", b.shown(), b.sig.last.as_ref().unwrap())),
            Fault::Default if let Some(a) = written.map(|k| &args[k]) => opt_needed(cx, &super::ast::stage(a), g),
            _ if let Some(a) = written.map(|k| &args[k]).filter(|a| matches!(a, Pipe::Apply(_))) => mismatch(&super::elab::says_fn(a), &format!("{} takes {}", b.shown(), b.sig.last.as_ref().unwrap())),
            Fault::NoRule | Fault::Default => takes_error(cx, &b.shown(), b.sig, g),
        })
    })?;
    match &reads {
        Some(reads) => call_args(cx, &inst, Callee::Builtin(b), own, reads, &args.cell, false)?,
        None if written.is_some() => call_args(cx, &inst, Callee::Builtin(b), own, previous, &args.cell, false)?,
        None => {}
    }
    Ok(gives)
}

/// What the `case` `b` (branches `c`) with `args` gives on `previous`: the value it takes apart is
/// fed to it as to a last parameter of the alias's type; each branch is checked on the value
/// its tag carries, on no previous output for a tag that carries none, on the whole value for
/// `_`; the branches give one type, or all no value.
fn case_call<'a>(cx: &mut Infer<'a>, b: &'a BuiltinRef, c: &'a super::sums::Cases, args: &'a Args, previous: &Ty) -> Result<Ty, String> {
    let n = c.branches.len();
    let x = b.sig.last.as_ref().unwrap_or_else(|| &b.sig.params[n]);
    let inst = cx.instance(b.sig);
    let sum = inst.ty(&x.ty).into_owned();
    let written = if c.nothing { args.get(n) } else { written_last_at(b, args).map(|k| &args[k]) };
    let given = match written {
        Some(a) => value_step(cx, a, previous, |_| format!("case takes {x}"))?,
        None => previous.clone(),
    };
    let result = inst.result().into_owned();
    let why = move |cx: &Infer<'a>, f: Fault, g: &Ty, _: &Ty| {
        Some(match f {
            Fault::NoPrevious => no_output(cx, g, &format!("case takes {x}")),
            _ => takes_error(cx, "case", b.sig, g),
        })
    };
    let gives = match () {
        _ if matches!(cx.resolve(&given), Ty::Nothing) => cx.unfilled("case", &Ty::function(std::slice::from_ref(&sum), result.clone())),
        _ if c.nothing && written.is_some() => {
            cx.site(Kind::Written, Some(&inst), || "case".into());
            cx.junction(Rule::Last, &given, &sum, &Ty::Nothing, At::Wrap(args.cell.clone(), n), Allow::Any, None, why)?;
            previous.clone()
        }
        _ if c.nothing => {
            cx.site(Kind::NoResult, Some(&inst), || "case".into());
            cx.junction(Rule::Last, &given, &sum, &Ty::Nothing, At::Feed(args.cell.clone()), Allow::Any, None, why)?
        }
        _ => {
            let kind = if written.is_some() { Kind::Written } else { Kind::Filled };
            cx.site(kind, Some(&inst), || "case".into());
            let at = At::Feed(args.cell.clone());
            cx.junction(Rule::Last, &given, &sum, &result, at, Allow::Any, None, why)?
        }
    };
    for (i, br) in c.branches.iter().enumerate() {
        let t = inst.ty(&b.sig.params[i].ty).into_owned();
        let on = match (br.form, &t) {
            (super::sums::Form::Bare, _) => Ty::Nothing,
            (_, Ty::Fn(a, _)) => (**a).clone(),
            _ => t,
        };
        let g = step(cx, &args[i], &on)?;
        if !c.nothing && !cx.same_type(&g, &result) {
            return Err(format!("the branches of case give {} and {}", cx.zonk(&result), cx.zonk(&g)));
        }
    }
    Ok(gives)
}

/// The error where the function `n` (signature `s`) is given a value of type `given` it does
/// not take.
fn takes_error(cx: &Infer, n: &str, s: &Sig, given: &Ty) -> String {
    let i = s.last.as_ref().map_or_else(String::new, |i| i.to_string());
    format!("{n} takes {i}; here it gets {}: {s}", what(cx, given))
}

/// The error for `b` with `args` given a list where it takes one element.
fn element(b: &BuiltinRef, args: &[Pipe]) -> String {
    let call = show_expr(&Pipe::App(Fun::Builtin(b.clone()), args.into()), super::ast::ATOM);
    let with = |x: &str| match call.strip_suffix(')') {
        Some(c) => format!("{c} {x})"),
        None => format!("({call} {x})"),
    };
    let last = b.sig.last.as_ref().unwrap();
    format!("{} takes {last} and gives {}; here it gets a list: write {}, X one element of it", b.name, b.sig.result, with("X"))
}

/// Checks the arguments `args` of a call of `inst` (of `callee`) on the value `previous` the
/// function takes; `cell` records how each argument's result is made the value its parameter
/// takes, unless `effect`, where the arguments are read on the previous step's output.
fn call_args<'a>(cx: &mut Infer<'a>, inst: &Inst, callee: Callee<'a>, args: &'a [Pipe], previous: &Ty, cell: &Cell, effect: bool) -> Result<(), String> {
    let sig = inst.sig;
    let each = sig.each().map(|_| sig.params.len() - 1);
    for (i, a) in args.iter().enumerate() {
        let Some(p) = sig.params.get(i).or_else(|| sig.params.last().filter(|p| p.rep == Rep::Many)) else { continue };
        if each.is_some_and(|e| i >= e) {
            let a = match a {
                Pipe::Choice(c) => {
                    c.picked.set_pick(Choice::VALUE);
                    c.reading(Choice::VALUE)?
                }
                a => a,
            };
            each_arg(cx, a, previous, callee, i, cell.clone())?;
            continue;
        }
        let decl = inst.ty(&p.ty).into_owned();
        let at = if effect { At::Nowhere } else { At::Wrap(cell.clone(), i) };
        match a {
            Pipe::Choice(c) => {
                let previous = previous.clone();
                chosen(cx, c, decl, move |cx, k, t| {
                    one_arg(cx, &t, c.reading(k)?, &previous, callee, i, at)
                })?;
            }
            a => {
                let t = arg_ty(cx, &decl);
                one_arg(cx, &t, a, previous, callee, i, at)?;
            }
        }
    }
    Ok(())
}

/// The type an argument for a parameter declared `decl` is read by: a variable of it, though
/// bound, takes the value as it is.
fn arg_ty(cx: &mut Infer, decl: &Ty) -> Ty {
    match (decl, cx.resolve(decl)) {
        (Ty::Var(_), Ty::Fn(..)) => {
            let (a, r) = param_fn(cx, decl).expect("a function type");
            Ty::func(a, r)
        }
        (Ty::Var(_), _) | (Ty::Fn(..), _) => decl.clone(),
        _ => cx.zonk(decl),
    }
}

/// The reading of an argument (`ast::Choice`) the type `t` of its parameter picks: a value,
/// unless `t` is a function type: a step on the value it is given where it takes one value
/// and gives no function, else a function value; `None` while what decides it is not known.
fn arg_reading(cx: &Infer, t: &Ty) -> Option<usize> {
    match &cx.zonk(t) {
        Ty::Var(_) => None,
        Ty::Fn(a, r) if matches!(**a, Ty::Var(_)) || matches!(**r, Ty::Var(_)) => None,
        t => Some(super::elab::reading_of(t)),
    }
}

/// `arg_reading` where nothing tells it: a type left a variable is no function.
fn arg_reading_left(cx: &Infer, t: &Ty) -> usize {
    super::elab::reading_of(&cx.zonk(t))
}

/// Checks the reading of the argument `c` for a parameter declared `decl` that its type picks
/// (`arg_reading`), by `run` with the type the argument is read by; once that is known, as the
/// group's bodies are checked (`Infer::choose`).
fn chosen<'a>(cx: &mut Infer<'a>, c: &'a Choice, decl: Ty, run: impl FnOnce(&mut Infer<'a>, usize, Ty) -> Result<(), String> + 'a) -> Result<(), String> {
    let pick = move |cx: &mut Infer<'a>, k: usize, decl: &Ty| {
        c.picked.set_pick(k);
        let t = arg_ty(cx, decl);
        run(cx, k, t)
    };
    if let Some(k) = arg_reading(cx, &decl) {
        return pick(cx, k, &decl);
    }
    let (d1, d2) = (decl.clone(), decl.clone());
    cx.wait(Box::new(move |cx| arg_reading(cx, &d1)), Box::new(move |cx| arg_reading_left(cx, &d2)), Box::new(move |cx, k| pick(cx, k, &decl)));
    Ok(())
}

/// Checks the argument `a` of a call of `callee` for its parameter `i` whose arguments each
/// have a type of their own (`Sig::each`), on the value `previous` the function takes; the call
/// `cell` passes a dictionary for its constraints for each.
fn each_arg<'a>(cx: &mut Infer<'a>, a: &'a Pipe, previous: &Ty, callee: Callee<'a>, i: usize, cell: Cell) -> Result<(), String> {
    let g = match a {
        Pipe::Lit(l) => l.ty().clone(),
        Pipe::Name(_) => previous.clone(),
        a if a.is_function_value() => step(cx, a, &Ty::Nothing)?,
        a => value_step(cx, a, previous, |cx| format!("{} takes {}", callee.name(), callee.param(cx, i)))?,
    };
    if let Callee::Builtin(b) = callee {
        cx.wants_each(b.sig, &g, cell, || format!("{} writes {}", b.shown(), super::ast::stage(a)));
    }
    Ok(())
}

/// Checks the argument `a` of a call of `callee` for its parameter `i` of type `t`, on the
/// value `previous` the function takes; how its result is made the value its parameter takes is
/// written at `at`.
fn one_arg<'a>(cx: &mut Infer<'a>, t: &Ty, a: &'a Pipe, previous: &Ty, callee: Callee<'a>, i: usize, at: At) -> Result<(), String> {
    match t {
        Ty::Fn(..) if !t.reads_given() && !matches!(a, Pipe::Var(Slot::Param(..))) => {
            let g = step(cx, a, &Ty::Nothing)?;
            if !cx.fn_runs_as(&g, t) {
                return Err(format!("{} takes {}: {}; {} is {}", callee.name(), callee.param(cx, i), callee.sig(cx), super::ast::stage(a), cx.zonk(&g)));
            }
        }
        Ty::Fn(w, v) if t.reads_given() => {
            let whose = move |cx: &Infer| format!("{} takes {}", callee.name(), callee.param(cx, i));
            if !matches!(**v, Ty::Fn(..)) && super::elab::gives_fn(a).is_some() {
                return Err(mismatch(&super::elab::says_fn(a), &whose(cx)));
            }
            let as_is = bare(a);
            if as_is {
                cx.bare_next();
            }
            let gives = step(cx, a, w);
            let as_is = as_is && cx.bare_done();
            let gives = gives?;
            if matches!(cx.resolve(&gives), Ty::Fn(..)) && super::elab::gives_fn(a).is_some() {
                return Err(mismatch(&super::elab::says_fn(a), &whose(cx)));
            }
            if matches!(cx.resolve(&gives), Ty::Nothing) {
                return Err(format!("{} has no result, and a function without a result is no value, where {}", super::ast::stage(a), whose(cx)));
            }
            cx.site(if as_is { Kind::FnValue } else { Kind::Result }, None, || super::ast::stage(a));
            cx.junction(Rule::Arg, &gives, v, v, at, Allow::Any, None, move |cx, f, g, w| Some(match f {
                Fault::Default => opt_needed(cx, &super::ast::stage(a), g),
                _ if let Some(m) = mapped(cx, a, g, w) => m,
                _ => format!("{}; {}", whose(cx), step_gives(cx, a, g, w)),
            }))?;
        }
        t => arg(cx, t, a, previous, Owner::Param(callee, i), at)?,
    }
    Ok(())
}

/// What a call of the `def` `c` with `args`, `at` as written, gives on `previous`; `value` where
/// it is an expression.
fn def_call<'a>(cx: &mut Infer<'a>, c: &'a Call, args: &'a Args, previous: &Ty, at: &'a Pipe) -> Result<Ty, String> {
    if c.def.inline && super::lexer::is_operator_name(&c.def.name) {
        let f = |cx: &mut Infer<'a>, on: &Ty| infix_def_call(cx, c, args, on, at);
        return expression(cx, previous, at, &args.cell, f);
    }
    if c.def.inline {
        let sig = expanded_sig(&c.def);
        let inst = cx.instance(&sig);
        let result = if c.def.sig.gives_nothing() { Ty::Nothing } else { cx.fresh() };
        let (gives, on) = def_call_on(cx, c, &inst, &result, args, previous, None)?;
        let unfilled = cx.unfilled_name(&gives).is_some();
        expansion(cx, c, at, param_types(c, &inst, &on), &on, &result, unfilled)?;
        return Ok(gives);
    }
    if c.def.open {
        return open_call(cx, c, args, previous);
    }
    let (sig, own) = def_sig(cx, c);
    let inst = if own { Inst::plain(&sig) } else { cx.instance(&sig) };
    wants_call(cx, c, &inst, own, args.cell.clone());
    let result = inst.result().into_owned();
    def_call_on(cx, c, &inst, &result, args, previous, None).map(|(t, _)| t)
}

/// The types of the parameters of the `@inline` call `c` of the signature `inst`, its last
/// parameter taking `on`.
fn param_types(c: &Call, inst: &Inst, on: &Ty) -> Vec<Ty> {
    let k = inst.sig.params.len();
    let last = inst.last().map_or_else(|| on.clone(), |t| t.into_owned());
    (0..c.def.params.len()).map(|i| if i < k { inst.ty(&inst.sig.params[i].ty).into_owned() } else { last.clone() }).collect()
}

/// What the call `at` of the `@inline` function `c` named by an operator gives on `previous`: each
/// operand a value on `previous`, as those of a built-in written with an operator, or for a
/// function parameter a step on `previous` whatever the body gives it; then its body put in place
/// with the operands' types.
fn infix_def_call<'a>(cx: &mut Infer<'a>, c: &'a Call, args: &'a Args, previous: &Ty, at: &'a Pipe) -> Result<Ty, String> {
    let mut types = Vec::with_capacity(args.len());
    for (a, p) in args.iter().zip(&c.def.params) {
        types.push(match &p.ty {
            Ty::Fn(..) => Ty::func(cx.fresh(), step(cx, a, previous)?),
            _ => value_step(cx, a, previous, |_| format!("{} takes a value", c.def.name))?,
        });
    }
    if let Some(g) = types.iter().find(|g| cx.unfilled_name(g).is_some()) {
        return Err(no_output(cx, g, &format!("{} needs a value", c.def.name)));
    }
    let result = cx.fresh();
    expansion(cx, c, at, types, previous, &result, false)?;
    Ok(result)
}

/// Records what the call `cell` of `c`, of the signature `inst`, needs of the implementations.
fn wants_call(cx: &mut Infer, c: &Call, inst: &Inst, own: bool, cell: super::ast::Cell) {
    match own {
        true => {
            if let Some(j) = cx.own.iter().position(|o| c.def.is_full(o.full)) {
                cx.wants_own(j, cell, c.def.full());
            }
        }
        false => cx.wants_def(inst, &c.def, cell),
    }
}

/// What a call of `c`, a function of the group read together whose head leaves types open
/// (`Def::open`), gives on `previous`: its last argument written read as its parameter's type
/// picks (`chosen`); `previous` where the function turns out to give no value.
fn open_call<'a>(cx: &mut Infer<'a>, c: &'a Call, args: &'a Args, previous: &Ty) -> Result<Ty, String> {
    if let Some(j) = cx.own.iter().position(|o| c.def.is_full(o.full)) {
        cx.wants_own(j, args.cell.clone(), c.def.full());
    }
    let on = move |cx: &mut Infer<'a>, previous: &Ty, last: Option<&'a Pipe>| {
        let (sig, _) = def_sig(cx, c);
        let inst = Inst::plain(&sig);
        let result = inst.result().into_owned();
        def_call_on(cx, c, &inst, &result, args, previous, last).map(|(t, _)| t)
    };
    let (sig, _) = def_sig(cx, c);
    let gives = match (args.get(sig.params.len()), &sig.last) {
        (Some(Pipe::Choice(k)), Some(l)) => {
            let out = cx.fresh();
            let (gives, previous) = (out.clone(), previous.clone());
            chosen(cx, k, l.ty.clone(), move |cx, j, _| {
                let t = on(cx, &previous, Some(k.reading(j)?))?;
                match cx.unify(&gives, &t) {
                    true => Ok(()),
                    false => Err(format!("{} gives {}, where {} is taken", c.def.shown(), cx.zonk(&t), cx.zonk(&gives))),
                }
            })?;
            out
        }
        _ => on(cx, previous, None)?,
    };
    Ok(gives_or_previous(cx, sig.result.clone(), gives, previous))
}

/// What a step that calls a function giving `r` gives: `gives`, or `previous` where `r`
/// is no value; once `r` is known, as the group's bodies are checked, else `gives`.
fn gives_or_previous<'a>(cx: &mut Infer<'a>, r: Ty, gives: Ty, previous: &Ty) -> Ty {
    let decide = |cx: &Infer, r: &Ty| match cx.resolve(r) {
        Ty::Var(_) => None,
        Ty::Nothing => Some(0),
        _ => Some(1),
    };
    match decide(cx, &r) {
        Some(0) => previous.clone(),
        Some(_) => gives,
        None => {
            let out = cx.fresh();
            let (r1, o, previous) = (r.clone(), out.clone(), previous.clone());
            cx.wait(Box::new(move |cx| decide(cx, &r1)), Box::new(|_| 1), Box::new(move |cx, k| {
                let t = if k == 0 { previous } else { gives };
                match cx.unify(&o, &t) {
                    true => Ok(()),
                    false => Err(format!("a step gives {}, where {} is taken", cx.zonk(&t), cx.zonk(&o))),
                }
            }));
            out
        }
    }
}

/// The signature the check of a call of the `@inline` function `d` starts from: the types its
/// head writes, the function types its body's uses give its parameters and the value a body
/// that gives a number or a text reads (`size <= k`), a fresh variable for each other type.
fn expanded_sig(d: &super::defs::Def) -> Sig {
    let mut sig = d.sig.clone();
    let mut next = sig.vars();
    let mut fresh = || {
        next += 1;
        Ty::Var(next - 1)
    };
    let kept = |i: usize, t: &Ty| d.written.get(i).is_some_and(Option::is_some) || matches!(t, Ty::Fn(..));
    for (i, p) in sig.params.iter_mut().enumerate() {
        if !kept(i, &p.ty) {
            p.ty = fresh();
        }
    }
    let k = sig.params.len();
    let own = d.params.len() + usize::from(d.last.is_some()) > k;
    if let Some(l) = sig.last.as_mut()
        && !(own && kept(k, &l.ty) || !own && d.implicit().is_some())
    {
        l.ty = fresh();
    }
    if !sig.gives_nothing() {
        sig.result = fresh();
    }
    sig
}

/// Checks the body of the `@inline` call `c`, written `at`, where it is put in place: its
/// parameters of the types `inst` gives them at the call, on a value of type `on`, giving
/// `result`; `unfilled` where it is a function value at the start of a program. An error in
/// it names the call.
fn expansion<'a>(cx: &mut Infer<'a>, c: &'a Call, at: &'a Pipe, mut types: Vec<Ty>, on: &Ty, result: &Ty, unfilled: bool) -> Result<(), String> {
    let d = &c.def;
    let mut names: Vec<Sym> = d.params.iter().map(|p| p.name).collect();
    if let Some(g) = d.last {
        types.push(on.clone());
        names.push(g);
    }
    // A call written with an operator names its operands, not the parameters they are given to.
    let infix = super::lexer::is_operator_name(&d.name);
    let mut own: &'a Pipe = &c.own;
    if let (true, Pipe::App(_, args)) = (infix, at) {
        let renamed = match c.operands.get() {
            Some(r) => r,
            None => {
                let texts: Vec<(Sym, Sym)> = d.params.iter().zip(args.iter()).map(|(p, a)| (p.name, Sym::of(&show_expr(a, super::ast::ATOM)))).collect();
                let body = super::defs::renamed(&c.own, texts.iter().map(|(p, t)| ((*p).into(), (*t).into())).collect())?;
                let r = std::sync::Arc::new((body, texts.into_iter().map(|(_, t)| t).collect()));
                c.operands.get_or_init(|| r)
            }
        };
        own = &renamed.0;
        for (n, t) in names.iter_mut().zip(&renamed.1) {
            *n = *t;
        }
    }
    let base = cx.params.len();
    let value = |t: &Ty| matches!(t, Ty::Foreign(..) | Ty::Sum(_) | Ty::Rec(_));
    cx.values.extend(d.params.iter().enumerate().filter(|(_, p)| value(&p.ty)).map(|(i, _)| base + i));
    if d.last.is_some() {
        cx.values.push(base + d.params.len());
    }
    let span = names.len();
    cx.params.extend(types.iter().cloned());
    cx.names.extend(names);
    let outer = (cx.base, cx.span);
    (cx.base, cx.span) = (base, span);
    let k = cx.expand((!infix).then_some(at));
    let outer_infix = std::mem::replace(&mut cx.infix, infix.then(|| (at, super::lexer::written_name(&d.name))));
    let outer_args = std::mem::replace(&mut cx.infix_args, match (infix, at) {
        (true, Pipe::App(_, args)) => Some(&args[..]),
        _ => None,
    });
    let gives = step(cx, own, on);
    cx.infix = outer_infix;
    cx.infix_args = outer_args;
    cx.expanded();
    (cx.base, cx.span) = outer;
    let inside = |e: String| if infix { e } else { super::infer::within(&[Some(at)], &[], e) };
    let gives = gives.map_err(inside)?;
    if *result != Ty::Nothing && !cx.unify(result, &gives) {
        return Err(inside(format!("the body gives {}, where {} is taken", cx.zonk(&gives), cx.zonk(result))));
    }
    if unfilled {
        cx.decide_expansion(k)?;
    }
    cx.checked.push((c.types.clone(), Ty::Tuple(types.into_iter().chain([on.clone(), result.clone()]).collect())));
    Ok(())
}

/// What a call of the `def` `c` with `args` gives on `previous`, `inst` the instance of its
/// signature there and `result` what the function gives; and the value its body starts on.
#[allow(clippy::too_many_arguments)]
fn def_call_on<'a>(cx: &mut Infer<'a>, c: &'a Call, inst: &Inst, result: &Ty, args: &'a Args, previous: &Ty, last: Option<&'a Pipe>) -> Result<(Ty, Ty), String> {
    let d = &c.def;
    let sig = inst.sig;
    let n = sig.params.len();
    let at_n = last.or(args.get(n));
    let lacks_last = !d.step() && args.len() == n && d.params.len() == n + 1;
    let result = result.clone();
    let written = &args[..n.min(args.len())];
    // A function written as the last argument is an argument, not a step.
    if let (Some(q), Some(i)) = (at_n.filter(|_| !d.step()), inst.last().filter(|i| matches!(**i, Ty::Fn(..))))
        && args.len() == n + 1
    {
        let i = i.into_owned();
        call_args(cx, inst, Callee::Def(c), written, previous, &args.cell, false)?;
        arg(cx, &i, q, previous, Owner::Last(c), At::Wrap(args.cell.clone(), n))?;
        return Ok((result, previous.clone()));
    }
    if !(d.step() || lacks_last || args.len() > n) || inst.last().is_none() {
        call_args(cx, inst, Callee::Def(c), written, previous, &args.cell, false)?;
        return Ok((if d.sig.gives_nothing() { previous.clone() } else { result }, previous.clone()));
    }
    let want = inst.last().unwrap().into_owned();
    let given = match at_n {
        Some(Pipe::Var(Slot::Param(i, ..))) if matches!(want, Ty::Var(_)) => cx.params[cx.base + *i].clone(),
        Some(q) => value_step(cx, q, previous, |cx| format!("{} takes {}", d.shown(), def_sig(cx, c).0.last.as_ref().unwrap()))?,
        None => previous.clone(),
    };
    if matches!(cx.resolve(&given), Ty::Nothing) {
        call_args(cx, inst, Callee::Def(c), written, &given, &args.cell, false)?;
        let left: Vec<Ty> = inst.sig.params.iter().skip(written.len()).map(|p| inst.ty(&p.ty).into_owned()).chain([want.clone()]).collect();
        return Ok((cx.unfilled(&d.shown(), &Ty::function(&left, result)), want));
    }
    let reads = (!written.is_empty() && args.len() <= n).then(|| cx.fresh());
    let kind = match () {
        _ if d.inline => Kind::Inline,
        _ if at_n.is_some() => Kind::Written,
        _ if d.sig.gives_nothing() => Kind::NoResult,
        _ => Kind::Filled,
    };
    cx.site(kind, Some(inst), || d.shown());
    let gives = cx.junction(Rule::Last, &given, &want, &result, At::Feed(args.cell.clone()), Allow::Any, reads.as_ref(), move |cx, f, g, _| {
        let d = &c.def;
        let sig = def_sig(cx, c).0;
        Some(match (f, d.implicit().is_some()) {
            (Fault::Feed, true) => format!("{} takes one element and here it gets a list: write ({} ... X), X one element of it", d.name, d.name),
            (Fault::Feed, false) => format!("{} takes {} and gives {}; here it gets a list: write ({} X), X one element of it", d.name, sig.last.as_ref().unwrap(), sig.result, d.name),
            (Fault::NoPrevious, _) => no_output(cx, g, &format!("{} takes {}", d.shown(), sig.last.as_ref().unwrap())),
            (Fault::Default, _) if let Some(a) = at_n => opt_needed(cx, &super::ast::stage(a), g),
            _ if let Some(a) = at_n.filter(|a| matches!(a, Pipe::Apply(_))) => mismatch(&super::elab::says_fn(a), &format!("{} takes {}", d.shown(), sig.last.as_ref().unwrap())),
            (Fault::NoRule | Fault::Default, _) => takes_error(cx, &d.shown(), &sig, g),
        })
    })?;
    match &reads {
        Some(reads) => call_args(cx, inst, Callee::Def(c), written, reads, &args.cell, false)?,
        None if args.len() > n => call_args(cx, inst, Callee::Def(c), written, previous, &args.cell, false)?,
        None => {}
    }
    Ok((if d.sig.gives_nothing() && kind != Kind::NoResult { previous.clone() } else { gives }, want))
}

/// Checks the application `a` on `previous`: its arguments, and `previous` where it fills the
/// last parameter left; what it gives, which is written into `a` for the run.
fn apply<'a>(cx: &mut Infer<'a>, a: &'a Apply, previous: &Ty) -> Result<Ty, String> {
    let sig = match &a.head {
        Head::Call { call: Pipe::App(Fun::Builtin(b), _), .. } => Some((std::borrow::Cow::Borrowed(b.sig), false)),
        Head::Call { call: Pipe::App(Fun::Def(c), _), .. } if c.def.inline => Some((std::borrow::Cow::Owned(expanded_sig(&c.def)), false)),
        Head::Call { call: Pipe::App(Fun::Def(c), _), .. } => Some(def_sig(cx, c)),
        _ => None,
    };
    let inst = match &sig {
        Some((s, false)) => Some(cx.instance(s)),
        Some((s, true)) => Some(Inst::plain(s)),
        None => None,
    };
    match (&inst, &a.head) {
        (Some(i), Head::Call { call: Pipe::App(Fun::Builtin(b), args), .. }) if b.constrained => cx.wants(i, args.cell.clone(), || Who::Named(super::sym::Full::new(b.module, b.name))),
        (Some(i), Head::Call { call: Pipe::App(Fun::Def(c), args), .. }) if !c.def.inline => wants_call(cx, c, i, matches!(sig, Some((_, true))), args.cell.clone()),
        _ => {}
    }
    // The holes and the result in the variables of the call's instance, or fresh ones alike.
    let all = Ty::Tuple(a.holes.iter().map(|p| p.ty.clone()).chain([a.result.clone()]).collect());
    let all = match (&inst, &a.head) {
        (Some(i), Head::Call { call: Pipe::App(Fun::Def(c), args), .. }) if c.def.inline => inline_holes(cx, a, c, args, i),
        (Some(i), _) => i.ty(&all).into_owned(),
        (None, _) => fresh_vars(cx, &all),
    };
    let (result, holes) = all.positions().expect("a tuple of the types").split_last().expect("a result");
    let (holes, result) = (holes.to_vec(), result.clone());
    let gives = Ty::function(&holes, result.clone());
    if a.takes_previous
        && let Some(last) = a.holes.last()
    {
        let at_last = holes.last().cloned().expect("a hole");
        if matches!(cx.resolve(previous), Ty::Nothing) {
            head(cx, a, &at_last, None, inst.as_ref(), &result)?;
            return Ok(cx.unfilled(&a.name(), &gives));
        }
        // The parameters left take one value, a tuple of them where there are several.
        let want = match &holes[..] {
            [h] => h.clone(),
            hs => Ty::Tuple(hs.iter().cloned().collect()),
        };
        let whole = matches!(a.head, Head::Value(..)) && !gives_whole_fn(a);
        match &a.head {
            Head::Call { call: Pipe::App(Fun::Def(c), _), .. } if c.def.inline => {
                cx.site(Kind::Inline, None, || a.name())
            }
            _ => cx.site(Kind::Filled, inst.as_ref(), || a.name()),
        }
        cx.lacking(gives.clone());
        // Its arguments read the value the junction hands it, before a `@convert` (16-X).
        let reads = cx.fresh();
        if let Head::Call { call: Pipe::App(_, args), .. } = &a.head {
            args.cell.set_reads_handed();
        }
        let allow = if whole { Allow::AsIs } else { Allow::Any };
        let (at, r) = (At::Feed(a.feed.clone()), &result);
        let t = cx.junction(Rule::Last, previous, &want, r, at, allow, Some(&reads), move |cx, _, g, _| {
            let named = |h: &super::types::Param| match h.name.is_empty() {
                true => h.ty.to_string(),
                false => h.to_string(),
            };
            let shown = match &a.holes[..] {
                [_] => named(last),
                hs => format!("({})", hs.iter().map(named).collect::<Vec<_>>().join(", ")),
            };
            let sig = match &a.head {
                Head::Call { call: Pipe::App(Fun::Builtin(b), _), .. } => format!(": {}", b.sig),
                Head::Call { call: Pipe::App(Fun::Def(c), _), .. } => format!(": {}", def_sig(cx, c).0),
                _ => String::new(),
            };
            Some(format!("{} takes {shown}; here it gets {}{sig}", a.name(), what(cx, g)))
        })?;
        head(cx, a, &at_last, Some(&reads), inst.as_ref(), &result)?;
        return Ok(t);
    }
    let want = holes.last().cloned().unwrap_or_else(|| cx.fresh());
    head(cx, a, &want, None, inst.as_ref(), &result)?;
    Ok(match matches!(cx.resolve(previous), Ty::Nothing) && !holes.is_empty() {
        true => cx.unfilled(&a.name(), &gives),
        false => gives,
    })
}

/// The types of the parameters left of the call `a` of the `@inline` function `c` with `args`
/// (some of them `Slot::Given`), the last parameter last, and its result, as a tuple: those of
/// `inst`, the instance of the signature its expansion is checked by.
fn inline_holes(cx: &mut Infer, a: &Apply, c: &Call, args: &[Pipe], inst: &Inst) -> Ty {
    let k = inst.sig.params.len();
    let last = inst.last().map_or_else(|| cx.fresh(), |t| t.into_owned());
    let mut holes: Vec<Option<Ty>> = vec![None; a.holes.len()];
    for (j, q) in args.iter().enumerate() {
        if let Pipe::Var(Slot::Given(h)) = q
            && let Some(slot) = holes.get_mut(*h)
        {
            *slot = Some(if j < k { inst.ty(&inst.sig.params[j].ty).into_owned() } else { last.clone() });
        }
    }
    let result = if c.def.sig.gives_nothing() { Ty::Nothing } else { cx.fresh() };
    Ty::Tuple(holes.into_iter().map(|t| t.unwrap_or_else(|| last.clone())).chain([result]).collect())
}

/// Whether the function value `a` applies takes the previous step's output as a step does: its type
/// reads the value it is given (`Ty::reads_given`).
fn gives_whole_fn(a: &Apply) -> bool {
    a.holes.last().is_some_and(|p| matches!(p.ty, Ty::Foreign(..) | Ty::Sum(_) | Ty::Rec(_) | Ty::Var(_)))
}

/// Checks the head of the application `a`, whose call takes `previous`, by the instance `inst`
/// of the function it calls; its arguments read `reads` where given, else what its last
/// parameter takes.
fn head<'a>(cx: &mut Infer<'a>, a: &'a Apply, previous: &Ty, reads: Option<&Ty>, inst: Option<&Inst>, result: &Ty) -> Result<(), String> {
    match (&a.head, inst) {
        (Head::Call { call: Pipe::App(Fun::Builtin(b), args), .. }, Some(inst)) => {
            let want = inst.last().map_or_else(|| previous.clone(), |t| t.into_owned());
            cx.fits(previous, &want);
            let n = b.sig.params.len().min(args.len());
            call_args(cx, inst, Callee::Builtin(b), &args[..n], reads.unwrap_or(&want), &args.cell, false)
        }
        (Head::Call { call: Pipe::App(Fun::Def(c), args), written, .. }, Some(inst)) => {
            let want = inst.last().map_or_else(|| previous.clone(), |t| t.into_owned());
            let n = inst.sig.params.len().min(args.len());
            call_args(cx, inst, Callee::Def(c), &args[..n], reads.unwrap_or(&want), &args.cell, false)?;
            match c.def.inline {
                true => expansion(cx, c, written, param_types(c, inst, &want), &want, result, a.unfilled()),
                false => Ok(()),
            }
        }
        (Head::Call { .. }, _) => Ok(()),
        (Head::Value(f, args), _) => {
            let ts: Vec<Ty> = args.iter().map(|(_, t)| fresh_vars(cx, t)).collect();
            if let Pipe::Var(Slot::Local(n, Holds::Fn(t, _))) = f {
                let r = cx.fresh();
                let f = ts.iter().rev().fold(r.clone(), |r, t| Ty::func(t.clone(), r));
                if !cx.unify(t, &f) {
                    return Err(format!("{n} holds {t}; here it is used as {}", cx.zonk(&f)));
                }
                if a.holes.is_empty() {
                    cx.unify(&r, result);
                }
            }
            if let Pipe::Var(Slot::Param(i, ..)) = f {
                let i = cx.base + *i;
                let r = cx.fresh();
                let f = ts.iter().rev().fold(r.clone(), |r, t| Ty::func(t.clone(), r));
                let t = cx.params[i].clone();
                if !cx.unify(&t, &f) {
                    return Err(format!("parameter {} is used as {} and as {}", cx.names[i], cx.zonk(&t), cx.zonk(&f)));
                }
                if a.holes.is_empty() {
                    cx.unify(&r, result);
                }
            }
            for (k, ((q, _), t)) in args.iter().zip(ts).enumerate() {
                arg(cx, &t, q, reads.unwrap_or(previous), Owner::Apply(a, t.clone()), At::Wrap(a.feed.clone(), k))?;
            }
            Ok(())
        }
    }
}

/// The type of the global variable at `i`, which its definition gives; one to be found while
/// that definition is checked.
fn global_type(cx: &mut Infer, i: usize) -> Ty {
    super::vars::type_of(i).unwrap_or_else(|| cx.fresh())
}

/// Checks the positions of a tuple evaluated on `previous`: expressions, function values, and
/// steps whose values the positions hold; the tuple's type. A position read in each way its
/// type may pick (`ast::Choice`) is checked in the reading the type the check gives it picks.
fn positions<'a>(cx: &mut Infer<'a>, ps: &'a [(Pipe, Ty)], cell: Cell, previous: &Ty) -> Result<Ty, String> {
    let mut ts = Vec::with_capacity(ps.len());
    for (i, (q, t)) in ps.iter().enumerate() {
        let at = At::Wrap(cell.clone(), i);
        ts.push(match q {
            Pipe::Choice(c) => {
                let v = cx.fresh();
                let (previous, out) = (previous.clone(), v.clone());
                chosen(cx, c, v.clone(), move |cx, k, w| {
                    let q = c.reading(k)?;
                    if k != Choice::VALUE {
                        return fn_position(cx, q, &w, at);
                    }
                    let g = position(cx, q, t, &previous, at)?;
                    match cx.unify(&out, &g) {
                        true => Ok(()),
                        false => Err(format!("{} gives {}, where {} is taken", super::ast::stage(q), cx.zonk(&g), cx.zonk(&out))),
                    }
                })?;
                v
            }
            q => position(cx, q, t, previous, at)?,
        });
    }
    Ok(Ty::Tuple(ts.into()))
}

/// Checks the position `q` of a tuple read as `t` says, evaluated on `previous`; its type.
fn position<'a>(cx: &mut Infer<'a>, q: &'a Pipe, t: &Ty, previous: &Ty, at: At) -> Result<Ty, String> {
    Ok(match (t, q) {
        (Ty::Var(super::elab::ELEM), Pipe::Var(Slot::Param(i, ..))) => cx.params[cx.base + *i].clone(),
        (t, Pipe::Var(Slot::Param(..) | Slot::Local(_, Holds::Fn(..)))) if t.is_function() => t.clone(),
        (t, q) if t.is_function() => {
            fn_position(cx, q, t, at)?;
            t.clone()
        }
        _ => step(cx, q, previous)?,
    })
}

/// Checks the position `q` of a tuple that holds a function of type `t`: a step on the value
/// it is given where `t` takes one value and gives no function, its result made the type `t`
/// gives by a `@convert` written at `at` where it is another, a function written alone given as
/// it is; else a function value.
fn fn_position<'a>(cx: &mut Infer<'a>, q: &'a Pipe, t: &Ty, at: At) -> Result<(), String> {
    let t = &cx.zonk(t);
    let takes = format!("a position of the tuple takes {t}");
    match t {
        Ty::Fn(a, r) if t.reads_given() => {
            let as_is = bare(q);
            if as_is {
                cx.bare_next();
            }
            let gives = step(cx, q, a);
            let as_is = as_is && cx.bare_done();
            let gives = gives?;
            if matches!(cx.resolve(&gives), Ty::Nothing) {
                return Err(format!("{} has no result, and a function without a result is no value, where {takes}", super::ast::stage(q)));
            }
            cx.site(if as_is { Kind::FnValue } else { Kind::Result }, None, || super::ast::stage(q));
            cx.junction(Rule::Arg, &gives, r, r, at, Allow::Any, None, move |cx, f, g, w| Some(match f {
                Fault::Default => opt_needed(cx, &super::ast::stage(q), g),
                _ => format!("{takes}; {}", step_gives(cx, q, g, w)),
            }))?;
            Ok(())
        }
        _ => {
            let g = step(cx, q, &Ty::Nothing)?;
            match cx.fn_runs_as(&g, t) {
                true => Ok(()),
                false => Err(format!("{takes}; {} is {}", super::ast::stage(q), cx.zonk(&g))),
            }
        }
    }
}

/// Checks an argument for a parameter of type `t` (a function, a list, an element or a
/// tuple) of a call whose function takes `previous`: a function of that value is given
/// it, and what it gives goes where its result is. How its result is made the value its
/// parameter takes is written at `at`.
fn arg<'a>(cx: &mut Infer<'a>, t: &Ty, a: &'a Pipe, previous: &Ty, owner: Owner<'a>, at: At) -> Result<(), String> {
    let gives = match t {
        Ty::Fn(w, v) if t.reads_given() => {
            let as_is = bare(a);
            if as_is {
                cx.bare_next();
            }
            let gives = step(cx, a, w);
            let as_is = as_is && cx.bare_done();
            let gives = gives?;
            if matches!(cx.resolve(&gives), Ty::Fn(..)) && super::elab::gives_fn(a).is_some() {
                return Err(mismatch(&super::elab::says_fn(a), &owner.show(cx)));
            }
            cx.site(if as_is { Kind::FnValue } else { Kind::Result }, None, || super::ast::stage(a));
            cx.junction(Rule::Arg, &gives, v, v, at, Allow::Any, None, move |cx, f, g, w| Some(match f {
                Fault::Default => opt_needed(cx, &super::ast::stage(a), g),
                _ if let Some(m) = mapped(cx, a, g, w) => m,
                _ => format!("{}; {}", owner.show(cx), step_gives(cx, a, g, w)),
            }))?;
            return Ok(());
        }
        Ty::Fn(..) => {
            if let Pipe::Var(Slot::Param(i, ..)) = a {
                let i = cx.base + *i;
                let have = cx.params[i].clone();
                let fits = match have {
                    Ty::Var(_) => cx.unify(&have, t),
                    _ => cx.fn_runs_as(&have, t),
                };
                if !fits {
                    return Err(format!("parameter {} is used as {} and as {t}", cx.names[i], cx.zonk(&have)));
                }
                return Ok(());
            }
            let g = step(cx, a, &Ty::Nothing)?;
            if !cx.fn_runs_as(&g, t) {
                return Err(format!("{}; {} is {}", owner.show(cx), super::ast::stage(a), cx.zonk(&g)));
            }
            return Ok(());
        }
        Ty::Foreign(..) | Ty::Sum(_) | Ty::Rec(_) | Ty::Var(_) | Ty::Tuple(_) => match a {
            Pipe::Name(n) => cx.local(*n).unwrap_or_else(|| cx.fresh()),
            // A parameter given on to one whose type the declaration leaves open is its value.
            Pipe::Var(Slot::Param(i, ..)) if matches!(t, Ty::Var(_)) => cx.params[cx.base + *i].clone(),
            a => value_step(cx, a, previous, |cx| owner.show(cx))?,
        },
        _ => return Ok(()),
    };
    let base = cx.base;
    cx.site(Kind::Value, None, || super::ast::stage(a));
    cx.junction(Rule::Arg, &gives, t, t, at, Allow::Any, None, move |cx, f, g, w| {
        Some(match a {
            a if f == Fault::Default => opt_needed(cx, &super::ast::stage(a), g),
            Pipe::Var(Slot::Local(n, Holds::Value)) if cx.names[base..base + cx.span].iter().any(|m| *n == *m) => format!("{}; parameter {n} is {}", owner.show(cx), cx.zonk(g)),
            a if noun(cx, w) => value_error(cx, f, g, w, a, &owner.show(cx)),
            _ if let Some(m) = mapped(cx, a, g, w) => m,
            Pipe::Var(Slot::Param(i, ..)) => format!("{}; parameter {} is {}", owner.show(cx), cx.names[base + *i], cx.zonk(g)),
            a => format!("{}; {}", owner.show(cx), step_gives(cx, a, g, w)),
        })
    })?;
    Ok(())
}

/// The types of a function's parameters (those of `params` that are not its last one), its last
/// parameter and its result by the check of its body.
pub(crate) struct DefTypes {
    pub(crate) params: Vec<Ty>,
    pub(crate) last: Ty,
    pub(crate) result: Ty,
    pub(crate) out: Option<std::sync::Arc<super::ast::RoleCall>>,
    /// What its calls need of the implementations, in the variables of its signature.
    pub(crate) obs: Vec<super::traits::Ob>,
    /// The types the check records on its body.
    pub(crate) recorded: super::infer::Recorded,
}

/// A function's body to check (`check_defs`): `what` names it in errors, `full` is its full
/// name; `names` and `params` are its parameters, their types written or given by their uses
/// (`None` for one to infer), `lead` the one that is its last parameter; `last`, that parameter's
/// type where it is known (the value an expression reads implicitly, the earlier definition's),
/// else what the body takes; `result`, the earlier definition's result, which the body must give.
/// `values` are the parameters read as values. `body` is checked on a value of that type.
pub(crate) struct DefCheck<'a> {
    /// Its constraints, which the calls of it in the group need.
    pub(crate) wheres: &'a super::traits::WhereCell,
    /// The type variables of the types written are shared by all of them (a method's).
    pub(crate) link: bool,
    pub(crate) what: &'a str,
    pub(crate) full: super::sym::Full,
    pub(crate) names: &'a [super::sym::Sym],
    pub(crate) params: &'a [Option<Ty>],
    pub(crate) lead: Option<usize>,
    pub(crate) last: Option<&'a Ty>,
    pub(crate) result: Option<&'a Ty>,
    pub(crate) body: &'a Pipe,
    pub(crate) values: &'a [usize],
    /// A `@junction` or `@convert` body, its steps in a `Pipe::Seq` one each: no step takes
    /// the previous step's output.
    pub(crate) separate: bool,
}

/// What the bodies of a group of functions that call each other say of their types
/// (`DefTypes`), one each. They are inferred together, a call inside the group with the types
/// the callee has there, and generalized after the whole group; a type no body fixes is a type
/// variable of the signature.
pub(crate) fn check_defs(group: &[DefCheck]) -> Result<Vec<DefTypes>, String> {
    let names: Vec<Sym> = group.iter().flat_map(|d| d.names.iter().copied()).collect();
    let cx = &mut Infer::none();
    cx.record = true;
    cx.reserve(64 * group.len());
    cx.names = names;
    let mut parts = Vec::with_capacity(group.len());
    for d in group {
        let base = cx.params.len();
        let mut linked: Vec<(u32, Ty)> = Vec::new();
        let mut seed = |cx: &mut Infer, t: &Ty| match d.link {
            true => seed_in(cx, t, &mut linked),
            false => seed(cx, t),
        };
        let ps: Vec<Ty> = d.params.iter().map(|t| match t {
            Some(t) => seed(cx, t),
            None => cx.fresh(),
        }).collect();
        let previous = match (d.lead, d.last) {
            (Some(i), _) => ps[i].clone(),
            (None, Some(t)) => seed(cx, t),
            (None, None) => cx.fresh(),
        };
        let result = match d.result {
            Some(t) => seed(cx, t),
            None => cx.fresh(),
        };
        let others: Vec<Ty> = ps.iter().enumerate().filter(|(i, _)| Some(*i) != d.lead).map(|(_, t)| t.clone()).collect();
        cx.values.extend(d.values.iter().map(|i| base + i));
        cx.params.extend(ps);
        cx.own.push(Own { full: d.full, params: others.clone(), last: previous.clone(), result: result.clone() });
        cx.out.push(None);
        parts.push((base, others, previous, result));
    }
    let mut gives = Vec::with_capacity(group.len());
    for (k, (d, (base, ..))) in group.iter().zip(&parts).enumerate() {
        (cx.base, cx.span, cx.body) = (*base, d.names.len(), k);
        let t = match (d.separate, d.body) {
            (true, Pipe::Seq(ps)) => separate_steps(cx, ps, &parts[gives.len()].2),
            _ => step(cx, d.body, &parts[gives.len()].2),
        }
        .and_then(|t| cx.settle().map(|_| t))
        .map_err(|e| format!("{}: {e}", d.what))?;
        gives.push(t);
    }
    let what = |e: String| format!("{}: {e}", group.iter().map(|d| d.what).collect::<Vec<_>>().join(", "));
    cx.choose().map_err(|(k, e)| format!("{}: {e}", group[k].what))?;
    cx.finish().map_err(what)?;
    for (k, (d, (_, _, previous, result))) in group.iter().zip(&mut parts).enumerate() {
        // A result only a call of itself gives is what it takes.
        if d.result.is_none() && matches!((cx.resolve(&gives[k]), cx.resolve(result)), (Ty::Var(a), Ty::Var(b)) if a == b) {
            cx.unify(&gives[k], previous);
        }
        let before = d.result.is_some();
        cx.site(Kind::Result, None, || d.what.to_string());
        let (body, start) = (d.body, d.lead.is_none().then(|| "(the body starts with no previous output)"));
        cx.junction(Rule::Arg, &gives[k], result, result, At::Out(k), Allow::Any, None, move |cx, _, g, r| match before {
            true => Some(format!("the body gives {}{}, where its definition before gives {}", cx.zonk(g), unfed(cx, body, g, start), cx.zonk(r))),
            false => Some(format!("the body gives {}{}, where its calls in the functions it calls each other with take {}", cx.zonk(g), unfed(cx, body, g, start), cx.zonk(r))),
        })
            .map_err(|e| format!("{}: {e}", d.what))?;
    }
    cx.finish().map_err(what)?;
    let general: Vec<(Vec<Ty>, Vec<u32>)> = parts
        .into_iter()
        .map(|(_, others, previous, result)| {
            let mut all = others;
            all.push(previous);
            all.push(result);
            cx.generalize(&all)
        })
        .collect();
    let orders: Vec<&[u32]> = general.iter().map(|g| &g.1[..]).collect();
    let obs: Vec<Vec<super::traits::Ob>> = (0..group.len()).map(|k| obligations(cx, k, &orders, group)).collect();
    let recorded = cx.write_checked_in(general.iter().map(|g| g.1.clone()).collect());
    Ok(general
        .into_iter()
        .zip(obs)
        .enumerate()
        .map(|(k, ((mut ts, _), obs))| {
            let result = ts.pop().unwrap();
            let previous = ts.pop().unwrap();
            DefTypes { params: ts, last: previous, result, out: cx.out[k].clone(), obs, recorded: recorded.clone() }
        })
        .collect())
}

/// What the calls in the body of the function at `k` of the group need of the
/// implementations, in the variables of its signature (`orders[k]`, the variables of the check
/// they stand for), those of no variable of it past `traits::FREE`.
fn obligations(cx: &Infer, k: usize, orders: &[&[u32]], group: &[DefCheck]) -> Vec<super::traits::Ob> {
    use super::traits::{FREE, Ob, Want};
    let at = |t: &Ty| cx.zonk(t).map_vars(&mut |v| Ty::Var(orders[k].iter().position(|o| *o == v).map_or(FREE + v, |i| i as u32)));
    cx.wanted
        .iter()
        .filter(|w| w.body == k)
        .filter_map(|w| {
            let (want, args) = match &w.need {
                super::infer::Need::Trait(t) => (Want::Trait(t.clone()), w.args.iter().map(at).collect()),
                super::infer::Need::Compare => (Want::Compare, w.args.iter().map(at).collect()),
                super::infer::Need::Def(c) => (Want::Def(c.clone()), w.args.iter().map(at).collect()),
                super::infer::Need::Own(j) if orders[*j].is_empty() => return None,
                super::infer::Need::Own(j) => (Want::Def(group[*j].wheres.clone()), orders[*j].iter().map(|v| at(&Ty::Var(*v))).collect()),
            };
            Some(Ob { want, args, cell: w.cell.clone(), who: w.who.clone() })
        })
        .collect()
}

/// `seed` with the variables of the types read before (`seen`) the same.
fn seed_in(cx: &mut Infer, t: &Ty, seen: &mut Vec<(u32, Ty)>) -> Ty {
    t.map_vars(&mut |k| match seen.iter().find(|(j, _)| *j == k) {
        Some((_, v)) => v.clone(),
        None => {
            let v = cx.fresh();
            seen.push((k, v.clone()));
            v
        }
    })
}

/// The type `t` a definition is read with, its type variables (from a signature, or an
/// element type elaboration left open) fresh variables of `cx`.
fn seed(cx: &mut Infer, t: &Ty) -> Ty {
    let mut fresh: Vec<(u32, Ty)> = Vec::new();
    t.map_vars(&mut |k| match fresh.iter().find(|(j, _)| *j == k) {
        Some((_, v)) => v.clone(),
        None => {
            let v = cx.fresh();
            fresh.push((k, v.clone()));
            v
        }
    })
}

/// The types of the top-level local variables `locals` and of the value `previous` the steps
/// before give, after the top-level steps `tops`; after an error the value's type is a
/// variable.
pub(crate) fn top_types(locals: &mut Vec<(Name, Ty)>, previous: &mut Ty, tops: &[super::run::Top]) {
    let cx = &mut Infer::none();
    for (n, t) in locals.iter() {
        let t = fresh_vars(cx, t);
        cx.bind_local(*n, t);
    }
    let mut t = fresh_vars(cx, previous);
    let mut ok = true;
    for top in tops.iter().filter(|top| top.gives != super::run::Gives::Fn) {
        match step(cx, &top.pipe, &t) {
            Ok(g) => t = g,
            Err(_) => {
                ok = false;
                break;
            }
        }
    }
    ok = ok && cx.finish().is_ok();
    *locals = cx.locals.iter().map(|(n, t)| (*n, cx.zonk(t))).collect();
    *previous = if ok { cx.zonk(&t) } else { Ty::Var(0) };
}

/// The type the top-level definition `p` of a global variable gives it where none is recorded
/// yet, `p` checked as `top_types` checks a statement; else `p` checked against the type
/// recorded, and `None`.
pub(crate) fn defined_type(locals: &[(Name, Ty)], previous: &Ty, p: &Pipe, module: Option<Sym>) -> Result<Option<Ty>, String> {
    let cx = &mut Infer::none();
    cx.module = module;
    for (n, t) in locals.iter() {
        let t = fresh_vars(cx, t);
        cx.bind_local(*n, t);
    }
    let t = fresh_vars(cx, previous);
    step(cx, p, &t)?;
    cx.finish()?;
    Ok(cx.defined.take().map(|g| cx.zonk(&g)))
}
