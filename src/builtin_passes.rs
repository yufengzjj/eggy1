//! The built-in functions of the pipeline language that run the passes of the simplification:
//! the passes over one term, the pre-pass, egglog rounds, polish, the conditions on terms,
//! and the combinators that count stats or need a `linear_mba::Ctx`.

use crate::counter::{self, Counter};
use crate::{linear_mba, minimal, stats};
use crate::cand::{self, Cand, TermType, intern};
use crate::eval::{Op, Term, parse, show, size};
use crate::lang::ast::{Args, Feed, Fun, Holds, Pipe, Slot};
use crate::lang::builtins::{BUILTINS, Builtin, Impl, num_of};
use crate::lang::check::reads_beside;
use crate::lang::eval::{Env, In, Kept, Lex, Steps, Value, apply_arg, fail, failed, fed, past, reads, run_arg, scoped, with_kept_values};
use crate::lang::flow::written_last_at;
use crate::lang::types::{Sig, Ty};
use crate::lang::value::Foreign;
use crate::linear_mba::{Ctx, GIVEN, Key, TermPass};
use crate::lang::Compiled;
use std::cell::Cell;
use std::rc::Rc;
use std::sync::{Arc, LazyLock};

/// The Rust code of the built-in function `sig` that the simplification implements: `OWN`,
/// the passes over one term, or the polish passes (`polish_NAME`), each by its name.
pub(crate) fn implementation(sig: &'static Sig) -> Option<Impl> {
    let name = sig.name.as_str();
    if let Some(imp) = crate::lims::constructor(sig) {
        return Some(imp);
    }
    if let Some((_, imp)) = OWN.iter().find(|(n, _)| *n == name) {
        return Some(imp.clone());
    }
    if let Some((_, f)) = linear_mba::TERM_PASSES.iter().find(|(n, _)| *n == name) {
        let alt = sig.result.is_opt().then(|| linear_mba::ALTERNATIVES.iter().find(|(a, _)| *a == name).map_or(0, |(_, bit)| *bit));
        return Some(pass(sig, *f, alt));
    }
    let (_, f) = linear_mba::POLISH.iter().find(|(n, _)| name.strip_prefix("polish_") == Some(n))?;
    let f = *f;
    Some(Impl::native(move |args, vals, c, env| {
        let subs = Subs::of(sig, args, env);
        let fns = Fns::new(&subs, vals);
        let c = c.get();
        Ok(with_ctx(env, cand::of(c), |w| term_pass(fns.name(), |t, w| f(t, w, &fns), None, c, w)).unwrap_or_else(|| c.clone()))
    }))
}

/// The pass over one term `f`, an alternative setting the `used` bit `alt` where it is one: an
/// alternative gives none without a form, any other pass its input unchanged. An alternative
/// with a `used` bit takes its switch first (`linear_mba::switch`) and gives none where it is 0.
fn pass(sig: &'static Sig, f: TermPass, alt: Option<u8>) -> Impl {
    Impl::native(move |args, vals, c, env| {
        let subs = Subs::of(sig, args, env);
        let fns = Fns::new(&subs, vals);
        let c = c.get();
        let out = with_ctx(env, cand::of(c), |w| match alt {
            Some(bit) if bit != 0 && linear_mba::switch(bit, fns.num(0)) == 0 => None,
            _ => term_pass(fns.name(), |t, w| f(t, w, &fns), alt, c, w),
        });
        Ok(out.unwrap_or_else(|| if alt.is_some() { Value::None } else { c.clone() }))
    })
}

/// A function of one term that gives a number.
fn term_num(f: impl Fn(&[Value], &Cand, &Env) -> u64 + Send + Sync + 'static) -> Impl {
    Impl::num(move |vs, t, env| f(vs, cand::of(t), env))
}

/// The built-in functions the simplification implements other than the passes over one term,
/// by name.
pub(crate) static OWN: LazyLock<Vec<(&str, Impl)>> = LazyLock::new(|| {
    vec![
        ("scope", Impl::owned(scope)),
        ("best", Impl::owned(best)),
        ("retry", Impl::owned(retry)),
        ("used", Impl::owned(used)),
        ("regions", Impl::owned(regions)),
        ("again", Impl::owned(again)),
        ("tag", Impl::owned(tag)),
        ("origin", Impl::owned(origin)),
        ("label", Impl::owned(label)),
        ("prepass", Impl::native(|a, _, t, env| prepass(a, t.get(), env))),
        ("egglog", Impl::owned(egglog)),
        ("take_minimal", Impl::native(|_, vs, set, _| take_minimal(lims_of(&vs[0]), set.value()))),
        ("polish", Impl::owned(polish)),
        ("reprint", Impl::native(|_, _, t, _| reprint(t.get()))),
        ("settle", Impl::owned(settle)),
        ("parse", Impl::native(|_, vs, i, _| parse_text(text_of(&vs[0]), text_of(vs.get(1).unwrap_or(i.get()))))),
        ("show", Impl::native(|_, _, t, _| Ok(Value::Text(cand::of(t.get()).show().into())))),
        ("new_counter", Impl::native(|_, _, n, _| Ok(counter::value(Counter::new(num_of(n.get())))))),
        ("counter", Impl::native(|_, vs, from, _| Ok(counter::value(Counter::within(num_of(&vs[0]), counter::of(from.get())))))),
        ("left", Impl::num(|_, c, _| counter::of(c).left())),
        ("pre_done", Impl::owned(pre_done)),
        ("size", term_num(|_, m, _| m.size() as u64)),
        ("vars", term_num(|_, m, _| stats::shape(m.tree()).vars as u64)),
        ("depth", term_num(|_, m, _| stats::shape(m.tree()).depth as u64)),
        ("mul", term_num(|_, m, _| stats::shape(m.tree()).mul as u64)),
        ("bitconst", term_num(|_, m, _| stats::shape(m.tree()).bitconst as u64)),
        ("arith_in_bit", term_num(|_, m, _| stats::shape(m.tree()).arith_in_bit as u64)),
        ("shift", term_num(|_, m, _| stats::shape(m.tree()).shift as u64)),
        ("div", term_num(|_, m, _| stats::shape(m.tree()).div as u64)),
        ("opaque", term_num(|_, m, _| opaque(m.tree()) as u64)),
        ("minimal", Impl::num(|vs, set, _| proved_minimal(set.elems(), &lims_of(&vs[0])).is_some() as u64)),
        ("mixed", term_num(|_, m, _| crate::mixed(m.tree()) as u64)),
        ("selects", term_num(|vs, m, env| with_ctx(env, m, |w| linear_mba::selects(m.tree(), w, &lims_of(&vs[0]))) as u64)),
        ("replaceable", term_num(|vs, m, env| with_ctx(env, m, |c| crate::tfunc::replacement(m.tree(), c, &lims_of(&vs[0])).is_some()) as u64)),
        ("no_leaves", term_num(|_, m, env| with_ctx(env, m, |w| linear_mba::leaf_count(m.tree(), w) == 0) as u64)),
        ("wide", term_num(|vs, m, env| with_ctx(env, m, |w| linear_mba::leaf_count(m.tree(), w) > lims_of::<crate::lims::RegionLims>(&vs[0]).max_leaves) as u64)),
        ("const_bitwise", term_num(|_, m, env| with_ctx(env, m, |w| linear_mba::const_bitwise(m.tree(), w)) as u64)),
    ]
});

/// How `Sub` runs a built-in function at once, by `Builtin::id`: the passes over one term that
/// are no alternatives, and the polish passes.
#[derive(Clone, Copy)]
enum Fast {
    Each(TermPass),
    Polish(fn(&Term, &Ctx, &Fns<'_, '_>) -> Option<Term>),
}

static FAST: LazyLock<Vec<Option<Fast>>> = LazyLock::new(|| {
    let fast = |b: &Builtin| {
        let pass = linear_mba::TERM_PASSES.iter().find(|(n, _)| *n == b.name).filter(|_| !b.sig.result.is_opt());
        match pass {
            Some((_, f)) => Some(Fast::Each(*f)),
            None => linear_mba::POLISH.iter().find(|(n, _)| b.name.strip_prefix("polish_") == Some(n)).map(|(_, f)| Fast::Polish(*f)),
        }
    };
    BUILTINS.iter().map(fast).collect()
});

/// The input features of `stats::shape` that conditions compare (`mul >= 4`).
pub const FEATURES: [&str; 8] = ["size", "vars", "depth", "mul", "bitconst", "arith_in_bit", "shift", "div"];

/// `f` on the context of the run's innermost `scope`, or on a fresh one of the type of `t`.
pub(crate) fn with_ctx<R>(env: &Env, t: &Cand, f: impl FnOnce(&Ctx) -> R) -> R {
    match env.state::<Ctx>() {
        Some(c) => f(&c),
        None => f(&Ctx::of(t.ty)),
    }
}

pub(crate) fn size_of(s: &str) -> usize {
    size(&parse(s))
}

/// Whether `t` has a shift, division or mulhi.
pub(crate) fn opaque(t: &Term) -> bool {
    match t {
        Term::Op(Op::Shl | Op::Shr | Op::Div | Op::Mod | Op::Mulhi, _) => true,
        Term::Op(_, a) => a.iter().any(opaque),
        _ => false,
    }
}

/// The value of the foreign type `T` in `v`, a value argument the check gave that type.
fn lims_of<T: Foreign + Copy>(v: &Value) -> T {
    crate::lims::of(v).expect("a value of the type")
}

/// The text in `v`, a value argument the check gave that type.
fn text_of(v: &Value) -> &str {
    match v {
        Value::Text(t) => t,
        _ => unreachable!("a text argument"),
    }
}

/// The first element of `set` proved minimal. Without a shift, division or mulhi in the
/// elements, only smaller terms without them need ruling out: no rule makes one.
pub(crate) fn proved_minimal<'v>(set: &'v [Value], lim: &crate::lims::MinimalLims) -> Option<&'v Value> {
    let t_only = !set.iter().any(|c| opaque(cand::of(c).tree()));
    let ty = set.first().and_then(|c| cand::of(c).ty.num_type());
    set.iter().find(|c| {
        let t = cand::of(c).tree();
        minimal::is_tidy(t) && (ty.is_some_and(|ty| minimal::is_minimal(t, ty, lim)) || t_only && minimal::is_t_minimal(t, lim))
    })
}

thread_local! {
    /// Seconds the last egglog round took.
    static LAST_ROUND: Cell<f64> = const { Cell::new(0.0) };
}

/// Starts a program on this thread: no egglog round timed yet.
pub fn start() {
    LAST_ROUND.with(|r| r.set(0.0));
}

/// Whether work taking `secs` more would end past the `time_limit` in force; the step is then
/// skipped (`crate::lang::eval::skip`).
pub(crate) fn past_deadline(secs: f64, env: &Env) -> bool {
    past(secs) && {
        crate::lang::eval::skip(env);
        true
    }
}

/// What a step skipped past the time limit means here: a count in `time_limit/skipped`.
pub(crate) fn skipped(_: &Env) {
    stats::add("time_limit/skipped", 0.0);
}

/// `p` on a context of the type of the first element; on an empty list, `p` alone.
fn scope(args: &Args, _: &[Value], set: Value, env: &Env) -> Steps {
    let Some(ty) = set.elems().first().map(|c| cand::of(c).ty) else { return scoped(|| run_arg(args, 0, set, env)) };
    let ctx = Rc::new(Ctx::of(ty));
    let out = env.with_state(ctx.clone(), || scoped(|| run_arg(args, 0, set, env)));
    put_used(env, take_used(env) | ctx.swap_used(0));
    out
}

/// The `used` bits of the run's innermost scope set since the last call, which clears them.
fn take_used(env: &Env) -> u8 {
    env.state::<Ctx>().map_or(0, |c| c.swap_used(0))
}

fn put_used(env: &Env, bits: u8) {
    if let Some(c) = env.state::<Ctx>() {
        c.swap_used(bits);
    }
}

/// `(p's list, the bits of clustered (1) and wide_blocks (2) whose forms a pass kept while p ran)`.
fn used(args: &Args, _: &[Value], set: Value, env: &Env) -> Result<Value, crate::lang::Error> {
    let outer = take_used(env);
    let out = run_arg(args, 0, set, env);
    let bits = take_used(env);
    put_used(env, outer | bits);
    Ok(Value::Tuple(Rc::from([out?.into_list(), Value::Num((bits & !GIVEN) as u64)])))
}

fn tag(args: &Args, vs: &[Value], set: Value, env: &Env) -> Steps {
    let (name, trace) = (text_of(&vs[0]), num_of(&vs[1]) != 0);
    let clock = std::time::Instant::now();
    let before = set.elems().first().cloned();
    let mut out = run_arg(args, 2, set, env)?.into_elems();
    stats::add(&format!("{name}/run"), stats::since(clock));
    if let Some(o) = out.first_mut().filter(|m| !before.as_ref().is_some_and(|b| b.same(m))) {
        let m = cand::of(o);
        stats::add(&format!("{name}/won"), 0.0);
        stats::add(&format!("{name}/won/{}", m.origin), 0.0);
        if let Some(b) = before.as_ref().map(cand::of).filter(|b| m.size() < b.size()) {
            if trace {
                eprintln!("{name}: {} -> {}", b.size(), m.size());
            }
            stats::produced(name, m.tree(), b.size() - m.size(), m.ty.mask());
        }
        *o = m.with_origin(intern(name));
    }
    Ok(Value::List(out))
}

fn origin(args: &Args, vs: &[Value], set: Value, env: &Env) -> Steps {
    let name = intern(text_of(&vs[0]));
    let clock = std::time::Instant::now();
    let out = run_arg(args, 1, set, env)?;
    stats::add(&format!("pre/{name}/made"), stats::since(clock));
    Ok(Value::List(out.elems().iter().map(|c| cand::of(c).with_origin(name)).collect()))
}

fn regions(args: &Args, _: &[Value], set: Value, env: &Env) -> Steps {
    let (sub, p) = (Sub::of(&args[0], env), &args[1]);
    let set = set.into_elems();
    let Some(first) = set.first() else { return Ok(Value::List(set)) };
    let w = with_ctx(env, cand::of(first), |c| c.narrow(c.w));
    let mut out = Vec::with_capacity(set.len());
    for c in set {
        let (mut err, mut won) = (None, None);
        let r = linear_mba::on_region(cand::of(&c).tree(), &w, &sub, || {
            DEFERRED.with(|d| d.borrow_mut().push((run_key(env), None)));
            let rebuilt = apply_arg(p, Value::List(vec![c.clone()]), env);
            won = DEFERRED.with(|d| d.borrow_mut().pop()).and_then(|(_, w)| w);
            match rebuilt {
                Ok(o) => o.elems().first().map(|b| cand::of(b).tree().clone()),
                Err(e) => {
                    err = Some(e);
                    None
                }
            }
        });
        if let Some(e) = err {
            return Err(e);
        }
        if let Some((name, sizes, input)) = won {
            stats::won_among(name, &sizes, input, &r, w.mask);
        }
        out.push(Cand::of(r, &c));
    }
    Ok(Value::List(out))
}

fn again(args: &Args, _: &[Value], set: Value, env: &Env) -> Steps {
    let sub = Sub::of(&args[0], env);
    let mut out = run_arg(args, 1, set.clone(), env)?.into_elems();
    if let (Some(m), Some(t)) = (out.first_mut(), set.elems().first()) {
        if let Some(r) = with_ctx(env, cand::of(t), |w| linear_mba::again(cand::of(t).tree(), cand::of(m).tree(), w, &sub)) {
            *m = Cand::of(r, m);
        }
    }
    Ok(Value::List(out))
}

/// A `won` to count: the winning pass, each pass's size, the input's size.
type Won = (&'static str, Vec<(&'static str, usize)>, usize);

/// Counts `won` for the alternative pass (`linear_mba::ALTERNATIVES`, the origin of its
/// elements) whose element `best` keeps; inside a `regions`, leaves it for that to count.
fn count_won(out: &[Value], set: &[Value], env: &Env) {
    let name = |c: &Cand| match linear_mba::ALTERNATIVES.iter().any(|(a, _)| *a == c.origin) {
        true => c.origin,
        false => "",
    };
    let (Some(input), Some(kept)) = (set.first().map(cand::of), out.iter().map(cand::of).min_by_key(|c| c.size())) else { return };
    let winner = name(kept);
    if winner.is_empty() {
        return;
    }
    let sizes: Vec<(&str, usize)> = out.iter().map(cand::of).map(|c| (name(c), c.size())).collect();
    let mut won = Some((winner, sizes, input.size()));
    DEFERRED.with(|d| {
        if let Some((k, w @ None)) = d.borrow_mut().last_mut()
            && *k == run_key(env)
        {
            *w = won.take();
        }
    });
    if let Some((winner, sizes, input)) = won {
        stats::won_among(winner, &sizes, input, kept.tree(), kept.ty.mask());
    }
}

thread_local! {
    /// The `won` each `regions` under way leaves for itself, by the address of its run: a
    /// `best` of that run, not of a run it starts, leaves its count there.
    static DEFERRED: std::cell::RefCell<Vec<(usize, Option<Won>)>> = const { std::cell::RefCell::new(Vec::new()) };
}

fn run_key(env: &Env) -> usize {
    env as *const Env as usize
}

fn best(args: &Args, vs: &[Value], set: Value, env: &Env) -> Steps {
    let k = usize::try_from(num_of(&vs[0])).unwrap_or(usize::MAX);
    let mut out = Vec::new();
    for i in 1..args.len() {
        let r = run_arg(args, i, set.clone(), env)?;
        out.extend(r.into_elems());
    }
    if stats::on() {
        count_won(&out, set.elems(), env);
    }
    let mut out = cand::distinct(out);
    out.sort_by_cached_key(|c| cand::of(c).size());
    out.truncate(k.max(1));
    Ok(Value::List(out))
}

fn retry(args: &Args, _: &[Value], set: Value, env: &Env) -> Steps {
    let out = run_arg(args, 1, set.clone(), env)?;
    if !env.holds(&args[0], &out) {
        return Ok(out);
    }
    let again = run_arg(args, 2, set, env)?;
    let take = match (again.elems().first(), out.elems().first()) {
        (Some(b), Some(a)) => cand::of(b).size() <= cand::of(a).size(),
        (b, _) => b.is_some(),
    };
    Ok(if take { again } else { out })
}

/// A function of the language that a pass runs on parts of its term: the argument of a
/// parameter such as `sub` in `(relate sub:[term]->[term] t:term) term`, resolved where the pass is
/// called.
pub(crate) struct Sub<'a> {
    /// Tells functions apart in memo keys: the definition run, or the term written; `None` for
    /// one that reads variables of the run it is written in, whose results are not memoized.
    pub(crate) id: Option<u64>,
    passes: &'a Compiled,
    body: Body<'a>,
    /// The run it is written in; `None` for the body of a function without parameters, which
    /// is a run of its own.
    lex: Option<Rc<Lex>>,
    /// How the call of a function without parameters is fed the list, which runs its body.
    feed: Feed,
    /// How it runs at once (`FAST`): where its body is a call of a pass over one term or a
    /// polish pass that leaves the last parameter to its input, and whose value arguments do
    /// not read that input.
    fast: Option<Fast>,
    /// The function arguments of that call where the body is a `Body::Def`, made on first
    /// use: they are the same at every call.
    subs: std::cell::OnceCell<Box<Subs<'a>>>,
    /// The run its value arguments are evaluated in, made on first use.
    run: std::cell::OnceCell<Env<'a>>,
    /// Their values, kept from one run at once to the next (`Kept`), made on first use.
    kept: std::cell::OnceCell<Kept>,
}

/// What a `Sub` runs.
enum Body<'a> {
    /// A function without parameters of `Sub::passes`, and its body as a pipeline on the input.
    Def(&'a crate::lang::defs::Def, &'a Pipe),
    /// A term as written, and the function without parameters it is the body of, if any.
    Term(Pipe, Option<Arc<crate::lang::defs::Def>>),
    /// A call with parameters left, the input the last (`ast::Apply`), and the arguments it
    /// was given so far.
    Partial(crate::lang::eval::Closure),
}

impl Body<'_> {
    fn pipe(&self) -> &Pipe {
        match self {
            Body::Def(_, p) => p,
            Body::Term(p, _) => p,
            Body::Partial(c) => &c.body,
        }
    }

    /// How a `Sub` with this body runs at once (`Sub::fast`).
    fn fast(&self) -> Option<Fast> {
        match self.pipe() {
            Pipe::App(Fun::Builtin(b), args) if written_last_at(b, args).is_none() && !reads_beside(args, &b.sig.params) => FAST[b.id],
            _ => None,
        }
    }
}

impl<'a> Sub<'a> {
    fn of_body(id: Option<u64>, passes: &'a Compiled, body: Body<'a>, lex: Option<Rc<Lex>>, feed: Feed) -> Sub<'a> {
        let fast = body.fast();
        Sub { id, passes, body, lex, feed, fast, subs: Default::default(), run: Default::default(), kept: Default::default() }
    }

    /// The function `arg` written in the run `lex`: a parameter's argument or a function
    /// variable's closure, as written where they come from, and a function without
    /// parameters by the definition a call runs.
    pub(crate) fn new(arg: &Pipe, lex: Option<&Rc<Lex>>, passes: &'a Compiled) -> Sub<'a> {
        let (mut at, mut p, mut lex) = (arg as *const Pipe as u64, arg.clone(), lex.cloned());
        loop {
            (at, p, lex) = match &p {
                Pipe::Var(Slot::Param(i, _, _)) => {
                    let f = lex.as_ref().and_then(|l| l.frame.clone()).expect("a parameter outside the body of its function");
                    (&f.args[*i] as *const Pipe as u64, f.args[*i].clone(), Some(f.caller.clone()))
                }
                Pipe::Var(x @ (Slot::Local(_, Holds::Fn(_)) | Slot::Given(_))) => {
                    let c = match (x, lex.as_ref()) {
                        (Slot::Local(n, _), Some(l)) => l.regs.borrow().get(n).cloned(),
                        (Slot::Given(k), Some(l)) => l.given.get(*k).cloned().flatten(),
                        _ => None,
                    };
                    let Some(Value::Fn(c)) = c else { unreachable!("{p:?} holds no function value") };
                    if matches!(*c.body, Pipe::Apply(_)) {
                        return Sub::of_body(None, passes, Body::Partial(c), None, Feed::Whole);
                    }
                    (Arc::as_ptr(&c.body) as u64, (*c.body).clone(), Some(c.lex.clone()))
                }
                Pipe::Apply(a) => {
                    let c = crate::lang::eval::partial_closure(a, lex.as_ref().expect("a call written in a run"));
                    return Sub::of_body(None, passes, Body::Partial(c), None, Feed::Whole);
                }
                Pipe::App(Fun::Def(c), args) if c.def.late() => {
                    let d = c.latest_def(&passes.defs);
                    if !d.bare() {
                        at ^= (Arc::as_ptr(d) as u64).rotate_left(32);
                        break;
                    }
                    let id = Some(Arc::as_ptr(d) as u64);
                    let body = match passes.defs.get(d.slot.unwrap_or(usize::MAX)).filter(|e| Arc::ptr_eq(e, d)) {
                        Some(d) => Body::Def(d, &d.pipeline),
                        None => Body::Term((*d.pipeline).clone(), Some(d.clone())),
                    };
                    return Sub::of_body(id, passes, body, None, args.cell.feed());
                }
                _ => break,
            };
        }
        let bare = lex.as_ref().is_none_or(|l| l.frame.is_none() && l.regs.borrow().is_empty());
        let closed = || {
            let (mut names, mut params) = (Vec::new(), Vec::new());
            reads(&p, &mut names, &mut params);
            names.is_empty() && params.is_empty()
        };
        let id = (bare || closed()).then_some(at);
        Sub::of_body(id, passes, Body::Term(p, None), lex, Feed::Whole)
    }

    /// `new` for an argument of a call in the run `env`.
    pub(crate) fn of(arg: &Pipe, env: &Env<'a>) -> Sub<'a> {
        Sub::new(arg, Some(&env.lex.borrow()), env.passes)
    }

    /// What it gives for `set` in the run `env`; it reads the variables of the run it is
    /// written in.
    pub(crate) fn run_in(&self, set: Value, env: &Env) -> Steps {
        crate::lang::eval::deeper(|| self.name(), || self.run_body(set, env))
    }

    fn run_body(&self, set: Value, env: &Env) -> Steps {
        if let Body::Partial(c) = &self.body {
            return env.run_closure(c, In::Own(set), &Ty::Any);
        }
        match &self.lex {
            None if self.feed != Feed::Whole => fed(self.feed, In::Own(set), |x| apply_arg(self.body.pipe(), x.value(), env)),
            None => apply_arg(self.body.pipe(), set, env),
            Some(l) => {
                let outer = env.lex.replace(l.clone());
                let out = apply_arg(self.body.pipe(), set, env);
                env.lex.replace(outer);
                out
            }
        }
    }

    /// The function's name, or the term written, for errors.
    fn name(&self) -> String {
        match &self.body {
            Body::Def(d, _) => d.name.clone(),
            Body::Term(_, Some(d)) => d.name.clone(),
            Body::Term(p, None) => crate::lang::ast::show(p),
            Body::Partial(c) => crate::lang::ast::show(&c.body),
        }
    }

    /// Its main result on the term `t` of the run `w`: a pass over one term runs at once,
    /// without the counts of a step; anything else as a run of its own.
    fn on(&self, t: &Term, w: &Ctx) -> Option<Term> {
        crate::lang::eval::deeper(|| self.name(), || self.on_once(t, w)).unwrap_or_else(|e| {
            fail(&e);
            None
        })
    }

    fn on_once(&self, t: &Term, w: &Ctx) -> Result<Option<Term>, crate::lang::Error> {
        if let Some(fast) = self.fast
            && let Pipe::App(Fun::Builtin(b), args) = self.body.pipe()
        {
            let run = self.run.get_or_init(|| {
                let run = Env::new(self.passes);
                if let Some(l) = &self.lex {
                    run.lex.replace(l.clone());
                }
                run
            });
            // `fast` holds only where the value arguments do not read the input.
            let go = |subs: &Subs<'_>| {
                let kept = self.kept.get_or_init(|| Kept::new(run, b, args, args.len()));
                with_kept_values(run, b, args, kept, Some(&Value::None), In::Ref(&Value::None), |vals, _| {
                    let fns = Fns::new(subs, vals);
                    let r = match fast {
                        Fast::Each(f) => f(t, w, &fns),
                        Fast::Polish(f) => f(t, w, &fns),
                    };
                    Some(r.unwrap_or_else(|| t.clone()))
                })
            };
            return match &self.body {
                &Body::Def(_, body) => go(self.subs.get_or_init(|| Box::new(Subs::new(b.sig, call_args(body), None, self.passes)))),
                _ => go(&Subs::new(b.sig, args, self.lex.as_ref(), self.passes)),
            };
        }
        let env = Env::new(self.passes);
        let input = Cand::named(t.clone(), "input", w.ty());
        let out = env.with_state(Rc::new(w.narrow(w.w)), || scoped(|| self.run_body(Value::List(vec![input]), &env)));
        Ok(out.inspect_err(fail).ok().and_then(|o| o.into_elems().into_iter().next()).map(cand::into_tree))
    }

    /// Its main result on `t`, or `t` when it gives none.
    pub(crate) fn term(&self, t: &Term, w: &Ctx) -> Term {
        self.on(t, w).unwrap_or_else(|| t.clone())
    }

    /// Its main result on `t`, `None` when it gives none.
    pub(crate) fn alt(&self, t: &Term, w: &Ctx) -> Option<Term> {
        self.on(t, w)
    }
}

/// The arguments of the call `p`.
fn call_args(p: &Pipe) -> &Args {
    match p {
        Pipe::App(_, args) => args,
        _ => unreachable!("a call"),
    }
}

/// The function arguments of a call of a pass over one term, and the places of its other
/// arguments: numbers and tuples (switches, the memo key), foreign values (a counter, the
/// limits of its family) by the name of their type, and whether the first is the name it is
/// counted as (`memo`), else its own.
pub(crate) struct Subs<'a> {
    name: &'static str,
    named: bool,
    /// In order; no pass takes more than two (`poly_mba`).
    subs: [Option<Sub<'a>>; 2],
    /// In order; no pass takes more than two (`poly_mba`).
    nums: [usize; 2],
    /// No pass takes more than two (`semi_linear`).
    foreign: [(&'static str, usize); 2],
}

impl<'a> Subs<'a> {
    pub(crate) fn new(sig: &'static Sig, args: &'a [Pipe], lex: Option<&Rc<Lex>>, passes: &'a Compiled) -> Subs<'a> {
        let mut subs = [None, None];
        let fns = args.iter().enumerate().filter(|(i, _)| sig.param(*i).is_some_and(|p| p.ty.is_step()));
        for (s, (_, a)) in subs.iter_mut().zip(fns) {
            *s = Some(Sub::new(a, lex, passes));
        }
        let mut nums = [usize::MAX; 2];
        for (s, i) in nums.iter_mut().zip(sig.params.iter().enumerate().filter(|(_, p)| matches!(p.ty, Ty::Num | Ty::Tuple(_))).map(|(i, _)| i)) {
            *s = i;
        }
        let mut foreign = [("", usize::MAX); 2];
        let fs = sig.params.iter().enumerate().filter_map(|(i, p)| match &p.ty {
            Ty::Foreign(e) => Some((e.name(), i)),
            _ => None,
        });
        for (s, f) in foreign.iter_mut().zip(fs) {
            *s = f;
        }
        let named = sig.params.first().is_some_and(|p| p.ty == Ty::Text);
        Subs { name: sig.name.as_str(), named, subs, nums, foreign }
    }

    /// `new` for a call in the run `env`.
    pub(crate) fn of(sig: &'static Sig, args: &'a [Pipe], env: &Env<'a>) -> Subs<'a> {
        Subs::new(sig, args, Some(&env.lex.borrow()), env.passes)
    }
}

/// What a pass over one term is given: its function arguments and the values of the others,
/// by the place of its parameter.
pub(crate) struct Fns<'f, 'a> {
    subs: &'f Subs<'a>,
    vals: &'f [Value],
}

impl<'f, 'a> Fns<'f, 'a> {
    pub(crate) fn new(subs: &'f Subs<'a>, vals: &'f [Value]) -> Fns<'f, 'a> {
        Fns { subs, vals }
    }

    /// The name it is counted as.
    pub(crate) fn name(&self) -> &str {
        match self.subs.named {
            true => text_of(&self.vals[0]),
            false => self.subs.name,
        }
    }

    /// The function argument `i`, counted among the function parameters.
    pub(crate) fn sub(&self, i: usize) -> &Sub<'a> {
        self.subs.subs[i].as_ref().expect("a function argument")
    }

    /// The number and tuple argument `i`, counted among those parameters, 0 past the end.
    pub(crate) fn nums<const N: usize>(&self, i: usize) -> [u64; N] {
        match &self.vals[self.subs.nums[i]] {
            Value::Tuple(vs) => std::array::from_fn(|j| vs.get(j).map_or(0, num_of)),
            v => std::array::from_fn(|j| if j == 0 { num_of(v) } else { 0 }),
        }
    }

    /// `nums` of a number.
    pub(crate) fn num(&self, i: usize) -> u64 {
        num_of(&self.vals[self.subs.nums[i]])
    }

    /// The memo key, the first tuple argument (`mba.memo_key`).
    pub(crate) fn key(&self) -> Key {
        self.nums(0)
    }

    /// The foreign argument of the type `ty`.
    fn foreign(&self, ty: &str) -> &Value {
        let (_, i) = self.subs.foreign.iter().find(|(t, _)| *t == ty).expect("a foreign argument of the type");
        &self.vals[*i]
    }

    /// The counter argument.
    pub(crate) fn counter(&self) -> &Value {
        self.foreign(Counter::NAME)
    }

    /// The limits argument of the type `T`.
    pub(crate) fn lims<T: Foreign + Copy>(&self) -> T {
        lims_of(self.foreign(T::NAME))
    }
}

/// `f` given the functions `mba.pipe` defines by `names`, as a pass is given them.
#[cfg(test)]
pub(crate) fn with_fns<R>(names: &[&str], f: impl FnOnce(&[Sub]) -> R) -> R {
    let passes = &crate::passes::DEFAULT.0.compiled;
    let calls: Vec<Pipe> = names.iter().map(|n| crate::lang::defs::Call::bare(passes.defs.iter().find(|d| d.full() == format!("mba.{n}")).unwrap())).collect();
    let subs: Vec<Sub> = calls.iter().map(|c| Sub::new(c, None, passes)).collect();
    f(&subs)
}

/// The polish `args[0]` on each element, an element given back as the one of `set` it
/// equals (`kept`).
fn polish(args: &Args, _: &[Value], set: Value, env: &Env) -> Steps {
    let set = set.elems();
    if set.is_empty() {
        return Ok(Value::List(Vec::new()));
    }
    Ok(Value::List(cand::kept(set.iter().map(|c| polish_one(args, c, env).unwrap_or_else(|| c.clone())).collect(), set)))
}

/// The polish `args[0]` on `c` alone, as a run of its own (its list variables),
/// when it makes it smaller.
fn polish_one(args: &Args, c: &Value, env: &Env) -> Option<Value> {
    let f = Sub::of(&args[0], env);
    let run = Env::new(env.passes);
    let out = scoped(|| f.run_in(Value::List(vec![c.clone()]), &run));
    out.inspect_err(fail).ok()?.into_elems().into_iter().next().filter(|r| cand::of(r).size() < cand::of(c).size())
}

/// The pre-pass `f` on the egglog term `egg` of the type `ty`, as a run of its own: its main
/// rebuild and the others to union with it; `egg` itself when it gives none.
fn prepass_run(f: &Sub, egg: &str, ty: TermType) -> (String, Vec<String>) {
    let env = Env::new(f.passes);
    let out = scoped(|| f.run_in(Value::List(vec![Cand::new(egg, "input", ty)]), &env)).and_then(|out| failed().map_or(Ok(out), Err));
    let mut out = out.inspect_err(fail).map(Value::into_elems).unwrap_or_default().into_iter().map(|c| cand::of(&c).term().to_string());
    (out.next().unwrap_or_else(|| egg.to_string()), out.collect())
}

fn pre(e: &str) -> String {
    format!("pre/{}", stats::source_of(e).unwrap_or_else(|| "unlabeled".into()))
}

fn label(_: &Args, vs: &[Value], set: Value, _: &Env) -> Steps {
    if set.elems().is_empty() {
        return Ok(set);
    }
    let first = vs[1].elems().first().cloned();
    for c in set.elems().iter().map(cand::of).filter(|_| stats::on()) {
        if let Some(f) = first.as_ref().map(cand::of).filter(|f| f.origin != c.origin) {
            stats::add(&format!("pre/{}/differs", c.origin), 0.0);
            stats::add_n(&format!("pre/{}/gain", c.origin), f.size().saturating_sub(c.size()) as u64, 0.0);
        }
        stats::label(&show(c.tree()), c.origin);
    }
    if num_of(&vs[0]) != 0 {
        let all: Vec<String> = set.elems().iter().map(cand::of).map(|c| format!("{} {}", c.origin, c.size())).collect();
        eprintln!("prepass: candidates: {}", all.join(", "));
    }
    Ok(set)
}

fn pre_done(_: &Args, vs: &[Value], set: Value, _: &Env) -> Steps {
    let set = set.elems();
    if set.is_empty() {
        return Ok(Value::List(Vec::new()));
    }
    if num_of(&vs[0]) != 0 {
        let kept: Vec<String> = set.iter().map(cand::of).map(|c| format!("{} {}", c.origin, c.size())).collect();
        let input = vs[1].elems().first().map_or(0, |t| cand::of(t).size());
        eprintln!("prepass: input {input} chosen {}", kept.join(", then "));
    }
    Ok(Value::List(
        set.iter()
            .map(cand::of)
            .enumerate()
            .map(|(i, c)| {
                stats::add(&format!("pre/{}/{}", c.origin, if i == 0 { "main" } else { "kept" }), 0.0);
                Cand::new(&show(c.tree()), intern(&format!("pre/{}", c.origin)), c.ty)
            })
            .collect(),
    ))
}

fn prepass(args: &Args, main: &Value, env: &Env) -> Steps {
    let ty = cand::of(main).ty;
    let (alt, other) = prepass_run(&Sub::of(&args[0], env), cand::of(main).term(), ty);
    Ok(Value::List(cand::kept(std::iter::once(alt).chain(other).map(|e| Cand::new(&e, intern(&pre(&e)), ty)).collect(), std::slice::from_ref(main))))
}

fn take_minimal(lim: crate::lims::MinimalLims, set: Value) -> Steps {
    let set = set.elems();
    if set.is_empty() {
        return Ok(Value::List(Vec::new()));
    }
    let out = match proved_minimal(set, &lim) {
        Some(c) => {
            stats::add("round/minimal", 0.0);
            vec![c.clone()]
        }
        None => set.to_vec(),
    };
    Ok(Value::List(cand::kept(out, set)))
}

fn reprint(m: &Value) -> Steps {
    let main = cand::of(m);
    let out = crate::egglog_to_infix(main.term(), &|n| main.ty.norm(n));
    Ok(Value::List(cand::kept(vec![Cand::new(&crate::infix_to_egglog(&out, true), main.origin, main.ty)], std::slice::from_ref(m))))
}

fn settle(_: &Args, _: &[Value], set: Value, _: &Env) -> Steps {
    if let Some(r) = set.elems().first().map(cand::of) {
        stats::add(&format!("final/{}", r.origin), 0.0);
        stats::settle(r.tree(), r.ty.mask());
    }
    if crate::lang::eval::skips() > 0 {
        stats::add("time/cut", 0.0);
    }
    Ok(set)
}

/// The term `s` stands for, of the numeric type named `ty`: an egglog term as written, or an
/// infix expression read in egglog form.
fn parse_text(ty: &str, s: &str) -> Steps {
    let Some(ty) = TermType::named(ty) else { return Err(crate::lang::Error(format!("parse: no numeric type {ty}; the types are {}", TermType::NAMES.join(" ")))) };
    let s = s.trim();
    let egg = match crate::expr_convert::is_egglog(s) {
        true => crate::eval::check(s).map(|_| s.to_string()).map_err(|e| crate::lang::Error(format!("parse: {s:?}: {e}")))?,
        false => crate::expr_convert::parse_infix(s).map_err(|e| crate::lang::Error(format!("parse: {s:?}: {e}")))?,
    };
    Ok(Cand::new(&egg, "input", ty))
}

fn egglog(_: &Args, vs: &[Value], set: Value, env: &Env) -> Steps {
    let Some(main) = set.elems().first().map(cand::of) else { return Ok(set) };
    let name = format!("egglog/{}", text_of(&vs[0]));
    let Some(ty) = main.ty.name() else { return Err(crate::lang::Error(format!("{name}: no egglog program for terms of {} bits", main.ty.bits))) };
    let [iter_limit, match_limit, ban_length, trace] = [1, 2, 3, 4].map(|i| num_of(&vs[i]));
    if past_deadline(LAST_ROUND.with(|r| r.get()), env) {
        return Ok(set);
    }
    let mut roots: Vec<&str> = Vec::with_capacity(set.elems().len());
    for t in set.elems().iter().map(|c| cand::of(c).term()) {
        if !roots.contains(&t) {
            roots.push(t);
        }
    }
    let clock = std::time::Instant::now();
    let e = crate::egglog_round(&crate::egg_program(ty), &roots, &crate::schedule::current_command(iter_limit, match_limit, ban_length))?;
    LAST_ROUND.with(|r| r.set(clock.elapsed().as_secs_f64()));
    stats::add(&name, stats::since(clock));
    if trace != 0 {
        eprintln!("{name}: root {} extracted {}", main.size(), size_of(&e));
    }
    let origin = match stats::source_of(&e) {
        Some(src) => format!("pre/{src}"),
        None => name,
    };
    Ok(Value::List(cand::kept(vec![Cand::new(&e, intern(&origin), main.ty)], set.elems())))
}

/// The pass over one term `f` on the element `c`: an alternative's form (`alt`, its `used`
/// bit) with the pass's name as the origin, else a changed term with the origin of `c`;
/// `None` for no form or no change.
fn term_pass(name: &str, f: impl Fn(&Term, &Ctx) -> Option<Term>, alt: Option<u8>, c: &Value, ctx: &Ctx) -> Option<Value> {
    let t = cand::of(c).tree();
    match alt {
        Some(bit) => {
            let r = stats::try_pass(name, t, || f(t, ctx))?;
            ctx.mark_used(bit);
            Some(Cand::named(r, intern(name), cand::of(c).ty))
        }
        None => stats::pass(name, t, ctx.mask, || f(t, ctx)).filter(|r| r != t).map(|r| Cand::of(r, c)),
    }
}
