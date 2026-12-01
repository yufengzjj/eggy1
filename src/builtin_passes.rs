//! The built-in functions of the pipeline language that run the passes of the simplification:
//! the passes over one term, the pre-pass, egglog rounds, polish, the conditions on terms,
//! and the combinators that count stats or need a `linear_mba::Ctx`.

use crate::counter::{self, Counter};
use crate::{linear_mba, minimal, stats};
use crate::cand::{self, Cand, intern};
use crate::eval::{Op, Term, parse, show, size};
use crate::lang::ast::{Args, Feed, Fun, Holds, Pipe, Slot};
use crate::lang::builtins::{BUILTINS, Builtin, Impl};
use crate::lang::eval::{Env, In, Lex, Steps, Value, apply_arg, fail, failed, fed, past, reads, run_arg, scoped};
use crate::lang::types::{Sig, Ty};
use crate::lang::value::Foreign;
use crate::linear_mba::{Ctx, GIVEN, Key, TermPass};
use crate::lang::Compiled;
use crate::rust_vars::num_type;
use std::borrow::Cow;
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
    Some(Impl::native(move |args, c, env| {
        let fns = Fns::of(sig, args, env);
        let c = c.get();
        Ok(with_ctx(env, |w| term_pass(&fns.name, |t, w| f(t, w, &fns), None, c, w)).unwrap_or_else(|| c.clone()))
    }).reading())
}

/// The pass over one term `f`, an alternative setting the `used` bit `alt` where it is one: an
/// alternative gives none without a form, any other pass its input unchanged. An alternative
/// with a `used` bit takes its switch first (`linear_mba::switch`) and gives none where it is 0.
fn pass(sig: &'static Sig, f: TermPass, alt: Option<u8>) -> Impl {
    Impl::native(move |args, c, env| {
        let fns = Fns::of(sig, args, env);
        let c = c.get();
        let out = with_ctx(env, |w| match alt {
            Some(bit) if bit != 0 && linear_mba::switch(bit, fns.num(0, w)) == 0 => None,
            _ => term_pass(&fns.name, |t, w| f(t, w, &fns), alt, c, w),
        });
        Ok(out.unwrap_or_else(|| if alt.is_some() { Value::None } else { c.clone() }))
    })
    .reading()
}

/// A function of one term that gives a number.
fn term_num(f: impl Fn(&Args, &Cand, &Env) -> u64 + Send + Sync + 'static) -> Impl {
    Impl::num(move |a, t, env| f(a, cand::of(t), env))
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
        ("prepass", Impl::native(|a, t, env| prepass(a, t.get(), env))),
        ("egglog", Impl::owned(egglog)),
        ("take_minimal", Impl::native(|a, set, env| take_minimal(lims_arg(&a[0], env), set.value()))),
        ("polish", Impl::owned(polish)),
        ("reprint", Impl::native(|_, t, _| reprint(t.get()))),
        ("settle", Impl::owned(settle)),
        ("parse", Impl::native(|a, i, env| match a.first() {
            Some(t) => parse_text(&env.text_of(t, i.get())?),
            None => match i.get() {
                Value::Text(t) => parse_text(t),
                _ => unreachable!("parse takes a text"),
            },
        })),
        ("show", Impl::native(|_, t, _| Ok(Value::Text(cand::of(t.get()).show())))),
        ("new_counter", Impl::native(|_, n, _| Ok(counter::value(Counter::new(match n.get() { Value::Num(n) => *n, _ => unreachable!("new_counter takes a number") }))))),
        ("counter", Impl::native(|a, from, env| Ok(counter::value(Counter::within(env.value(&a[0], from.get()), counter::of(from.get())))))),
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
        ("minimal", Impl::num(|a, set, env| proved_minimal(set.elems(), &lims_arg(&a[0], env)).is_some() as u64)),
        ("mixed", term_num(|_, m, _| crate::mixed(m.tree()) as u64)),
        ("selects", term_num(|a, m, env| with_ctx(env, |w| linear_mba::selects(m.tree(), w, &lims_arg(&a[0], env))) as u64)),
        ("replaceable", term_num(|a, m, env| with_ctx(env, |c| crate::tfunc::replacement(m.tree(), c, &lims_arg(&a[0], env)).is_some()) as u64)),
        ("no_leaves", term_num(|_, m, env| with_ctx(env, |w| linear_mba::leaf_count(m.tree(), w) == 0) as u64)),
        ("wide", term_num(|a, m, env| with_ctx(env, |w| linear_mba::leaf_count(m.tree(), w) > lims_arg::<crate::lims::RegionLims>(&a[0], env).max_leaves) as u64).reading()),
        ("const_bitwise", term_num(|_, m, env| with_ctx(env, |w| linear_mba::const_bitwise(m.tree(), w)) as u64)),
    ]
});

/// How `Sub` runs a built-in function at once, by `Builtin::id`: the passes over one term that
/// are no alternatives, and the polish passes.
#[derive(Clone, Copy)]
enum Fast {
    Each(TermPass),
    Polish(fn(&Term, &Ctx, &Fns<'_>) -> Option<Term>),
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

/// The text argument `a` of a call written in the run `lex`: a string literal, a text
/// parameter's or text variable's value.
pub(crate) fn text_arg<'p>(a: &'p Pipe, lex: Option<&Rc<Lex>>) -> Cow<'p, str> {
    match a {
        Pipe::Text(t) => Cow::Borrowed(t),
        Pipe::Var(Slot::Local(n, _)) => match lex.and_then(|l| l.regs.borrow().get(n).cloned()) {
            Some(Value::Text(t)) => Cow::Owned(t),
            _ => Cow::Borrowed(""),
        },
        a => unreachable!("{a:?} is a text only a run gives"),
    }
}

/// `f` on the context of the run's innermost `scope`, or on a fresh one.
pub(crate) fn with_ctx<R>(env: &Env, f: impl FnOnce(&Ctx) -> R) -> R {
    match env.state::<Ctx>() {
        Some(c) => f(&c),
        None => f(&Ctx::typed(env.w, env.signed)),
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

/// The value of the foreign type `T` the argument `a` of a call in the run `env` gives, read
/// as `Fns` reads it.
fn lims_arg<T: Foreign + Copy>(a: &Pipe, env: &Env) -> T {
    let v = NumArg::new(a, false, Some(&env.lex.borrow()), env.passes).read();
    crate::lims::of(&v.unwrap_or_else(|| env.list_of(a, &Value::List(Vec::new())))).expect("a value of the type")
}

/// The first element of `set` proved minimal. Without a shift, division or mulhi in the
/// elements, only smaller terms without them need ruling out: no rule makes one.
pub(crate) fn proved_minimal<'v>(set: &'v [Value], lim: &crate::lims::MinimalLims) -> Option<&'v Value> {
    let t_only = !set.iter().any(|c| opaque(cand::of(c).tree()));
    let ty = crate::eval::NumType::from_name(num_type());
    set.iter().find(|c| {
        let t = cand::of(c).tree();
        minimal::is_tidy(t) && (ty.is_some_and(|ty| minimal::is_minimal(t, ty, lim)) || t_only && minimal::is_t_minimal(t, lim))
    })
}

thread_local! {
    /// Seconds the last egglog round took.
    static LAST_ROUND: Cell<f64> = const { Cell::new(0.0) };
}

/// Starts a program on this thread: no limit, no egglog round timed yet.
pub fn start() {
    crate::lang::vars::set(crate::rust_vars::DEADLINE, crate::lang::vars::INF);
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

fn scope(args: &Args, set: Value, env: &Env) -> Steps {
    let ctx = Rc::new(Ctx::typed(env.w, env.signed));
    let out = env.with_state(ctx.clone(), || scoped(|| run_arg(args, 0, set, env)));
    put_used(env, take_used(env) | ctx.swap_used(0));
    out
}

/// The `used` bits of the run's innermost scope set since the last call, which clears them.
fn take_used(env: &Env) -> u8 {
    with_ctx(env, |c| c.swap_used(0))
}

fn put_used(env: &Env, bits: u8) {
    with_ctx(env, |c| c.swap_used(bits));
}

/// `(p's list, the bits of clustered (1) and wide_blocks (2) whose forms a pass kept while p ran)`.
fn used(args: &Args, set: Value, env: &Env) -> Result<Value, crate::lang::Error> {
    let outer = take_used(env);
    let out = run_arg(args, 0, set, env);
    let bits = take_used(env);
    put_used(env, outer | bits);
    Ok(Value::Tuple(Rc::from([out?.into_list(), Value::Num((bits & !GIVEN) as u64)])))
}

fn tag(args: &Args, set: Value, env: &Env) -> Steps {
    let name = &env.text_of(&args[0], &set)?;
    let clock = std::time::Instant::now();
    let before = set.elems().first().cloned();
    let mut out = run_arg(args, 1, set, env)?.into_elems();
    stats::add(&format!("{name}/run"), stats::since(clock));
    if let Some(o) = out.first_mut().filter(|m| !before.as_ref().is_some_and(|b| b.same(m))) {
        let m = cand::of(o);
        stats::add(&format!("{name}/won"), 0.0);
        stats::add(&format!("{name}/won/{}", m.origin), 0.0);
        if let Some(b) = before.as_ref().map(cand::of).filter(|b| m.size() < b.size()) {
            if env.trace {
                eprintln!("{name}: {} -> {}", b.size(), m.size());
            }
            stats::produced(name, m.tree(), b.size() - m.size());
        }
        *o = m.with_origin(intern(name));
    }
    Ok(Value::List(out))
}

fn origin(args: &Args, set: Value, env: &Env) -> Steps {
    let name = intern(&env.text_of(&args[0], &set)?);
    let clock = std::time::Instant::now();
    let out = run_arg(args, 1, set, env)?;
    stats::add(&format!("pre/{name}/made"), stats::since(clock));
    Ok(Value::List(out.elems().iter().map(|c| cand::of(c).with_origin(name)).collect()))
}

fn regions(args: &Args, set: Value, env: &Env) -> Steps {
    let (sub, p) = (Sub::of(&args[0], env), &args[1]);
    let w = with_ctx(env, |c| c.narrow(c.w));
    let set = set.into_elems();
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
            stats::won_among(name, &sizes, input, &r);
        }
        out.push(Cand::of(r, &c));
    }
    Ok(Value::List(out))
}

fn again(args: &Args, set: Value, env: &Env) -> Steps {
    let sub = Sub::of(&args[0], env);
    let mut out = run_arg(args, 1, set.clone(), env)?.into_elems();
    if let (Some(m), Some(t)) = (out.first_mut(), set.elems().first()) {
        if let Some(r) = with_ctx(env, |w| linear_mba::again(cand::of(t).tree(), cand::of(m).tree(), w, &sub)) {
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
        stats::won_among(winner, &sizes, input, kept.tree());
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

fn best(args: &Args, set: Value, env: &Env) -> Steps {
    let k = env.times(&args[0], &set);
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

fn retry(args: &Args, set: Value, env: &Env) -> Steps {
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
    /// The function arguments of a `Body::Def` that is one pass over one term, made on first
    /// use: they are the same at every call.
    fns: std::cell::OnceCell<Box<Fns<'a>>>,
    /// How the call of a function without parameters is fed the list, which runs its body.
    feed: Feed,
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
}

impl<'a> Sub<'a> {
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
                        return Sub { id: None, passes, body: Body::Partial(c), lex: None, fns: Default::default(), feed: Feed::Whole };
                    }
                    (Arc::as_ptr(&c.body) as u64, (*c.body).clone(), Some(c.lex.clone()))
                }
                Pipe::Apply(a) => {
                    let c = crate::lang::eval::partial_closure(a, lex.as_ref().expect("a call written in a run"));
                    return Sub { id: None, passes, body: Body::Partial(c), lex: None, fns: Default::default(), feed: Feed::Whole };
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
                    return Sub { id, passes, body, lex: None, fns: Default::default(), feed: args.cell.feed() };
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
        Sub { id, passes, body: Body::Term(p, None), lex, fns: Default::default(), feed: Feed::Whole }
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
        crate::lang::eval::deeper(|| self.name(), || Ok(self.on_once(t, w))).unwrap_or_else(|e| {
            fail(&e);
            None
        })
    }

    fn on_once(&self, t: &Term, w: &Ctx) -> Option<Term> {
        if let Pipe::App(Fun::Builtin(b), args) = self.body.pipe()
            && let Some(fast) = FAST[b.id]
        {
            let run = |fns: &Fns| match fast {
                Fast::Each(f) => f(t, w, fns).unwrap_or_else(|| t.clone()),
                Fast::Polish(f) => f(t, w, fns).unwrap_or_else(|| t.clone()),
            };
            let r = match &self.body {
                &Body::Def(_, body) => match body {
                    Pipe::App(Fun::Builtin(b), args) => run(self.fns.get_or_init(|| Box::new(Fns::new(b.sig, args, None, self.passes)))),
                    _ => unreachable!(),
                },
                Body::Term(..) | Body::Partial(_) => run(&Fns::new(b.sig, args, self.lex.as_ref(), self.passes)),
            };
            return Some(r);
        }
        let env = Env::with(self.passes, w.w, w.signed, false);
        let input = Cand::named(t.clone(), "input");
        let out = env.with_state(Rc::new(w.narrow(w.w)), || scoped(|| self.run_body(Value::List(vec![input]), &env)));
        Some(cand::into_tree(out.inspect_err(fail).ok()?.into_elems().into_iter().next()?))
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

/// The function arguments of a call of a pass over one term, its number and tuple arguments
/// (switches, the memo key), its foreign ones (a counter, the limits of its family) by the
/// name of their type, and the name it is counted as: its name argument where its first
/// parameter is a name (`memo`), else its own.
pub(crate) struct Fns<'a> {
    pub(crate) name: Cow<'a, str>,
    /// In order; no pass takes more than two (`poly_mba`).
    subs: [Option<Sub<'a>>; 2],
    /// In order; no pass takes more than two (`poly_mba`).
    nums: [Option<NumArg<'a>>; 2],
    /// No pass takes more than two (`semi_linear`).
    foreign: [Option<(&'static str, NumArg<'a>)>; 2],
}

/// How a pass reads a number, tuple or foreign argument at each use: a `Sub` that runs a pass
/// at once has no run to evaluate it in, and the variables it reads change between uses.
enum NumArg<'a> {
    /// A global variable or a tuple of them, written so or as the body of a function without
    /// parameters.
    Vars(&'a Pipe),
    /// The value the call evaluated it to.
    Fixed(Value),
    /// A call of the constructor of a foreign type of the library (`lims::maker`) on arguments
    /// of these kinds, written so or as the body of a function without parameters.
    Made(fn(&mut dyn Iterator<Item = Value>) -> Value, Vec<NumArg<'a>>),
    /// Any other argument, evaluated in the run it is written in; whether it is a tuple.
    Other(&'a Pipe, Option<Rc<Lex>>, &'a Compiled, bool),
}

impl<'a> NumArg<'a> {
    fn new(a: &'a Pipe, tuple: bool, lex: Option<&Rc<Lex>>, passes: &'a Compiled) -> NumArg<'a> {
        let body = match a {
            Pipe::App(Fun::Def(c), args) if args.is_empty() && c.def.late() && c.def.params.is_empty() => &*c.latest_def(&passes.defs).pipeline,
            Pipe::App(Fun::Def(c), args) if args.is_empty() && c.def.params.is_empty() && let Some(d) = c.direct(args) => &**d,
            a => a,
        };
        let global = |q: &Pipe| matches!(q, Pipe::Var(Slot::Global(_)));
        let (call, last) = match body {
            Pipe::Seq(ps) if let [last, call] = &ps[..] => (call, Some(last)),
            call => (call, None),
        };
        if let Pipe::App(Fun::Builtin(b), args) = call
            && let Some(make) = crate::lims::maker(&b.sig.name)
            && args.len() + last.is_some() as usize == b.sig.params.len() + 1
        {
            let args: Vec<NumArg> = args.iter().chain(last).map(|q| NumArg::new(q, false, lex, passes)).collect();
            if args.iter().all(|q| matches!(q, NumArg::Vars(Pipe::Var(_)) | NumArg::Made(..))) {
                return NumArg::Made(make, args);
            }
        }
        match body {
            Pipe::Num(n) => NumArg::Fixed(Value::Num(*n)),
            Pipe::Var(Slot::Given(k)) if let Some(v) = lex.and_then(|l| l.given.get(*k).cloned().flatten()) => NumArg::Fixed(v),
            Pipe::Tuple(ps) if ps.iter().all(|(q, _)| global(q)) => NumArg::Vars(body),
            q if global(q) => NumArg::Vars(body),
            _ => NumArg::Other(a, lex.cloned(), passes, tuple),
        }
    }

    /// Its value now where that needs no run, a foreign value; `None` for `Other`.
    fn read(&self) -> Option<Value> {
        match self {
            NumArg::Vars(Pipe::Var(Slot::Global(i))) => Some(crate::lang::vars::value(*i)),
            NumArg::Vars(_) => unreachable!("a foreign value is no tuple"),
            NumArg::Fixed(v) => Some(v.clone()),
            NumArg::Made(make, args) => Some(make(&mut args.iter().map(|q| q.read().expect("a global variable or a made value")))),
            NumArg::Other(..) => None,
        }
    }

    /// Its value now, a foreign value; `None` where evaluating it failed.
    fn value(&self, w: &Ctx) -> Option<Value> {
        match self {
            NumArg::Other(a, lex, passes, _) => {
                let env = Env::with(passes, w.w, w.signed, false);
                if let Some(l) = lex {
                    env.lex.replace(l.clone());
                }
                apply_arg(a, Value::List(Vec::new()), &env).inspect_err(fail).ok()
            }
            q => q.read(),
        }
    }

    /// Its numbers now, 0 past the end.
    fn values<const N: usize>(&self, w: &Ctx) -> [u64; N] {
        let global = |q: &Pipe| match q {
            Pipe::Var(Slot::Global(i)) => crate::lang::vars::get(*i),
            _ => 0,
        };
        match self {
            NumArg::Vars(Pipe::Tuple(ps)) => std::array::from_fn(|i| ps.get(i).map_or(0, |(q, _)| global(q))),
            NumArg::Vars(q) => std::array::from_fn(|i| if i == 0 { global(q) } else { 0 }),
            NumArg::Fixed(Value::Tuple(vs)) => std::array::from_fn(|i| match vs.get(i) {
                Some(Value::Num(n)) => *n,
                _ => 0,
            }),
            NumArg::Fixed(Value::Num(n)) => std::array::from_fn(|i| if i == 0 { *n } else { 0 }),
            NumArg::Fixed(_) | NumArg::Made(..) => [0; N],
            NumArg::Other(a, lex, passes, tuple) => {
                let env = Env::with(passes, w.w, w.signed, false);
                if let Some(l) = lex {
                    env.lex.replace(l.clone());
                }
                let none = Value::List(Vec::new());
                let vs: Vec<u64> = match tuple {
                    true => env.tuple(a, &none).inspect_err(fail).unwrap_or_default().iter().map(|v| if let Value::Num(n) = v { *n } else { 0 }).collect(),
                    false => vec![env.value(a, &none)],
                };
                std::array::from_fn(|i| vs.get(i).copied().unwrap_or(0))
            }
        }
    }
}

impl<'a> Fns<'a> {
    pub(crate) fn new(sig: &'static Sig, args: &'a [Pipe], lex: Option<&Rc<Lex>>, passes: &'a Compiled) -> Fns<'a> {
        let name = match (sig.params.first(), args.first()) {
            (Some(p), Some(a)) if p.ty == Ty::Text => text_arg(a, lex),
            _ => Cow::Borrowed(sig.name.as_str()),
        };
        Fns::named(sig, args, lex, passes, name)
    }

    fn named(sig: &Sig, args: &'a [Pipe], lex: Option<&Rc<Lex>>, passes: &'a Compiled, name: Cow<'a, str>) -> Fns<'a> {
        let mut subs = [None, None];
        let fns = args.iter().enumerate().filter(|(i, _)| sig.param(*i).is_some_and(|p| p.ty.is_step()));
        for (s, (_, a)) in subs.iter_mut().zip(fns) {
            *s = Some(Sub::new(a, lex, passes));
        }
        let mut nums = [None, None];
        let ns = args.iter().enumerate().filter_map(|(i, a)| sig.param(i).filter(|p| matches!(p.ty, Ty::Num | Ty::Tuple(_))).map(|p| (a, matches!(p.ty, Ty::Tuple(_)))));
        for (s, (a, tuple)) in nums.iter_mut().zip(ns) {
            *s = Some(NumArg::new(a, tuple, lex, passes));
        }
        let mut foreign = [None, None];
        let fs = args.iter().enumerate().take(sig.params.len()).filter_map(|(i, a)| match sig.param(i).map(|p| &p.ty) {
            Some(Ty::Foreign(e)) => Some((e.name(), a)),
            _ => None,
        });
        for (s, (ty, a)) in foreign.iter_mut().zip(fs) {
            *s = Some((ty, NumArg::new(a, false, lex, passes)));
        }
        Fns { name, subs, nums, foreign }
    }

    /// `new` for a call in the run `env`.
    pub(crate) fn of(sig: &'static Sig, args: &'a [Pipe], env: &Env<'a>) -> Fns<'a> {
        let name = match (sig.params.first(), args.first()) {
            (Some(p), Some(Pipe::Text(t))) if p.ty == Ty::Text => Cow::Borrowed(t.as_str()),
            (Some(p), Some(a)) if p.ty == Ty::Text => Cow::Owned(env.text_of(a, &Value::List(Vec::new())).unwrap_or_else(|e| {
                crate::lang::eval::fail(&e);
                String::new()
            })),
            _ => Cow::Borrowed(sig.name.as_str()),
        };
        Fns::named(sig, args, Some(&env.lex.borrow()), env.passes, name)
    }

    /// The function argument `i`, counted among the function parameters.
    pub(crate) fn sub(&self, i: usize) -> &Sub<'a> {
        self.subs[i].as_ref().expect("a function argument")
    }

    /// The number and tuple argument `i`, counted among those parameters, now.
    pub(crate) fn nums<const N: usize>(&self, i: usize, w: &Ctx) -> [u64; N] {
        self.nums[i].as_ref().expect("a number or tuple argument").values(w)
    }

    /// `nums` of a number.
    pub(crate) fn num(&self, i: usize, w: &Ctx) -> u64 {
        self.nums::<1>(i, w)[0]
    }

    /// The memo key, the first tuple argument (`mba.memo_key`), now.
    pub(crate) fn key(&self, w: &Ctx) -> Key {
        self.nums(0, w)
    }

    /// The foreign argument of the type `ty` now.
    fn foreign(&self, ty: &str, w: &Ctx) -> Option<Value> {
        self.foreign.iter().flatten().find(|(t, _)| *t == ty).expect("a foreign argument of the type").1.value(w)
    }

    /// The counter argument now; an empty one where evaluating it failed.
    pub(crate) fn counter(&self, w: &Ctx) -> Value {
        self.foreign(Counter::NAME, w).unwrap_or_else(|| counter::value(Counter::new(0)))
    }

    /// The limits argument of the type `T` now; `None` where evaluating it failed.
    pub(crate) fn lims<T: Foreign + Copy>(&self, w: &Ctx) -> Option<T> {
        crate::lims::of(&self.foreign(T::NAME, w)?)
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
fn polish(args: &Args, set: Value, env: &Env) -> Steps {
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
    let run = Env::with(env.passes, env.w, env.signed, env.trace);
    let out = scoped(|| f.run_in(Value::List(vec![c.clone()]), &run));
    out.inspect_err(fail).ok()?.into_elems().into_iter().next().filter(|r| cand::of(r).size() < cand::of(c).size())
}

/// The pre-pass `f` on the egglog term `egg` at width `w` (`signed` as in `Ctx`), as a run of
/// its own: its main rebuild and the others to union with it, the terms to stderr when
/// `trace` is set; `egg` itself when it gives none.
fn prepass_run(f: &Sub, egg: &str, w: u32, signed: Option<bool>, trace: bool) -> (String, Vec<String>) {
    let env = Env::with(f.passes, w, signed, trace);
    let out = scoped(|| f.run_in(Value::List(vec![Cand::new(egg, "input")]), &env)).and_then(|out| failed().map_or(Ok(out), Err));
    let mut out = out.inspect_err(fail).map(Value::into_elems).unwrap_or_default().into_iter().map(|c| cand::of(&c).term().to_string());
    (out.next().unwrap_or_else(|| egg.to_string()), out.collect())
}

fn pre(e: &str) -> String {
    format!("pre/{}", stats::source_of(e).unwrap_or_else(|| "unlabeled".into()))
}

fn label(args: &Args, set: Value, env: &Env) -> Steps {
    if set.elems().is_empty() {
        return Ok(set);
    }
    let first = env.list_of(&args[0], &set).elems().first().cloned();
    for c in set.elems().iter().map(cand::of).filter(|_| stats::on()) {
        if let Some(f) = first.as_ref().map(cand::of).filter(|f| f.origin != c.origin) {
            stats::add(&format!("pre/{}/differs", c.origin), 0.0);
            stats::add_n(&format!("pre/{}/gain", c.origin), f.size().saturating_sub(c.size()) as u64, 0.0);
        }
        stats::label(&show(c.tree()), c.origin);
    }
    if env.trace {
        let all: Vec<String> = set.elems().iter().map(cand::of).map(|c| format!("{} {}", c.origin, c.size())).collect();
        eprintln!("prepass: candidates: {}", all.join(", "));
    }
    Ok(set)
}

fn pre_done(args: &Args, set: Value, env: &Env) -> Steps {
    let t0 = env.trace.then(|| env.list_of(&args[0], &set));
    let set = set.elems();
    if set.is_empty() {
        return Ok(Value::List(Vec::new()));
    }
    if env.trace {
        let kept: Vec<String> = set.iter().map(cand::of).map(|c| format!("{} {}", c.origin, c.size())).collect();
        let input = t0.as_ref().and_then(|t| t.elems().first()).map_or(0, |t| cand::of(t).size());
        eprintln!("prepass: input {input} chosen {}", kept.join(", then "));
    }
    Ok(Value::List(
        set.iter()
            .map(cand::of)
            .enumerate()
            .map(|(i, c)| {
                stats::add(&format!("pre/{}/{}", c.origin, if i == 0 { "main" } else { "kept" }), 0.0);
                Cand::new(&show(c.tree()), intern(&format!("pre/{}", c.origin)))
            })
            .collect(),
    ))
}

fn prepass(args: &Args, main: &Value, env: &Env) -> Steps {
    let (alt, other) = prepass_run(&Sub::of(&args[0], env), cand::of(main).term(), env.w, env.signed, env.trace);
    Ok(Value::List(cand::kept(std::iter::once(alt).chain(other).map(|e| Cand::new(&e, intern(&pre(&e)))).collect(), std::slice::from_ref(main))))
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
    let out = crate::egglog_to_infix(main.term(), &|n| crate::norm_const(n, num_type()));
    Ok(Value::List(cand::kept(vec![Cand::new(&crate::infix_to_egglog(&out, true), main.origin)], std::slice::from_ref(m))))
}

fn settle(_: &Args, set: Value, _: &Env) -> Steps {
    if let Some(r) = set.elems().first().map(cand::of) {
        stats::add(&format!("final/{}", r.origin), 0.0);
        stats::settle(r.tree());
    }
    if crate::lang::eval::skips() > 0 {
        stats::add("time/cut", 0.0);
    }
    Ok(set)
}

/// The term `s` stands for: an egglog term as written, or an infix expression read in egglog
/// form.
fn parse_text(s: &str) -> Steps {
    let s = s.trim();
    let egg = match crate::expr_convert::is_egglog(s) {
        true => crate::eval::check(s).map(|_| s.to_string()).map_err(|e| crate::lang::Error(format!("parse: {s:?}: {e}")))?,
        false => crate::expr_convert::parse_infix(s).map_err(|e| crate::lang::Error(format!("parse: {s:?}: {e}")))?,
    };
    Ok(Cand::new(&egg, "input"))
}

fn egglog(args: &Args, set: Value, env: &Env) -> Steps {
    let Some(main) = set.elems().first().map(cand::of) else { return Ok(set) };
    let name = match args.first() {
        Some(l) => format!("egglog/{}", env.text_of(l, &set)?),
        None => "egglog".to_string(),
    };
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
    let e = crate::egglog_round(&crate::egg_program(num_type()), &roots)?;
    LAST_ROUND.with(|r| r.set(clock.elapsed().as_secs_f64()));
    stats::add(&name, stats::since(clock));
    if env.trace {
        eprintln!("{name}: root {} extracted {}", main.size(), size_of(&e));
    }
    let origin = match stats::source_of(&e) {
        Some(src) => format!("pre/{src}"),
        None => name,
    };
    Ok(Value::List(cand::kept(vec![Cand::new(&e, intern(&origin))], set.elems())))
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
            Some(Cand::named(r, intern(name)))
        }
        None => stats::pass(name, t, || f(t, ctx)).filter(|r| r != t).map(|r| Cand::of(r, c)),
    }
}
