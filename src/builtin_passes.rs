//! The built-in functions of the pipeline language that run the passes of the simplification:
//! the passes over one term, the pre-pass, egglog rounds, polish, the conditions on terms,
//! and the combinators that count stats or need a `linear_mba::Ctx`.

use crate::counter::Counter;
use crate::{linear_mba, minimal, stats};
use crate::cand::{self, Cand, TermType, intern};
use crate::eval::{Op, Term, parse, show, size};
use pipe_lang::{Builtin, Call, Error, Foreign, Fun, Global, Library, NativeFn, Start};
use pipe_lang::{Rep, RepRef, Ret, Sig, Value, clock_ns};
use pipe_lang::native;
use crate::lims::{LowbitsLims, MinimalLims, RegionLims, TfuncLims};
use crate::linear_mba::{Ctx, GIVEN, Key, TermPass};
use std::cell::Cell;
use std::rc::Rc;
use std::sync::LazyLock;

/// The sources `term.pipe` and `mba.pipe`, the Rust code of their built-in functions, the Rust
/// types of their foreign types and what a program start means to them; those that check the
/// time limit themselves (`TIMED`, the passes over one term, the polish passes) wrapped by
/// `timed_impl`. Every program opens `term`; `(import "mba")` reads `mba`.
pub fn library() -> Library {
    let mut l = Library::new("mba");
    l.source("term", include_str!("term.pipe"), "the host's element type");
    l.source("mba", include_str!("mba.pipe"), "the library of the simplification");
    l.opens("term");
    l.foreign::<Cand>("eggy1::cand::Cand").foreign::<Counter>("eggy1::counter::Counter");
    crate::lims::register(&mut l);
    own(&mut l);
    for (name, f) in linear_mba::TERM_PASSES {
        let alt = linear_mba::ALTERNATIVES.iter().find(|(a, _)| a == name);
        let alt = alt.map_or(0, |(_, bit)| *bit);
        l.define(&format!("mba.{name}"), move |sig| {
            pass(sig, *f, sig.result.opt_of().map(|_| alt))
        });
    }
    for (name, f) in linear_mba::POLISH {
        l.define(&format!("mba.polish_{name}"), move |sig| polish_pass(sig, f));
    }
    let show = NativeFn::new(|_, x| match x.get() {
        Value::Obj(o) => Ok(Value::Str(o.show().into())),
        _ => unreachable!("a foreign value"),
    });
    l.native("term.(show term).show", show.clone());
    l.native("mba.(show counter).show", show.clone());
    for name in crate::lims::NAMES {
        l.native(&format!("mba.(show {name}).show"), show.clone());
    }
    l.around(|sig, f| match timed(sig) {
        true => timed_impl(sig, f),
        false => f,
    });
    l.on_start(start);
    l
}

/// Whether `sig` gives its last parameter back past the time limit (`timed_impl`).
fn timed(sig: &Sig) -> bool {
    let name = sig.name.as_str();
    let polish = |n: &str| linear_mba::POLISH.iter().any(|(p, _)| *p == n);
    TIMED.contains(&name)
        || linear_mba::TERM_PASSES.iter().any(|(n, _)| *n == name)
        || name.strip_prefix("polish_").is_some_and(polish)
}

/// The built-ins of `own` that give their last parameter back once the clock is past the time
/// limit, as every pass over one term and every polish pass does.
const TIMED: [&str; 12] = ["best", "retry", "scope", "regions", "again", "tag", "origin", "prepass", "egglog", "take_minimal", "polish", "reprint"];

/// `f`, which past the time limit gives its last parameter as the value of `sig`'s result: as it
/// is, its `some`, or the list of it.
fn timed_impl(sig: &'static Sig, f: NativeFn) -> NativeFn {
    assert!(!sig.pure, "{}: a timed built-in reads the clock, so it is not @pure", sig.name);
    let last = &sig.last.as_ref().unwrap_or_else(|| panic!("{}: a timed built-in takes a last parameter", sig.name)).ty;
    let give: fn(Value) -> Value = match &sig.result {
        r if r == last => |x| x,
        r if r.opt_of() == Some(last) => Value::some,
        r if r.elem() == Some(last) => |x| Value::Seq(vec![x]),
        r => panic!("{}: a timed built-in gives its last parameter as {r}, which it takes as {last}", sig.name),
    };
    NativeFn::new(move |c, x| match past_deadline(0.0) {
        true => Ok(give(x.value())),
        false => f.call(c, x),
    })
}

/// The polish pass `f` declared `sig`.
fn polish_pass(sig: &'static Sig, f: TermPass) -> NativeFn {
    let layout = Layout::of(sig);
    NativeFn::new(move |call, c| {
        let funs = fun_args(call, sig);
        let subs = Subs::new(&layout, funs.iter().flatten());
        let fns = Fns::new(&subs, call.values());
        let c = c.get();
        let out = with_ctx(call, Cand::from_ref(c), |w| {
            term_pass(fns.name(), |t, w| f(t, w, &fns), None, c, w)
        });
        Ok(out.unwrap_or_else(|| c.clone()))
    })
}

/// The pass over one term `f`, an alternative setting the `used` bit `alt` where it is one: an
/// alternative gives none without a form, any other pass the term it is given unchanged. An
/// alternative with a `used` bit takes its switch first (`linear_mba::switch`) and gives none where
/// it is 0.
fn pass(sig: &'static Sig, f: TermPass, alt: Option<u8>) -> NativeFn {
    let layout = Layout::of(sig);
    NativeFn::new(move |call, c| {
        let funs = fun_args(call, sig);
        let subs = Subs::new(&layout, funs.iter().flatten());
        let fns = Fns::new(&subs, call.values());
        let c = c.get();
        let out = with_ctx(call, Cand::from_ref(c), |w| match alt {
            Some(bit) if bit != 0 && linear_mba::switch(bit, fns.num(0)) == 0 => None,
            _ => term_pass(fns.name(), |t, w| f(t, w, &fns), alt, c, w),
        });
        match alt {
            Some(_) => out.ret(),
            None => Ok(out.unwrap_or_else(|| c.clone())),
        }
    })
}

/// Registers the built-in functions the simplification implements other than the passes over
/// one term, the polish passes and the limits.
fn own(l: &mut Library) {
    l.native("mba.scope", NativeFn::owned(scope));
    l.native("mba.best", NativeFn::owned(best));
    l.native("mba.retry", NativeFn::owned(retry));
    l.native("mba.used", NativeFn::owned(used));
    l.native("mba.regions", NativeFn::owned(regions));
    l.native("mba.again", NativeFn::owned(again));
    l.native("mba.tag", NativeFn::owned(tag));
    l.native("mba.origin", NativeFn::owned(origin));
    l.native("mba.label", NativeFn::owned(label));
    l.native("mba.prepass", NativeFn::new(|c, t| prepass(c, t.get())));
    l.func("mba.egglog", native!(egglog));
    l.func("mba.take_minimal", native!(take_minimal));
    l.native("mba.polish", NativeFn::owned(polish));
    l.func("mba.reprint", native!(reprint));
    l.native("mba.settle", NativeFn::owned(settle));
    l.native("mba.skip", NativeFn::new(|_, x| {
        skipped();
        Ok(x.value())
    }));
    l.func("term.parse", native!(parse_text));
    l.native("term.(eq term).==", NativeFn::new(|c, y| {
        Ok(Value::Word(c.value(0).same(y.get()) as u64))
    }));
    l.func("mba.new_counter", native!(Counter::new));
    l.func("mba.counter", native!(Counter::within));
    l.func("mba.left", native!(Counter::left));
    l.func("mba.pre_done", native!(pre_done));
    l.func("term.size", native!(Cand::size));
    l.func("term.vars", native!(vars));
    l.func("term.depth", native!(depth));
    l.func("term.mul", native!(mul));
    l.func("term.bitconst", native!(bitconst));
    l.func("term.arith_in_bit", native!(arith_in_bit));
    l.func("term.shift", native!(shift));
    l.func("term.div", native!(div));
    l.func("mba.opaque", native!(opaque_term));
    l.func("mba.minimal", native!(minimal));
    l.func("mba.mixed", native!(mixed));
    l.native("mba.selects", NativeFn::of_call(selects));
    l.native("mba.replaceable", NativeFn::of_call(replaceable));
    l.native("mba.no_leaves", NativeFn::of_call(no_leaves));
    l.native("mba.wide", NativeFn::of_call(wide));
    l.native("mba.const_bitwise", NativeFn::of_call(const_bitwise));
}

fn vars(t: &Cand) -> usize {
    stats::shape(t.tree()).vars
}

fn depth(t: &Cand) -> usize {
    stats::shape(t.tree()).depth
}

fn mul(t: &Cand) -> usize {
    stats::shape(t.tree()).mul
}

fn bitconst(t: &Cand) -> usize {
    stats::shape(t.tree()).bitconst
}

fn arith_in_bit(t: &Cand) -> usize {
    stats::shape(t.tree()).arith_in_bit
}

fn shift(t: &Cand) -> usize {
    stats::shape(t.tree()).shift
}

fn div(t: &Cand) -> usize {
    stats::shape(t.tree()).div
}

fn opaque_term(t: &Cand) -> bool {
    opaque(t.tree())
}

fn minimal(lim: &MinimalLims, set: &[Value]) -> bool {
    proved_minimal(set, lim).is_some()
}

fn mixed(t: &Cand) -> bool {
    crate::mixed(t.tree())
}

fn selects(c: &Call, lim: &LowbitsLims, t: &Cand) -> bool {
    with_ctx(c, t, |w| linear_mba::selects(t.tree(), w, lim))
}

fn replaceable(c: &Call, lim: &TfuncLims, t: &Cand) -> bool {
    with_ctx(c, t, |c| crate::tfunc::replacement(t.tree(), c, lim).is_some())
}

fn no_leaves(c: &Call, t: &Cand) -> bool {
    with_ctx(c, t, |w| linear_mba::leaf_count(t.tree(), w) == 0)
}

fn wide(c: &Call, lim: &RegionLims, t: &Cand) -> bool {
    with_ctx(c, t, |w| linear_mba::leaf_count(t.tree(), w) > lim.max_leaves)
}

fn const_bitwise(c: &Call, t: &Cand) -> bool {
    with_ctx(c, t, |w| linear_mba::const_bitwise(t.tree(), w))
}

/// How `Sub` runs a built-in function at once, by `Builtin::id`: the passes over one term that
/// are no alternatives, and the polish passes.
#[derive(Clone, Copy)]
enum Fast {
    Each(TermPass),
    Polish(fn(&Term, &Ctx, &Fns<'_, '_>) -> Option<Term>),
}

static FAST: LazyLock<Vec<Option<(Fast, Layout)>>> = LazyLock::new(|| {
    let fast = |b: &Builtin| {
        if b.module != "mba" {
            return None;
        }
        let pass = linear_mba::TERM_PASSES.iter().find(|(n, _)| *n == b.name).filter(|_| !b.sig.result.opt_of().is_some());
        match pass {
            Some((_, f)) => Some(Fast::Each(*f)),
            None => linear_mba::POLISH.iter().find(|(n, _)| b.name.strip_prefix("polish_") == Some(n)).map(|(_, f)| Fast::Polish(*f)),
        }
    };
    let all = pipe_lang::installed().builtins();
    all.iter().map(|b| fast(b).map(|f| (f, Layout::of(b.sig)))).collect()
});

/// The input features of `stats::shape` that conditions compare (`mul >= 4`).
pub const FEATURES: [&str; 8] = ["size", "vars", "depth", "mul", "bitconst", "arith_in_bit", "shift", "div"];

/// `f` on the context of the run's innermost `scope`, or on a fresh one of the type of `t`.
pub(crate) fn with_ctx<R>(call: &Call, t: &Cand, f: impl FnOnce(&Ctx) -> R) -> R {
    match call.state::<Ctx>() {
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

/// The first element of `set` proved minimal. Without a shift, division or mulhi in the
/// elements, only smaller terms without them need ruling out: no rule makes one.
pub(crate) fn proved_minimal<'v>(set: &'v [Value], lim: &crate::lims::MinimalLims) -> Option<&'v Value> {
    let t_only = !set.iter().any(|c| opaque(Cand::from_ref(c).tree()));
    let ty = set.first().and_then(|c| Cand::from_ref(c).ty.num_type());
    set.iter().find(|c| {
        let t = Cand::from_ref(c).tree();
        minimal::is_tidy(t) && (ty.is_some_and(|ty| minimal::is_minimal(t, ty, lim)) || t_only && minimal::is_t_minimal(t, lim))
    })
}

thread_local! {
    /// Seconds the last egglog round took.
    static LAST_ROUND: Cell<f64> = const { Cell::new(0.0) };
    /// The steps skipped past the time limit since the program started.
    static SKIPS: Cell<u64> = const { Cell::new(0) };
    /// `TIME_LIMIT` where the program defines it.
    static TIME_LIMIT_AT: Cell<Option<Global>> = const { Cell::new(None) };
}

/// The full name of the variable that holds the time limit, in ms of `clock`.
pub const TIME_LIMIT: &str = "mba.time_limit";

/// Starts a program on this thread: no egglog round timed yet, no step skipped.
fn start(s: &Start) {
    LAST_ROUND.with(|r| r.set(0.0));
    SKIPS.with(|s| s.set(0));
    TIME_LIMIT_AT.with(|t| t.set(s.global(TIME_LIMIT)));
}

/// Whether work taking `secs` more would end past the `time_limit` in force.
fn past(secs: f64) -> bool {
    let Some(g) = TIME_LIMIT_AT.with(|t| t.get()) else { return false };
    let at = g.word();
    let end = clock_ns().saturating_add((secs * 1e9) as u64);
    at != pipe_lang::INF && end >= at.saturating_mul(1_000_000)
}

/// `past`, the step then skipped (`skipped`).
pub(crate) fn past_deadline(secs: f64) -> bool {
    past(secs) && {
        skipped();
        true
    }
}

/// A step skipped past the time limit: counted in `skips` and in `time_limit/skipped`.
pub(crate) fn skipped() {
    SKIPS.with(|s| s.set(s.get() + 1));
    stats::add("time_limit/skipped", 0.0);
}

/// The steps skipped past the time limit since the program on this thread started: a run
/// with some was cut short.
pub fn skips() -> u64 {
    SKIPS.with(|s| s.get())
}

/// `p` on a context of the type of the first element; on an empty list, `p` alone.
fn scope(c: &Call, set: Value) -> Result<Value, Error> {
    let Some(ty) = set.elems().first().map(|c| Cand::from_ref(c).ty) else {
        return c.scoped(|| c.run(0, set));
    };
    let ctx = Rc::new(Ctx::of(ty));
    let out = c.with_state(ctx.clone(), || c.scoped(|| c.run(0, set)));
    put_used(c, take_used(c) | ctx.swap_used(0));
    out
}

/// The `used` bits of the run's innermost scope set since the last call, which clears them.
fn take_used(c: &Call) -> u8 {
    c.state::<Ctx>().map_or(0, |w| w.swap_used(0))
}

fn put_used(c: &Call, bits: u8) {
    if let Some(w) = c.state::<Ctx>() {
        w.swap_used(bits);
    }
}

/// `(p's list, the bits of clustered (1) and wide_blocks (2) whose forms a pass kept while p ran)`.
fn used(c: &Call, set: Value) -> Result<Value, Error> {
    let outer = take_used(c);
    let out = c.run(0, set);
    let bits = take_used(c);
    put_used(c, outer | bits);
    (out?, u64::from(bits & !GIVEN)).ret()
}

fn tag(c: &Call, set: Value) -> Result<Value, Error> {
    let (name, trace) = (c.arg::<&str>(0), c.arg::<bool>(1));
    let clock = std::time::Instant::now();
    let before = set.elems().first().cloned();
    let mut out = c.run(2, set)?.into_elems();
    stats::add(&format!("{name}/run"), stats::since(clock));
    if let Some(o) = out.first_mut().filter(|m| !before.as_ref().is_some_and(|b| b.same(m))) {
        let m = Cand::from_ref(o);
        stats::add(&format!("{name}/won"), 0.0);
        stats::add(&format!("{name}/won/{}", m.origin), 0.0);
        if let Some(b) = before.as_ref().map(Cand::from_ref).filter(|b| m.size() < b.size()) {
            if trace {
                eprintln!("{name}: {} -> {}", b.size(), m.size());
            }
            stats::produced(name, m.tree(), b.size() - m.size(), m.ty.mask());
        }
        *o = m.with_origin(intern(name));
    }
    Ok(Value::Seq(out))
}

fn origin(c: &Call, set: Value) -> Result<Value, Error> {
    let name = intern(c.arg::<&str>(0));
    let clock = std::time::Instant::now();
    let out = c.run(1, set)?;
    stats::add(&format!("pre/{name}/made"), stats::since(clock));
    Ok(Value::Seq(out.elems().iter().map(|c| Cand::from_ref(c).with_origin(name)).collect()))
}

fn regions(call: &Call, set: Value) -> Result<Value, Error> {
    let fun = Fun::of(call, 0);
    let sub = Sub::new(&fun);
    let set = set.into_elems();
    let Some(first) = set.first() else { return Ok(Value::Seq(set)) };
    let w = with_ctx(call, Cand::from_ref(first), |c| c.narrow(c.w));
    let mut out = Vec::with_capacity(set.len());
    for c in set {
        let (mut err, mut won) = (None, None);
        let r = linear_mba::on_region(Cand::from_ref(&c).tree(), &w, &sub, || {
            DEFERRED.with(|d| d.borrow_mut().push((call.run_id(), None)));
            let rebuilt = call.run(1, Value::Seq(vec![c.clone()]));
            won = DEFERRED.with(|d| d.borrow_mut().pop()).and_then(|(_, w)| w);
            match rebuilt {
                Ok(o) => o.elems().first().map(|b| Cand::from_ref(b).tree().clone()),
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
    Ok(Value::Seq(out))
}

fn again(c: &Call, set: Value) -> Result<Value, Error> {
    let fun = Fun::of(c, 0);
    let sub = Sub::new(&fun);
    let mut out = c.run(1, set.clone())?.into_elems();
    if let (Some(m), Some(t)) = (out.first_mut(), set.elems().first()) {
        let (mt, tt) = (Cand::from_ref(m).tree(), Cand::from_ref(t).tree());
        let r = with_ctx(c, Cand::from_ref(t), |w| linear_mba::again(tt, mt, w, &sub));
        if let Some(r) = r {
            *m = Cand::of(r, m);
        }
    }
    Ok(Value::Seq(out))
}

/// A `won` to count: the winning pass, each pass's size, the input's size.
type Won = (&'static str, Vec<(&'static str, usize)>, usize);

/// Counts `won` for the alternative pass (`linear_mba::ALTERNATIVES`, the origin of its
/// elements) whose element `best` keeps; inside a `regions`, leaves it for that to count.
fn count_won(out: &[Value], set: &[Value], run_id: usize) {
    let name = |c: &Cand| match linear_mba::ALTERNATIVES.iter().any(|(a, _)| *a == c.origin) {
        true => c.origin,
        false => "",
    };
    let (Some(input), Some(kept)) = (set.first().map(Cand::from_ref), out.iter().map(Cand::from_ref).min_by_key(|c| c.size())) else { return };
    let winner = name(kept);
    if winner.is_empty() {
        return;
    }
    let sizes: Vec<(&str, usize)> = out.iter().map(Cand::from_ref).map(|c| (name(c), c.size())).collect();
    let mut won = Some((winner, sizes, input.size()));
    DEFERRED.with(|d| {
        if let Some((k, w @ None)) = d.borrow_mut().last_mut()
            && *k == run_id
        {
            *w = won.take();
        }
    });
    if let Some((winner, sizes, input)) = won {
        stats::won_among(winner, &sizes, input, kept.tree(), kept.ty.mask());
    }
}

thread_local! {
    /// The `won` each `regions` under way leaves for itself, by `Call::run_id` of its run: a
    /// `best` of that run, not of a run it starts, leaves its count there.
    static DEFERRED: std::cell::RefCell<Vec<(usize, Option<Won>)>> = const { std::cell::RefCell::new(Vec::new()) };
}

fn best(c: &Call, set: Value) -> Result<Value, Error> {
    let k = c.arg::<usize>(0);
    let mut out = Vec::new();
    for i in 1..c.arg_count() {
        let r = c.run(i, set.clone())?;
        out.extend(r.into_elems());
    }
    if stats::on() {
        count_won(&out, set.elems(), c.run_id());
    }
    let mut out = cand::distinct(out);
    out.sort_by_cached_key(|c| Cand::from_ref(c).size());
    out.truncate(k.max(1));
    Ok(Value::Seq(out))
}

fn retry(c: &Call, set: Value) -> Result<Value, Error> {
    let out = c.run(1, set.clone())?;
    if !c.holds(0, &out) {
        return Ok(out);
    }
    let again = c.run(2, set)?;
    let take = match (again.elems().first(), out.elems().first()) {
        (Some(b), Some(a)) => Cand::from_ref(b).size() <= Cand::from_ref(a).size(),
        (b, _) => b.is_some(),
    };
    Ok(if take { again } else { out })
}

/// A function of the language that a pass runs on parts of its term: the argument of a
/// parameter such as `sub` in `(relate sub:[term]->[term] t:term) term`, resolved where the pass is
/// called.
pub(crate) struct Sub<'f, 'a> {
    fun: &'f Fun<'a>,
    /// How it runs at once (`FAST`): where its body is a call of a pass over one term or a
    /// polish pass (`Fun::native`).
    fast: Option<&'static (Fast, Layout)>,
}

impl<'f, 'a> Sub<'f, 'a> {
    pub(crate) fn new(fun: &'f Fun<'a>) -> Sub<'f, 'a> {
        // A pass over one term called by itself on each term is what mba's junctions `map` and
        // `keep_some` make of a call in a place that takes [term]->[term].
        let each = |n: &pipe_lang::NativeCall| {
            n.junction().is_some_and(|d| d.is("mba.map") || d.is("mba.keep_some"))
        };
        let fast = fun.native().filter(each).and_then(|n| FAST.get(n.builtin().id)?.as_ref());
        Sub { fun, fast }
    }

    /// Tells functions apart in memo keys (`Fun::id`).
    #[inline]
    pub(crate) fn id(&self) -> Option<u64> {
        self.fun.id()
    }

    /// Whether a nested run of the run under way recorded an error it could not return.
    pub(crate) fn failed(&self) -> bool {
        self.fun.failed().is_some()
    }

    /// Its main result on the term `t` of the run `w`: a pass over one term runs at once,
    /// without the counts of a step; anything else as a run of its own.
    fn on(&self, t: &Term, w: &Ctx) -> Option<Term> {
        let out = match (self.fast, self.fun.native()) {
            (Some((fast, layout)), Some(n)) => n.with_values(|vals, funs| {
                let subs = Subs::new(layout, funs.iter());
                let fns = Fns::new(&subs, vals);
                let r = match fast {
                    Fast::Each(f) => f(t, w, &fns),
                    Fast::Polish(f) => f(t, w, &fns),
                };
                Some(r.unwrap_or_else(|| t.clone()))
            }),
            _ => {
                let input = Value::Seq(vec![Cand::named(t.clone(), "input", w.ty())]);
                let out = self.fun.call_with(input, Rc::new(w.narrow(w.w)));
                out.map(|o| o.into_elems().into_iter().next().map(cand::into_tree))
            }
        };
        out.unwrap_or_else(|e| {
            e.fail();
            None
        })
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

/// The places of the arguments of a call of a pass over one term other than its function
/// arguments: numbers and tuples (switches, the memo key), foreign values (a counter, the
/// limits of its family) by the name of their type, and whether the first is the name it is
/// counted as (`memo`), else its own.
pub(crate) struct Layout {
    name: &'static str,
    named: bool,
    /// In order; no pass takes more than two (`poly_mba`).
    nums: [usize; 2],
    /// No pass takes more than two (`semi_linear`).
    foreign: [(&'static str, usize); 2],
}

impl Layout {
    fn of(sig: &'static Sig) -> Layout {
        let mut nums = [usize::MAX; 2];
        let ns = sig.params.iter().enumerate();
        let ns = ns.filter(|(_, p)| p.ty.is_num() || p.ty.positions().is_some()).map(|(i, _)| i);
        for (s, i) in nums.iter_mut().zip(ns) {
            *s = i;
        }
        let mut foreign = [("", usize::MAX); 2];
        let fs = sig.params.iter().enumerate().filter_map(|(i, p)| match p.ty.foreign_name() {
            Some(n) if !p.ty.is_num() && !p.ty.is_text() && !p.ty.is_list() => Some((n, i)),
            _ => None,
        });
        for (s, f) in foreign.iter_mut().zip(fs) {
            *s = f;
        }
        let named = sig.params.first().is_some_and(|p| p.ty.is_text());
        Layout { name: sig.name.as_str(), named, nums, foreign }
    }
}

/// The function arguments of a call of a pass over one term and the places of its others.
pub(crate) struct Subs<'f, 'a> {
    layout: &'f Layout,
    /// In order; no pass takes more than two (`poly_mba`).
    subs: [Option<Sub<'f, 'a>>; 2],
}

impl<'f, 'a> Subs<'f, 'a> {
    fn new(layout: &'f Layout, funs: impl Iterator<Item = &'f Fun<'a>>) -> Subs<'f, 'a> {
        let mut subs = [None, None];
        for (s, f) in subs.iter_mut().zip(funs) {
            *s = Some(Sub::new(f));
        }
        Subs { layout, subs }
    }
}

/// The first two function arguments of the call `call` of `sig`.
fn fun_args<'c>(call: &Call<'c>, sig: &Sig) -> [Option<Fun<'c>>; 2] {
    let mut out = [None, None];
    let fs = (0..call.arg_count()).filter(|i| sig.param(*i).is_some_and(|p| p.ty.is_step()));
    for (s, i) in out.iter_mut().zip(fs) {
        *s = Some(Fun::of(call, i));
    }
    out
}

/// What a pass over one term is given: its function arguments and the values of the others,
/// by the place of its parameter.
pub(crate) struct Fns<'f, 'a> {
    subs: &'f Subs<'f, 'a>,
    vals: &'f [Value],
}

impl<'f, 'a> Fns<'f, 'a> {
    pub(crate) fn new(subs: &'f Subs<'f, 'a>, vals: &'f [Value]) -> Fns<'f, 'a> {
        Fns { subs, vals }
    }

    /// The name it is counted as.
    pub(crate) fn name(&self) -> &str {
        match self.subs.layout.named {
            true => str::from_ref(&self.vals[0]),
            false => self.subs.layout.name,
        }
    }

    /// The function argument `i`, counted among the function parameters.
    pub(crate) fn sub(&self, i: usize) -> &Sub<'f, 'a> {
        self.subs.subs[i].as_ref().expect("a function argument")
    }

    /// The number and tuple argument `i`, counted among those parameters, 0 past the end.
    pub(crate) fn nums<const N: usize>(&self, i: usize) -> [u64; N] {
        match &self.vals[self.subs.layout.nums[i]] {
            Value::Tuple(vs) => std::array::from_fn(|j| vs.get(j).map_or(0, u64::from_value)),
            v => std::array::from_fn(|j| if j == 0 { u64::from_value(v) } else { 0 }),
        }
    }

    /// `nums` of a number.
    pub(crate) fn num(&self, i: usize) -> u64 {
        u64::from_value(&self.vals[self.subs.layout.nums[i]])
    }

    /// The memo key, the first tuple argument (`mba.memo_key`).
    pub(crate) fn key(&self) -> Key {
        self.nums(0)
    }

    /// The foreign argument of the type `ty`.
    fn foreign(&self, ty: &str) -> &Value {
        let foreign = &self.subs.layout.foreign;
        let (_, i) = foreign.iter().find(|(t, _)| *t == ty).expect("a foreign argument");
        &self.vals[*i]
    }

    /// The counter argument.
    pub(crate) fn counter(&self) -> &Counter {
        Counter::from_ref(self.foreign(Counter::NAME))
    }

    /// The limits argument of the type `T`.
    pub(crate) fn lims<T: Foreign + Copy>(&self) -> T {
        *T::from_ref(self.foreign(T::NAME))
    }
}

/// `f` given the functions `mba.pipe` defines by `names`, as a pass is given them, in a run of
/// the default passes.
#[cfg(test)]
pub(crate) fn with_fns<R>(names: [&str; 2], f: impl FnOnce(&[Sub; 2]) -> R) -> R {
    let names = names.map(|n| format!("mba.{n}"));
    with_fns_in(&crate::passes::DEFAULT, [&names[0], &names[1]], |funs| f(&[Sub::new(&funs[0]), Sub::new(&funs[1])]))
}

/// `f` given the functions `names` of the program `p`, in a run of it.
#[cfg(test)]
pub(crate) fn with_fns_in<R>(p: &pipe_lang::Compiled, names: [&str; 2], f: impl FnOnce(&[Fun; 2]) -> R) -> R {
    let funs = names.map(|n| p.function(n).unwrap_or_else(|| panic!("a function {n}")));
    crate::passes::after(p, || f(&funs))
}

/// The polish `args[0]` on each element, an element given back as the one of `set` it
/// equals (`kept`).
fn polish(call: &Call, set: Value) -> Result<Value, Error> {
    let set = set.elems();
    if set.is_empty() {
        return Ok(Value::Seq(Vec::new()));
    }
    let out = set.iter().map(|c| polish_one(call, c).unwrap_or_else(|| c.clone())).collect();
    Ok(Value::Seq(cand::kept(out, set)))
}

/// The polish `args[0]` on `c` alone, as a run of its own (its list variables),
/// when it makes it smaller.
fn polish_one(call: &Call, c: &Value) -> Option<Value> {
    let out = Fun::of(call, 0).call(Value::Seq(vec![c.clone()]));
    let smaller = |r: &Value| Cand::from_ref(r).size() < Cand::from_ref(c).size();
    out.inspect_err(Error::fail).ok()?.into_elems().into_iter().next().filter(smaller)
}

/// The pre-pass `f` on the egglog term `egg` of the type `ty`, as a run of its own: its main
/// rebuild and the others to union with it; `egg` itself when it gives none.
fn prepass_run(f: &Fun, egg: &str, ty: TermType) -> (String, Vec<String>) {
    let out = f.call(Value::Seq(vec![Cand::new(egg, "input", ty)]));
    let out = out.and_then(|out| f.failed().map_or(Ok(out), Err));
    let out = out.inspect_err(Error::fail).map(Value::into_elems).unwrap_or_default();
    let mut out = out.into_iter().map(|c| Cand::from_ref(&c).term().to_string());
    (out.next().unwrap_or_else(|| egg.to_string()), out.collect())
}

fn pre(e: &str) -> String {
    format!("pre/{}", stats::source_of(e).unwrap_or_else(|| "unlabeled".into()))
}

fn label(call: &Call, set: Value) -> Result<Value, Error> {
    if set.elems().is_empty() {
        return Ok(set);
    }
    let first = call.value(1).elems().first().cloned();
    for c in set.elems().iter().map(Cand::from_ref).filter(|_| stats::on()) {
        if let Some(f) = first.as_ref().map(Cand::from_ref).filter(|f| f.origin != c.origin) {
            stats::add(&format!("pre/{}/differs", c.origin), 0.0);
            stats::add_n(&format!("pre/{}/gain", c.origin), f.size().saturating_sub(c.size()) as u64, 0.0);
        }
        stats::label(&show(c.tree()), c.origin);
    }
    if call.arg::<bool>(0) {
        let all: Vec<String> = set.elems().iter().map(Cand::from_ref).map(|c| format!("{} {}", c.origin, c.size())).collect();
        eprintln!("prepass: candidates: {}", all.join(", "));
    }
    Ok(set)
}

fn pre_done(trace: bool, input: &[Value], set: &[Value]) -> Vec<Value> {
    if set.is_empty() {
        return Vec::new();
    }
    if trace {
        let kept: Vec<String> = set.iter().map(Cand::from_ref).map(|c| format!("{} {}", c.origin, c.size())).collect();
        let input = input.first().map_or(0, |t| Cand::from_ref(t).size());
        eprintln!("prepass: input {input} chosen {}", kept.join(", then "));
    }
    set.iter()
        .map(Cand::from_ref)
        .enumerate()
        .map(|(i, c)| {
            stats::add(&format!("pre/{}/{}", c.origin, if i == 0 { "main" } else { "kept" }), 0.0);
            Cand::new(&show(c.tree()), intern(&format!("pre/{}", c.origin)), c.ty)
        })
        .collect()
}

fn prepass(c: &Call, main: &Value) -> Result<Value, Error> {
    let ty = Cand::from_ref(main).ty;
    let f = Fun::of(c, 0);
    let (alt, other) = prepass_run(&f, Cand::from_ref(main).term(), ty);
    Ok(Value::Seq(cand::kept(std::iter::once(alt).chain(other).map(|e| Cand::new(&e, intern(&pre(&e)), ty)).collect(), std::slice::from_ref(main))))
}

fn take_minimal(lim: &MinimalLims, set: &[Value]) -> Vec<Value> {
    if set.is_empty() {
        return Vec::new();
    }
    let out = match proved_minimal(set, lim) {
        Some(c) => {
            stats::add("round/minimal", 0.0);
            vec![c.clone()]
        }
        None => set.to_vec(),
    };
    cand::kept(out, set)
}

fn reprint(m: &Value) -> Vec<Value> {
    let main = Cand::from_ref(m);
    let out = crate::egglog_to_infix(main.term(), &|n| main.ty.norm(n));
    cand::kept(vec![Cand::new(&crate::infix_to_egglog(&out, true), main.origin, main.ty)], std::slice::from_ref(m))
}

fn settle(_: &Call, set: Value) -> Result<Value, Error> {
    if let Some(r) = set.elems().first().map(Cand::from_ref) {
        stats::add(&format!("final/{}", r.origin), 0.0);
        stats::settle(r.tree(), r.ty.mask());
    }
    if skips() > 0 {
        stats::add("time/cut", 0.0);
    }
    Ok(set)
}

/// The term `s` stands for, of the numeric type named `ty`: an egglog term as written, or an
/// infix expression read in egglog form.
fn parse_text(ty: &str, s: &str) -> Result<Value, Error> {
    let bad = |m: String| Error::new(format!("parse: {m}"));
    let Some(ty) = TermType::named(ty) else {
        let names = TermType::NAMES.join(" ");
        return Err(bad(format!("no numeric type {ty}; the types are {names}")));
    };
    let s = s.trim();
    let egg = match crate::expr_convert::is_egglog(s) {
        true => {
            crate::eval::check(s).map_err(|e| bad(format!("{s:?}: {e}")))?;
            s.to_string()
        }
        false => crate::expr_convert::parse_infix(s).map_err(|e| bad(format!("{s:?}: {e}")))?,
    };
    Ok(Cand::new(&egg, "input", ty))
}

fn egglog(
    label: &str,
    iter_limit: u64,
    match_limit: u64,
    ban_length: u64,
    trace: bool,
    set: &[Value],
) -> Result<Vec<Value>, Error> {
    let Some(main) = set.first().map(Cand::from_ref) else { return Ok(Vec::new()) };
    let name = format!("egglog/{label}");
    let Some(ty) = main.ty.name() else {
        let bits = main.ty.bits;
        let msg = format!("{name}: no egglog program for terms of {bits} bits");
        return Err(Error::new(msg));
    };
    if past_deadline(LAST_ROUND.with(|r| r.get())) {
        return Ok(set.to_vec());
    }
    let mut roots: Vec<&str> = Vec::with_capacity(set.len());
    for t in set.iter().map(|c| Cand::from_ref(c).term()) {
        if !roots.contains(&t) {
            roots.push(t);
        }
    }
    let clock = std::time::Instant::now();
    let e = crate::egglog_round(&crate::egg_program(ty), &roots, &crate::schedule::current_command(iter_limit, match_limit, ban_length)).map_err(|e| Error::new(e.to_string()))?;
    LAST_ROUND.with(|r| r.set(clock.elapsed().as_secs_f64()));
    stats::add(&name, stats::since(clock));
    if trace {
        eprintln!("{name}: root {} extracted {}", main.size(), size_of(&e));
    }
    let origin = match stats::source_of(&e) {
        Some(src) => format!("pre/{src}"),
        None => name,
    };
    Ok(cand::kept(vec![Cand::new(&e, intern(&origin), main.ty)], set))
}

/// The pass over one term `f` on the element `c`: an alternative's form (`alt`, its `used`
/// bit) with the pass's name as the origin, else a changed term with the origin of `c`;
/// `None` for no form or no change.
fn term_pass(name: &str, f: impl Fn(&Term, &Ctx) -> Option<Term>, alt: Option<u8>, c: &Value, ctx: &Ctx) -> Option<Value> {
    let t = Cand::from_ref(c).tree();
    match alt {
        Some(bit) => {
            let r = stats::try_pass(name, t, || f(t, ctx))?;
            ctx.mark_used(bit);
            Some(Cand::named(r, intern(name), Cand::from_ref(c).ty))
        }
        None => stats::pass(name, t, ctx.mask, || f(t, ctx)).filter(|r| r != t).map(|r| Cand::of(r, c)),
    }
}
