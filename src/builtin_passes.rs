//! The built-in functions of Tenon that run the passes of the simplification:
//! the passes over one term, the pre-pass, egglog rounds, polish, the conditions on terms,
//! and the combinators that count stats or need a `linear_mba::Ctx`. Each is a typed host
//! function at the Rust path its item declares; those that build or choose terms check the time
//! limit first (`past_deadline`).

use crate::cand::{self, Cand, TermType, intern};
use crate::counter::Counter;
use crate::eval::{Op, Term, parse, size};
use crate::lims::{BlockLims, DecLims, LinearLims, LowbitsLims, MinimalLims, PolishLims, PolyLims, RegionLims, RelateLims, SemiLims, SplitLims, TfuncLims, WideLims};
use crate::linear_mba::{CLUSTERED, Ctx, GIVEN, Key, WIDE};
use crate::{linear_mba, minimal, stats};
use std::cell::{Cell, OnceCell};
use std::rc::Rc;
use std::sync::LazyLock;
use tenon_lang::{Arg, Cond, Cx, Data, Error, Foreign, Fun, Global, Library, NativeCall, RunCond, RunStep, Start, Step, Value, clock_ns, typed};

/// A function on lists of terms a built-in is given in a run in process.
type Terms = RunStep<Vec<Cand>, Vec<Cand>>;
/// The memo key `mba.memo_key`.
type MemoKey = (u64, u64, u64, u64, u64);
/// The switches of `semi_linear`, `mba.semi_switches`.
type SemiSwitches = (u64, u64, u64, u64, u64, u64, u64, u64, u64);

/// The sources `term.tn` and `mba.tn`, the Rust code of their built-in functions, the Rust
/// types of their foreign types and what a program start means to them. Every program opens
/// `term`; `(import "mba")` reads `mba`.
pub fn library() -> Library {
    let mut l = Library::new("mba");
    l.source("term", include_str!("term.tn"), "the host's element type");
    l.source("mba", include_str!("mba.tn"), "the library of the simplification");
    l.opens("term");
    l.foreign::<Cand>(tenon_lang::rust_path!(crate::cand::Cand)).foreign::<Counter>(tenon_lang::rust_path!(crate::counter::Counter));
    crate::lims::register(&mut l);
    register_passes(&mut l);
    l.typed("mba.scope", typed!(scope::<Terms>));
    l.typed("mba.best", typed!(best::<Terms>));
    l.typed("mba.retry", typed!(retry::<RunCond<Vec<Cand>>, Terms, Terms>));
    l.typed("mba.used", typed!(used::<Terms>));
    l.typed("mba.regions", typed!(regions::<Terms, Terms>));
    l.typed("mba.again", typed!(again::<Terms, Terms>));
    l.typed("mba.tag", typed!(tag::<Terms>));
    l.typed("mba.origin", typed!(origin::<Terms>));
    l.typed("mba.label", typed!(label));
    l.typed("mba.prepass", typed!(prepass::<Terms>));
    l.typed("mba.egglog", typed!(egglog));
    l.typed("mba.take_minimal", typed!(take_minimal));
    l.typed("mba.polish", typed!(polish::<Terms>));
    l.typed("mba.reprint", typed!(reprint));
    l.typed("mba.settle", typed!(settle));
    l.typed("mba.skip", typed!(skip::<Value>));
    l.typed("term.parse", typed!(parse_text));
    l.typed("term.(eq term).==", typed!(eq));
    l.typed("term.(show term).show", typed!(show::<Cand>));
    l.typed("mba.(show counter).show", typed!(show::<Counter>));
    l.typed("mba.new_counter", typed!(crate::counter::Counter::new));
    l.typed("mba.counter", typed!(crate::counter::Counter::within));
    l.typed("mba.left", typed!(crate::counter::Counter::left));
    l.typed("mba.pre_done", typed!(pre_done));
    l.typed("term.size", typed!(crate::cand::Cand::size));
    l.typed("term.vars", typed!(vars));
    l.typed("term.depth", typed!(depth));
    l.typed("term.mul", typed!(mul));
    l.typed("term.bitconst", typed!(bitconst));
    l.typed("term.arith_in_bit", typed!(arith_in_bit));
    l.typed("term.shift", typed!(shift));
    l.typed("term.div", typed!(div));
    l.typed("mba.opaque", typed!(opaque_term));
    l.typed("mba.minimal", typed!(minimal));
    l.typed("mba.mixed", typed!(mixed));
    l.typed("mba.selects", typed!(selects));
    l.typed("mba.replaceable", typed!(replaceable));
    l.typed("mba.no_leaves", typed!(no_leaves));
    l.typed("mba.wide", typed!(wide));
    l.typed("mba.const_bitwise", typed!(const_bitwise));
    l.on_start(start);
    l
}

/// A foreign value as its type writes it.
pub fn show<T: Foreign>(x: &T) -> String {
    x.show()
}

pub fn eq(x: &Cand, y: &Cand) -> bool {
    x.same(y)
}

pub(crate) fn vars(t: &Cand) -> usize {
    stats::shape(t.tree()).vars
}

pub(crate) fn depth(t: &Cand) -> usize {
    stats::shape(t.tree()).depth
}

pub(crate) fn mul(t: &Cand) -> usize {
    stats::shape(t.tree()).mul
}

pub(crate) fn bitconst(t: &Cand) -> usize {
    stats::shape(t.tree()).bitconst
}

pub(crate) fn arith_in_bit(t: &Cand) -> usize {
    stats::shape(t.tree()).arith_in_bit
}

pub(crate) fn shift(t: &Cand) -> usize {
    stats::shape(t.tree()).shift
}

pub(crate) fn div(t: &Cand) -> usize {
    stats::shape(t.tree()).div
}

pub(crate) fn opaque_term(t: &Cand) -> bool {
    opaque(t.tree())
}

pub(crate) fn minimal(lim: &MinimalLims, set: Vec<Cand>) -> bool {
    proved_minimal(&set, lim).is_some()
}

pub(crate) fn mixed(t: &Cand) -> bool {
    crate::mixed(t.tree())
}

pub(crate) fn selects(cx: &Cx, lim: &LowbitsLims, t: &Cand) -> bool {
    with_ctx(cx, t, |w| linear_mba::selects(t.tree(), w, lim))
}

pub(crate) fn replaceable(cx: &Cx, lim: &TfuncLims, t: &Cand) -> bool {
    with_ctx(cx, t, |c| crate::tfunc::replacement(t.tree(), c, lim).is_some())
}

pub(crate) fn no_leaves(cx: &Cx, t: &Cand) -> bool {
    with_ctx(cx, t, |w| linear_mba::leaf_count(t.tree(), w) == 0)
}

pub(crate) fn wide(cx: &Cx, lim: &RegionLims, t: &Cand) -> bool {
    with_ctx(cx, t, |w| linear_mba::leaf_count(t.tree(), w) > lim.max_leaves)
}

pub(crate) fn const_bitwise(cx: &Cx, t: &Cand) -> bool {
    with_ctx(cx, t, |w| linear_mba::const_bitwise(t.tree(), w))
}

/// The input features of `stats::shape` that conditions compare (`mul >= 4`).
pub const FEATURES: [&str; 8] = ["size", "vars", "depth", "mul", "bitconst", "arith_in_bit", "shift", "div"];

/// `f` on the context of the run's innermost `scope`, or on a fresh one of the type of `t`.
pub(crate) fn with_ctx<R>(cx: &Cx, t: &Cand, f: impl FnOnce(&Ctx) -> R) -> R {
    match cx.state::<Ctx>() {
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
pub(crate) fn proved_minimal<'v>(set: &'v [Cand], lim: &MinimalLims) -> Option<&'v Cand> {
    let t_only = !set.iter().any(|c| opaque(c.tree()));
    let ty = set.first().and_then(|c| c.ty.num_type());
    set.iter().find(|c| {
        let t = c.tree();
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

/// Starts a program on this thread (`on_start`).
fn start(s: &Start) {
    begin(s.global(TIME_LIMIT));
}

/// Starts a program on this thread whose time limit `time_limit` holds: no egglog round timed
/// yet, no step skipped.
pub(crate) fn begin(time_limit: Option<Global>) {
    LAST_ROUND.with(|r| r.set(0.0));
    SKIPS.with(|s| s.set(0));
    TIME_LIMIT_AT.with(|t| t.set(time_limit));
}

/// Whether work taking `secs` more would end past the `time_limit` in force.
fn past(secs: f64) -> bool {
    let Some(g) = TIME_LIMIT_AT.with(|t| t.get()) else { return false };
    let at = g.word();
    at != tenon_lang::INF && clock_ns().saturating_add((secs * 1e9) as u64) >= at.saturating_mul(1_000_000)
}

/// `past`, the step then skipped (`skipped`): a function that builds or chooses terms gives its
/// last parameter back as its result where this holds at its start.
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
pub(crate) fn scope<P: Step<Vec<Cand>, Vec<Cand>>>(cx: &Cx, p: &P, set: Vec<Cand>) -> Result<Vec<Cand>, Error> {
    if past_deadline(0.0) {
        return Ok(set);
    }
    let Some(ty) = set.first().map(|c| c.ty) else {
        return cx.scoped(|| p.call(cx, set));
    };
    let ctx = Rc::new(Ctx::of(ty));
    let out = cx.with_state(ctx.clone(), || cx.scoped(|| p.call(cx, set)));
    put_used(cx, take_used(cx) | ctx.swap_used(0));
    out
}

/// The `used` bits of the run's innermost scope set since the last call, which clears them.
fn take_used(cx: &Cx) -> u8 {
    cx.state::<Ctx>().map_or(0, |w| w.swap_used(0))
}

fn put_used(cx: &Cx, bits: u8) {
    if let Some(w) = cx.state::<Ctx>() {
        w.swap_used(bits);
    }
}

/// `(p's list, the bits of clustered (1) and wide_blocks (2) whose forms a pass kept while p ran)`.
pub(crate) fn used<P: Step<Vec<Cand>, Vec<Cand>>>(cx: &Cx, p: &P, set: Vec<Cand>) -> Result<(Vec<Cand>, u64), Error> {
    let outer = take_used(cx);
    let out = p.call(cx, set);
    let bits = take_used(cx);
    put_used(cx, outer | bits);
    Ok((out?, u64::from(bits & !GIVEN)))
}

pub(crate) fn tag<P: Step<Vec<Cand>, Vec<Cand>>>(cx: &Cx, name: &str, trace: bool, p: &P, set: Vec<Cand>) -> Result<Vec<Cand>, Error> {
    if past_deadline(0.0) {
        return Ok(set);
    }
    let clock = std::time::Instant::now();
    let before = set.first().cloned();
    let mut out = p.call(cx, set)?;
    stats::add(&format!("{name}/run"), stats::since(clock));
    if let Some(m) = out.first_mut().filter(|m| !before.as_ref().is_some_and(|b| b.same(m))) {
        stats::add(&format!("{name}/won"), 0.0);
        stats::add(&format!("{name}/won/{}", m.origin), 0.0);
        if let Some(b) = before.as_ref().filter(|b| m.size() < b.size()) {
            if trace {
                eprintln!("{name}: {} -> {}", b.size(), m.size());
            }
            stats::produced(name, m.tree(), b.size() - m.size(), m.ty.mask());
        }
        *m = m.with_origin(intern(name));
    }
    Ok(out)
}

pub(crate) fn origin<P: Step<Vec<Cand>, Vec<Cand>>>(cx: &Cx, name: &str, p: &P, set: Vec<Cand>) -> Result<Vec<Cand>, Error> {
    if past_deadline(0.0) {
        return Ok(set);
    }
    let name = intern(name);
    let clock = std::time::Instant::now();
    let out = p.call(cx, set)?;
    stats::add(&format!("pre/{name}/made"), stats::since(clock));
    Ok(out.iter().map(|c| c.with_origin(name)).collect())
}

pub(crate) fn regions<S: Step<Vec<Cand>, Vec<Cand>>, P: Step<Vec<Cand>, Vec<Cand>>>(cx: &Cx, sub: &S, p: &P, set: Vec<Cand>) -> Result<Vec<Cand>, Error> {
    if past_deadline(0.0) {
        return Ok(set);
    }
    let sub = Sub::new(cx, sub);
    let Some(first) = set.first() else { return Ok(set) };
    let w = with_ctx(cx, first, |c| c.narrow(c.w));
    let mut out = Vec::with_capacity(set.len());
    for c in set {
        let (mut err, mut won) = (None, None);
        let r = linear_mba::on_region(c.tree(), &w, &sub, || {
            DEFERRED.with(|d| d.borrow_mut().push(None));
            let waits = WAITING.replace(true);
            let rebuilt = p.call(cx, vec![c.clone()]);
            WAITING.set(waits);
            won = DEFERRED.with(|d| d.borrow_mut().pop()).flatten();
            match rebuilt {
                Ok(o) => o.into_iter().next().map(Cand::into_tree),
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
    Ok(out)
}

pub(crate) fn again<S: Step<Vec<Cand>, Vec<Cand>>, P: Step<Vec<Cand>, Vec<Cand>>>(cx: &Cx, sub: &S, p: &P, set: Vec<Cand>) -> Result<Vec<Cand>, Error> {
    if past_deadline(0.0) {
        return Ok(set);
    }
    let sub = Sub::new(cx, sub);
    let mut out = p.call(cx, set.clone())?;
    if let (Some(m), Some(t)) = (out.first_mut(), set.first()) {
        let r = with_ctx(cx, t, |w| linear_mba::again(t.tree(), m.tree(), w, &sub));
        if let Some(r) = r {
            *m = Cand::of(r, m);
        }
    }
    Ok(out)
}

/// A `won` to count: the winning pass, each pass's size, the input's size.
type Won = (&'static str, Vec<(&'static str, usize)>, usize);

/// Counts `won` for the alternative pass (`linear_mba::ALTERNATIVES`, the origin of its
/// elements) whose element `best` keeps; for the `best` a `regions` waits for (`mine`), leaves
/// it for that to count.
fn count_won(out: &[Cand], set: &[Cand], mine: bool) {
    let name = |c: &Cand| match linear_mba::ALTERNATIVES.iter().any(|(a, _)| *a == c.origin) {
        true => c.origin,
        false => "",
    };
    let (Some(input), Some(kept)) = (set.first(), out.iter().min_by_key(|c| c.size())) else { return };
    let winner = name(kept);
    if winner.is_empty() {
        return;
    }
    let sizes: Vec<(&str, usize)> = out.iter().map(|c| (name(c), c.size())).collect();
    let mut won = Some((winner, sizes, input.size()));
    DEFERRED.with(|d| {
        if let Some(w @ None) = d.borrow_mut().last_mut()
            && mine
        {
            *w = won.take();
        }
    });
    if let Some((winner, sizes, input)) = won {
        stats::won_among(winner, &sizes, input, kept.tree(), kept.ty.mask());
    }
}

thread_local! {
    /// The `won` each `regions` under way leaves for itself: the `best` it waits for leaves its
    /// count there.
    static DEFERRED: std::cell::RefCell<Vec<Option<Won>>> = const { std::cell::RefCell::new(Vec::new()) };
    /// A `regions` is running its rebuild and waits for the first `best` to start, its own: the
    /// rebuild is a call of `best` in the run of `regions`, which every other `best` runs inside.
    static WAITING: Cell<bool> = const { Cell::new(false) };
}

pub(crate) fn best<P: Step<Vec<Cand>, Vec<Cand>>>(cx: &Cx, k: usize, ps: &[P], set: Vec<Cand>) -> Result<Vec<Cand>, Error> {
    if past_deadline(0.0) {
        return Ok(set);
    }
    let mine = WAITING.replace(false);
    let mut out = Vec::new();
    for p in ps {
        let r = p.call(cx, set.clone());
        WAITING.set(false);
        out.extend(r?);
    }
    if stats::on() {
        count_won(&out, &set, mine);
    }
    let mut out = cand::distinct(out);
    out.sort_by_cached_key(Cand::size);
    out.truncate(k.max(1));
    Ok(out)
}

pub(crate) fn retry<C: Cond<Vec<Cand>>, P: Step<Vec<Cand>, Vec<Cand>>, Q: Step<Vec<Cand>, Vec<Cand>>>(cx: &Cx, c: &C, a: &P, b: &Q, set: Vec<Cand>) -> Result<Vec<Cand>, Error> {
    if past_deadline(0.0) {
        return Ok(set);
    }
    let out = a.call(cx, set.clone())?;
    if !c.holds(cx, &out)? {
        return Ok(out);
    }
    let again = b.call(cx, set)?;
    let take = match (again.first(), out.first()) {
        (Some(b), Some(a)) => b.size() <= a.size(),
        (b, _) => b.is_some(),
    };
    Ok(if take { again } else { out })
}

/// A function of the language that a pass runs on parts of its term: the argument of a
/// parameter such as `sub` in `(relate lim k sub:[term]->[term] t:term) term`.
pub(crate) struct Sub<'f, 'a> {
    via: Via<'f, 'a>,
    /// How it runs at once (`FAST`): where its body is a call of a pass over one term or a
    /// polish pass (`Fun::native`); found on first use.
    fast: OnceCell<Option<(FastPass, NativeCall<'f>)>>,
    id: OnceCell<Option<u64>>,
}

/// What a `Sub` runs: a function argument of a typed host function, which runs in the run of
/// `cx`, or one of a call that `NativeCall::with_values` gives, which runs as a run of its own.
enum Via<'f, 'a> {
    Step(&'f Cx<'a>, &'f dyn Step<Vec<Cand>, Vec<Cand>>),
    Fun(&'f Fun<'a>),
}

impl<'f, 'a> Sub<'f, 'a> {
    pub(crate) fn new<S: Step<Vec<Cand>, Vec<Cand>>>(cx: &'f Cx<'a>, step: &'f S) -> Sub<'f, 'a> {
        Sub { fast: OnceCell::new(), id: OnceCell::new(), via: Via::Step(cx, step) }
    }

    pub(crate) fn of_fun(fun: &'f Fun<'a>) -> Sub<'f, 'a> {
        Sub { fast: OnceCell::new(), id: OnceCell::new(), via: Via::Fun(fun) }
    }

    /// Tells functions apart in memo keys (`Fun::id`).
    #[inline]
    pub(crate) fn id(&self) -> Option<u64> {
        *self.id.get_or_init(|| match self.via {
            Via::Step(cx, s) => s.id(cx),
            Via::Fun(f) => f.id(),
        })
    }

    fn native(&self) -> Option<NativeCall<'f>> {
        match self.via {
            Via::Step(cx, s) => s.native(cx),
            Via::Fun(f) => f.native(),
        }
    }

    /// Whether a nested run of the run under way recorded an error it could not return.
    pub(crate) fn failed(&self) -> bool {
        match self.via {
            Via::Step(cx, _) => cx.failed().is_some(),
            Via::Fun(f) => f.failed().is_some(),
        }
    }

    /// Its main result on the term `t` of the run `w`: a pass over one term runs at once,
    /// counted as the pass it is; anything else on a context narrowed to `w`'s width.
    fn on<'t>(&self, t: In<'t>, w: &Ctx) -> Got<'t> {
        let fast = self.fast.get_or_init(|| self.native().and_then(|n| Some((fast_of(&n)?, n))));
        if let Some((fast, n)) = fast {
            return match n.with_values(|vals, funs| fast(t.get(), w, vals, funs)).inspect_err(Error::fail) {
                Ok(Some(r)) => Got::New(r),
                Ok(None) => Got::Same(t),
                Err(_) => Got::Gone(t),
            };
        }
        let input = Cand::named(t.into_term(), "input", w.ty());
        let out = match self.via {
            Via::Step(cx, s) => {
                let run = || cx.scoped(|| s.call(cx, vec![input.clone()]));
                match cx.state::<Ctx>().is_some_and(|c| c.same_run(w)) {
                    true => run(),
                    false => cx.with_state(Rc::new(w.narrow(w.w)), run),
                }
            }
            Via::Fun(f) => f.call_with(vec![input.clone()].make(), Rc::new(w.narrow(w.w))).map(Data::read),
        };
        let first = out.inspect_err(Error::fail).ok().and_then(|o: Vec<Cand>| o.into_iter().next());
        match first {
            Some(r) if !r.shares(&input) => Got::New(r.into_tree()),
            r => {
                let same = r.is_some();
                drop(r);
                let back = In::Own(input.into_tree());
                if same { Got::Same(back) } else { Got::Gone(back) }
            }
        }
    }

    /// Its main result on `t`, or `t` when it gives none.
    pub(crate) fn term(&self, t: &Term, w: &Ctx) -> Term {
        self.on(In::Ref(t), w).term()
    }

    /// `term` on a term the caller gives up.
    pub(crate) fn term_of(&self, t: Term, w: &Ctx) -> Term {
        self.on(In::Own(t), w).term()
    }

    /// Its main result on `t`, `None` when it gives none.
    pub(crate) fn alt(&self, t: &Term, w: &Ctx) -> Option<Term> {
        match self.on(In::Ref(t), w) {
            Got::Gone(_) => None,
            Got::Same(t) => Some(t.into_term()),
            Got::New(r) => Some(r),
        }
    }

    /// Its main result on `t` where it is a new term; `None` where it gives none or gives `t`
    /// back.
    pub(crate) fn changed(&self, t: &Term, w: &Ctx) -> Option<Term> {
        match self.on(In::Ref(t), w) {
            Got::New(r) => Some(r),
            _ => None,
        }
    }
}

/// A term given to a `Sub`, borrowed or given up.
enum In<'t> {
    Ref(&'t Term),
    Own(Term),
}

impl In<'_> {
    fn get(&self) -> &Term {
        match self {
            In::Ref(t) => t,
            In::Own(t) => t,
        }
    }

    fn into_term(self) -> Term {
        match self {
            In::Ref(t) => t.clone(),
            In::Own(t) => t,
        }
    }
}

/// What a `Sub` gave: no result, its input back, or a term made anew.
enum Got<'t> {
    Gone(In<'t>),
    Same(In<'t>),
    New(Term),
}

impl Got<'_> {
    fn term(self) -> Term {
        match self {
            Got::Gone(t) | Got::Same(t) => t.into_term(),
            Got::New(r) => r,
        }
    }
}

/// A pass over one term or a polish pass run on a term at once, given the values and function
/// arguments of its call (`NativeCall::with_values`).
type FastPass = fn(&Term, &Ctx, &[Value], &[Fun<'_>]) -> Option<Term>;

/// The passes `Sub` runs at once, by `Builtin::id`.
static FAST: LazyLock<Vec<Option<FastPass>>> = LazyLock::new(|| {
    let fast = |b: &tenon_lang::Builtin| match b.module {
        "mba" => FAST_PASSES.iter().find(|(n, _)| *n == b.name).map(|(_, f)| *f),
        _ => None,
    };
    tenon_lang::installed().builtins().iter().map(fast).collect()
});

/// The pass a function's body calls, where it is a pass over one term called by itself on each
/// term: what mba's junctions `map` and `keep_some` make of a call in a place that takes
/// [term]->[term].
fn fast_of(n: &NativeCall) -> Option<FastPass> {
    let each = n.junction().is_some_and(|d| d.is("mba.map") || d.is("mba.keep_some"));
    each.then(|| FAST.get(n.builtin().id).copied().flatten()).flatten()
}

/// `f` given the functions `mba.tn` defines by `names`, as a pass is given them, in a run of
/// the default passes.
#[cfg(test)]
pub(crate) fn with_fns<R>(names: [&str; 2], f: impl FnOnce(&[Sub; 2]) -> R) -> R {
    let names = names.map(|n| format!("mba.{n}"));
    with_fns_in(&crate::passes::DEFAULT, [&names[0], &names[1]], |funs| f(&[Sub::of_fun(&funs[0]), Sub::of_fun(&funs[1])]))
}

/// `f` given the functions `names` of the program `p`, in a run of it.
#[cfg(test)]
pub(crate) fn with_fns_in<R>(p: &tenon_lang::Compiled, names: [&str; 2], f: impl FnOnce(&[Fun; 2]) -> R) -> R {
    let funs = names.map(|n| p.function(n).unwrap_or_else(|| panic!("a function {n}")));
    crate::passes::after(p, || f(&funs))
}

/// The polish `p` on each element, an element given back as the one of `set` it equals
/// (`kept`).
pub(crate) fn polish<P: Step<Vec<Cand>, Vec<Cand>>>(cx: &Cx, p: &P, set: Vec<Cand>) -> Result<Vec<Cand>, Error> {
    if past_deadline(0.0) || set.is_empty() {
        return Ok(set);
    }
    let out = set.iter().map(|c| polish_one(cx, p, c).unwrap_or_else(|| c.clone())).collect();
    Ok(cand::kept(out, &set))
}

/// The polish `p` on `c` alone, as a scope of its own, when it makes it smaller.
fn polish_one<P: Step<Vec<Cand>, Vec<Cand>>>(cx: &Cx, p: &P, c: &Cand) -> Option<Cand> {
    let out = cx.scoped(|| p.call(cx, vec![c.clone()]));
    out.inspect_err(Error::fail).ok()?.into_iter().next().filter(|r| r.size() < c.size())
}

fn pre(e: &str) -> String {
    format!("pre/{}", stats::source_of(e).unwrap_or_else(|| "unlabeled".into()))
}

pub(crate) fn label(trace: bool, r: Vec<Cand>, set: Vec<Cand>) -> Vec<Cand> {
    if set.is_empty() {
        return set;
    }
    let first = r.first();
    for c in set.iter().filter(|_| stats::on()) {
        if let Some(f) = first.filter(|f| f.origin != c.origin) {
            stats::add(&format!("pre/{}/differs", c.origin), 0.0);
            stats::add_n(&format!("pre/{}/gain", c.origin), f.size().saturating_sub(c.size()) as u64, 0.0);
        }
        stats::label(&crate::eval::show(c.tree()), c.origin);
    }
    if trace {
        let all: Vec<String> = set.iter().map(|c| format!("{} {}", c.origin, c.size())).collect();
        eprintln!("prepass: candidates: {}", all.join(", "));
    }
    set
}

pub(crate) fn pre_done(trace: bool, input: Vec<Cand>, set: Vec<Cand>) -> Vec<Cand> {
    if set.is_empty() {
        return Vec::new();
    }
    if trace {
        let kept: Vec<String> = set.iter().map(|c| format!("{} {}", c.origin, c.size())).collect();
        let input = input.first().map_or(0, Cand::size);
        eprintln!("prepass: input {input} chosen {}", kept.join(", then "));
    }
    set.iter()
        .enumerate()
        .map(|(i, c)| {
            stats::add(&format!("pre/{}/{}", c.origin, if i == 0 { "main" } else { "kept" }), 0.0);
            Cand::new(&crate::eval::show(c.tree()), intern(&format!("pre/{}", c.origin)), c.ty)
        })
        .collect()
}

/// The pre-pass `p` on the term `main`, as a scope of its own: its main rebuild and the others
/// to union with it; `main` itself when it gives none.
pub(crate) fn prepass<P: Step<Vec<Cand>, Vec<Cand>>>(cx: &Cx, p: &P, main: &Cand) -> Vec<Cand> {
    if past_deadline(0.0) {
        return vec![main.clone()];
    }
    let ty = main.ty;
    let out = cx.scoped(|| p.call(cx, vec![Cand::new(main.term(), "input", ty)]));
    let out = out.and_then(|out| cx.failed().map_or(Ok(out), Err));
    let out = out.inspect_err(Error::fail).unwrap_or_default();
    let mut out = out.iter().map(|c| c.term().to_string());
    let alt = out.next().unwrap_or_else(|| main.term().to_string());
    let all = std::iter::once(alt).chain(out).map(|e| Cand::new(&e, intern(&pre(&e)), ty)).collect();
    cand::kept(all, std::slice::from_ref(main))
}

pub(crate) fn take_minimal(lim: &MinimalLims, set: Vec<Cand>) -> Vec<Cand> {
    if past_deadline(0.0) || set.is_empty() {
        return set;
    }
    let out = match proved_minimal(&set, lim) {
        Some(c) => {
            stats::add("round/minimal", 0.0);
            vec![c.clone()]
        }
        None => set.clone(),
    };
    cand::kept(out, &set)
}

pub(crate) fn reprint(m: &Cand) -> Vec<Cand> {
    if past_deadline(0.0) {
        return vec![m.clone()];
    }
    let out = crate::egglog_to_infix(m.term(), &|n| m.ty.norm(n));
    cand::kept(vec![Cand::new(&crate::infix_to_egglog(&out, true), m.origin, m.ty)], std::slice::from_ref(m))
}

pub(crate) fn settle(set: Vec<Cand>) -> Vec<Cand> {
    if let Some(r) = set.first() {
        stats::add(&format!("final/{}", r.origin), 0.0);
        stats::settle(r.tree(), r.ty.mask());
    }
    if skips() > 0 {
        stats::add("time/cut", 0.0);
    }
    set
}

pub(crate) fn skip<T>(x: T) -> T {
    skipped();
    x
}

/// The term `s` stands for, of the numeric type named `ty`: an egglog term as written, or an
/// infix expression read in egglog form.
pub(crate) fn parse_text(ty: &str, s: &str) -> Result<Cand, Error> {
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

pub(crate) fn egglog(label: &str, iter_limit: u64, match_limit: u64, ban_length: u64, trace: bool, set: Vec<Cand>) -> Result<Vec<Cand>, Error> {
    if past_deadline(0.0) {
        return Ok(set);
    }
    let Some(main) = set.first() else { return Ok(set) };
    let name = format!("egglog/{label}");
    let Some(ty) = main.ty.name() else {
        let bits = main.ty.bits;
        let msg = format!("{name}: no egglog program for terms of {bits} bits");
        return Err(Error::new(msg));
    };
    if past_deadline(LAST_ROUND.with(|r| r.get())) {
        return Ok(set);
    }
    let mut roots: Vec<&str> = Vec::with_capacity(set.len());
    for t in set.iter().map(Cand::term) {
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
    let out = vec![Cand::new(&e, intern(&origin), main.ty)];
    Ok(cand::kept(out, &set))
}

/// The pass over one term `f` on the element `c`: an alternative's form (`alt`, its `used`
/// bit) with the pass's name as the origin, else a changed term with the origin of `c`;
/// `None` for no form or no change.
fn term_pass(name: &str, f: impl Fn(&Term, &Ctx) -> Option<Term>, alt: Option<u8>, c: &Cand, ctx: &Ctx) -> Option<Cand> {
    let t = c.tree();
    match alt {
        Some(bit) => {
            let r = stats::try_pass(name, t, || f(t, ctx))?;
            ctx.mark_used(bit);
            Some(Cand::named(r, intern(name), c.ty))
        }
        None => stats::pass(name, t, ctx.mask, || f(t, ctx)).filter(|r| r != t).map(|r| Cand::of(r, c)),
    }
}

fn key(k: MemoKey) -> Key {
    [k.0, k.1, k.2, k.3, k.4]
}

fn switches(s: SemiSwitches) -> [u64; 9] {
    [s.0, s.1, s.2, s.3, s.4, s.5, s.6, s.7, s.8]
}

/// The passes over one term, each a typed host function on a term of the type of its name
/// counted as that name (`memo` as its first argument), its value parameters, then its function
/// parameters (`Sub`s in its body), then the term; and its form `FAST` runs. A pass of `each`
/// gives the term it is given where it finds nothing; an alternative gives none, and where it
/// has a switch, gives none without running where the switch is 0 (`linear_mba::switch`).
macro_rules! passes {
    (
        each { $($e:ident $(as $label:ident)? ($($ev:ident: $et:ty),*) ($($es:ident: $esty:ident),*) |$t:ident, $w:ident| $body:expr;)* }
        alternatives { $($a:ident [$bit:expr $(, $gate:ident)?] ($($av:ident: $at:ty),*) ($($as_:ident: $asty:ident),*) |$at_:ident, $aw:ident| $abody:expr;)* }
        polish { $($p:ident $short:literal ($($pv:ident: $pt:ty),*) ($($ps:ident: $psty:ident),*) |$pt_:ident, $pw:ident| $pbody:expr;)* }
    ) => {
        $(
            pub(crate) fn $e<$($esty: Step<Vec<Cand>, Vec<Cand>>),*>(cx: &Cx, $($ev: $et,)* $($es: &$esty,)* c: &Cand) -> Cand {
                if past_deadline(0.0) {
                    return c.clone();
                }
                $(let $es = &Sub::new(cx, $es);)*
                let name = passes!(@label $e $($label)?);
                with_ctx(cx, c, |w| term_pass(name, |$t, $w| $body, None, c, w)).unwrap_or_else(|| c.clone())
            }
        )*
        $(
            pub(crate) fn $a<$($asty: Step<Vec<Cand>, Vec<Cand>>),*>(cx: &Cx, $($av: $at,)* $($as_: &$asty,)* c: &Cand) -> Option<Cand> {
                if past_deadline(0.0) {
                    return Some(c.clone());
                }
                $(if linear_mba::switch($bit, $gate) == 0 {
                    return None;
                })?
                $(let $as_ = &Sub::new(cx, $as_);)*
                with_ctx(cx, c, |w| term_pass(stringify!($a), |$at_, $aw| $abody, Some($bit), c, w))
            }
        )*
        $(
            pub(crate) fn $p<$($psty: Step<Vec<Cand>, Vec<Cand>>),*>(cx: &Cx, $($pv: $pt,)* $($ps: &$psty,)* c: &Cand) -> Cand {
                if past_deadline(0.0) {
                    return c.clone();
                }
                $(let $ps = &Sub::new(cx, $ps);)*
                with_ctx(cx, c, |w| term_pass(stringify!($p), |$pt_, $pw| $pbody, None, c, w)).unwrap_or_else(|| c.clone())
            }
        )*

        /// The passes over one term, by name.
        #[cfg(test)]
        pub(crate) const PASSES: &[&str] = &[$(stringify!($e),)* $(stringify!($a),)*];
        /// The polish passes, by the name `polish=` writes, in their default order.
        pub(crate) const POLISH: &[&str] = &[$($short,)*];

        static FAST_PASSES: &[(&str, FastPass)] = &[
            $((stringify!($e), |$t: &Term, $w: &Ctx, vals: &[Value], funs: &[Fun<'_>]| {
                #[allow(unused_mut, unused_variables)]
                let (mut vs, mut fs) = (vals.iter(), funs.iter());
                $(let $ev = <$et as Arg>::arg(vs.next().expect("a value argument"));)*
                $(let $es = &Sub::of_fun(fs.next().expect("a function argument"));)*
                stats::pass(passes!(@label $e $($label)?), $t, $w.mask, || $body)
            }),)*
            $((stringify!($p), |$pt_: &Term, $pw: &Ctx, vals: &[Value], funs: &[Fun<'_>]| {
                #[allow(unused_mut, unused_variables)]
                let (mut vs, mut fs) = (vals.iter(), funs.iter());
                $(let $pv = <$pt as Arg>::arg(vs.next().expect("a value argument"));)*
                $(let $ps = &Sub::of_fun(fs.next().expect("a function argument"));)*
                stats::pass(stringify!($p), $pt_, $pw.mask, || $pbody)
            }),)*
        ];

        fn register_passes(l: &mut Library) {
            $(l.typed(concat!("mba.", stringify!($e)), typed!($e::<$(passes!(@terms $esty)),*>));)*
            $(l.typed(concat!("mba.", stringify!($a)), typed!($a::<$(passes!(@terms $asty)),*>));)*
            $(l.typed(concat!("mba.", stringify!($p)), typed!($p::<$(passes!(@terms $psty)),*>));)*
        }
    };
    (@terms $s:ident) => { Terms };
    (@label $e:ident) => { stringify!($e) };
    (@label $e:ident $label:ident) => { $label };
}

passes! {
    each {
        lowbits (lim: &LowbitsLims) () |t, w| Some(crate::lowbits::simplify(t, w, lim));
        unshift () () |t, w| Some(linear_mba::unshift(t, w));
        tfunc_whole (lim: &TfuncLims) () |t, w| crate::tfunc::replacement(t, w, lim);
        memo as n (n: &str, k: MemoKey, budget: &Counter, lim: &RegionLims) (p: P) |t, w| linear_mba::memo(t, w, n, &key(k), budget, lim, p);
        rewrite_top () (p: P) |t, w| Some(p.term(t, w));
        cluster_regions (lim: &WideLims, on: u64) (sub: S) |t, w| Some(linear_mba::cluster_regions(t, w, false, sub, on, lim));
        cluster_top (lim: &WideLims, on: u64) (sub: S) |t, w| Some(linear_mba::cluster_regions(t, w, false, sub, on, lim));
        relate (lim: &RelateLims, k: MemoKey) (sub: S) |t, w| Some(linear_mba::relate(t, w, lim, sub, &key(k)));
        tfunc (lim: &TfuncLims) () |t, w| Some(crate::tfunc::simplify(t, w, lim));
        unify_operands (lim: &RelateLims) () |t, w| Some(linear_mba::unify_operands(t, w, lim));
        recombine () (sub: S) |t, w| Some(linear_mba::recombine_regions(t, w, false, sub));
        cut_products (lim: &LowbitsLims) (sub: S) |t, w| Some(crate::lowbits::cut_products(t, w, lim, sub));
        shifted_xor () () |t, w| Some(crate::lowbits::shifted_xor(t, w));
        simplify_rebuilt (lim: &LowbitsLims) () |t, w| Some(crate::lowbits::simplify_rebuilt(t, w, lim));
        halve () (sub: S) |t, w| Some(linear_mba::halve(t, w, sub));
        over_const_bitwise () (sub: S) |t, w| Some(linear_mba::over_const_bitwise(t, w, sub));
        over_shared_bitwise () (sub: S) |t, w| Some(linear_mba::over_shared_bitwise(t, w, sub));
        over_products (lim: &LowbitsLims) (sub: S) |t, w| Some(crate::lowbits::over_products(t, w, lim, |x| sub.term(x, w)));
        split_bits (lim: &SplitLims) (sub: S) |t, w| Some(linear_mba::split_in(t, w, lim, &|x| sub.term(x, w)));
        drop_identities () () |t, w| Some(linear_mba::drop_identities(t, w));
    }
    alternatives {
        simba [0] () (p: P) |t, w| p.alt(t, w);
        small_blocks [0] (lim: &BlockLims) () |t, w| linear_mba::small_blocks(t, w, lim);
        wide_blocks [WIDE, on] (lim: &BlockLims, on: u64) () |t, w| linear_mba::wide_blocks(t, w, lim);
        poly_mba [0] (lim: &PolyLims, k: MemoKey, masked: u64) (sub: S, sub_region: R) |t, w| crate::poly_mba::simplify_poly(t, w, lim, sub, sub_region, &key(k), masked != 0);
        drop_unused [0] (lim: &RegionLims) (sub: S) |t, w| linear_mba::drop_unused_pass(t, w, lim, sub);
        clustered [CLUSTERED, on] (lim: &WideLims, on: u64) (sub: S) |t, w| linear_mba::clustered(t, w, lim, sub, on);
        peel [0] (lim: &WideLims) (sub_region: R) |t, w| linear_mba::peel(t, w, lim, sub_region);
        peel_clustered [0] (lim: &WideLims) (sub_region: R) |t, w| linear_mba::peel(t, w, lim, sub_region);
        semi_linear [0] (lim: &SemiLims, on: SemiSwitches, max_leaves: u64, budget: &Counter) (sub: S) |t, w| linear_mba::semi_linear_pass(t, w, lim, sub, &switches(on), max_leaves, budget);
        rebuild_values [0] (lim: &LinearLims) () |t, w| linear_mba::rebuild_values_pass(t, w, lim);
        common_multiple [0] (lim: &LinearLims) () |t, w| linear_mba::common_multiple_pass(t, w, lim);
        related_leaves [0] (lim: &LinearLims) () |t, w| linear_mba::related_leaves_pass(t, w, lim);
        one_wide_term [0] (lim: &LinearLims) () |t, w| linear_mba::one_wide_term_pass(t, w, lim);
    }
    polish {
        polish_push_not "push_not" () () |t, w| Some(linear_mba::push_not(t, w));
        polish_join_constants "join_constants" (lim: &PolishLims) (sub: S) |t, w| Some(linear_mba::join_constants(t, w, false, lim, sub));
        polish_join_linear "join_linear" (lim: &PolishLims) (sub: S) |t, w| Some(linear_mba::join_linear(t, w, false, lim, sub));
        polish_over_const_bitwise "over_const_bitwise" () (sub: S) |t, w| Some(linear_mba::over_const_bitwise(t, w, sub));
        polish_over_shared_bitwise "over_shared_bitwise" () (sub: S) |t, w| Some(linear_mba::over_shared_bitwise(t, w, sub));
        polish_over_products "over_products" (lim: &LowbitsLims) (sub: S) |t, w| Some(crate::lowbits::over_products(t, w, lim, |a| sub.term(a, w)));
        polish_recombine "recombine" (lim: &LowbitsLims) (sub: S) |t, w| Some(match linear_mba::selectors(t, w, lim).is_empty() {
            true => linear_mba::recombine_regions(t, w, false, sub),
            false => t.clone(),
        });
        polish_shift_cases "shift_cases" (lim: &PolishLims) (sub: S) |t, w| Some(linear_mba::shift_cases(t, w, lim, sub));
        polish_decompose "decompose" (lim: &DecLims) () |t, w| Some(linear_mba::decompose_regions(t, w, false, lim));
        polish_factor "factor" () () |t, w| Some(linear_mba::factor_regions(t, w, false));
    }
}
