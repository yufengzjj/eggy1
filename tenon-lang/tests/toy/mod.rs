//! The toy host of the language's tests: the library `toy`, with the element type `sym` (module
//! `sym`, which every program opens) and the module `toy` (`(import "toy")`): a budget type
//! `tally`, built-ins taking functions, the library state and a time limit, which the built-ins
//! that make or choose symbols check themselves. It uses only the
//! public interface of `tenon_lang`.

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::LazyLock;
use tenon_lang::{Cond, Cx, Error, Foreign, Full, Global, Library, RepRef, RunCond, RunStep, Start, Step, Tail, TailParam, Value, typed};
use tenon_lang::std::time::clock_ns;

/// The value of the toy's `unlimited`: no limit.
const UNLIMITED: u64 = u64::MAX;

/// A symbol: text that is a value of its own type.
#[derive(Clone)]
pub struct Sym(Rc<str>);

impl Foreign for Sym {
    const NAME: &'static str = "sym";

    fn same(&self, o: &Sym) -> bool {
        self.0 == o.0
    }

    fn show(&self) -> String {
        self.0.to_string()
    }
}

struct Node {
    left: Cell<u64>,
    from: Option<Rc<Node>>,
}

/// A budget; one taken from it is also taken from the tally it was made from. A copy is the
/// same tally.
#[derive(Clone)]
pub struct Tally(Rc<Node>);

impl Tally {
    fn left(&self) -> u64 {
        self.0.left.get()
    }

    /// Takes one, here and from the tallies it was made from; false when none is left.
    fn take(&self) -> bool {
        if self.left() == 0 {
            return false;
        }
        let mut at = Some(&self.0);
        while let Some(n) = at {
            n.left.set(n.left.get().saturating_sub(1));
            at = n.from.as_ref();
        }
        true
    }
}

impl Foreign for Tally {
    const NAME: &'static str = "tally";

    fn same(&self, o: &Tally) -> bool {
        Rc::ptr_eq(&self.0, &o.0)
    }

    fn show(&self) -> String {
        match self.left() {
            UNLIMITED => "tally(unlimited)".into(),
            n => format!("tally({n})"),
        }
    }
}

/// The scopes a call is in, the library's state.
struct Depth(u64);

thread_local! {
    static TIME_LIMIT: Cell<Option<Global>> = const { Cell::new(None) };
    static MODE: Cell<Option<Global>> = const { Cell::new(None) };
    static BUDGET: Cell<Option<Global>> = const { Cell::new(None) };
    static MEMO: RefCell<HashMap<(String, u64, String), Vec<Sym>>> = RefCell::new(HashMap::new());
    static FAST_CALLS: Cell<u64> = const { Cell::new(0) };
    static MEMO_HITS: Cell<u64> = const { Cell::new(0) };
}

/// A function on lists of symbols, as a run in process gives it.
type Syms = RunStep<Vec<Sym>, Vec<Sym>>;

pub fn sym(s: &str) -> Sym {
    Sym(s.into())
}

/// The symbol of the digits of a literal with the suffix s, written in decimal: `0x1f_s` is `31`.
pub fn sym_of(digits: &str) -> Result<Sym, Error> {
    let n = match digits.strip_prefix("0x") {
        Some(h) => u32::from_str_radix(h, 16),
        None => digits.parse(),
    };
    n.map(|n| Sym(n.to_string().into())).map_err(|_| Error::new("a symbol of digits holds a number up to 4294967295"))
}

pub fn size(s: &Sym) -> usize {
    s.0.chars().count()
}

pub fn vowels(s: &Sym) -> usize {
    s.0.chars().filter(|c| "aeiouAEIOU".contains(*c)).count()
}

pub fn eq(x: &Sym, y: &Sym) -> bool {
    x.same(y)
}

pub fn show_sym(s: &Sym) -> String {
    s.show()
}

pub fn show_tally(t: &Tally) -> String {
    t.show()
}

pub fn shorter(k: i32, s: &Sym) -> i32 {
    (size(s) as i32).wrapping_sub(k)
}

pub fn low32(n: u32) -> u32 {
    n
}

pub fn byte_at(i: i64, s: &Sym) -> u8 {
    let b = s.0.as_bytes();
    let at = if i < 0 { b.len() as i64 + i } else { i };
    usize::try_from(at).ok().and_then(|at| b.get(at)).copied().unwrap_or(0)
}

pub fn total(xs: Vec<i16>) -> i64 {
    xs.iter().map(|x| *x as i64).sum()
}

pub fn scaled(n: i8, x: f32) -> f32 {
    x * n as f32
}

pub fn upper(s: &Sym) -> Sym {
    if past() {
        return s.clone();
    }
    Sym(s.0.to_uppercase().into())
}

fn capitals(n: usize, s: &Sym) -> Sym {
    let (head, tail): (String, String) = (s.0.chars().take(n).collect(), s.0.chars().skip(n).collect());
    Sym(format!("{}{tail}", head.to_uppercase()).into())
}

pub fn caps(n: usize, s: &Sym) -> Sym {
    if past() {
        return s.clone();
    }
    capitals(n, s)
}

fn cut(n: usize, s: &Sym) -> Sym {
    Sym(s.0.chars().take(n).collect::<String>().into())
}

pub fn trim(n: usize, s: &Sym) -> Sym {
    if past() {
        return s.clone();
    }
    cut(n, s)
}

pub fn clip(t: &Tally, s: &Sym) -> Sym {
    if past() {
        return s.clone();
    }
    cut(usize::try_from(t.left()).unwrap_or(usize::MAX), s)
}

pub fn drop_first(s: &Sym) -> Option<Sym> {
    if past() {
        return Some(s.clone());
    }
    let mut c = s.0.chars();
    c.next().map(|_| Sym(c.as_str().into()))
}

fn each_char(s: &Sym) -> Vec<Sym> {
    s.0.chars().map(|c| Sym(c.to_string().into())).collect()
}

pub fn chars(s: &Sym) -> Vec<Sym> {
    if past() {
        return vec![s.clone()];
    }
    each_char(s)
}

pub fn new_tally(n: u64) -> Tally {
    Tally(Rc::new(Node { left: Cell::new(n), from: None }))
}

pub fn tally(n: u64, from: &Tally) -> Tally {
    Tally(Rc::new(Node { left: Cell::new(n.min(from.left())), from: Some(from.0.clone()) }))
}

pub fn left(t: &Tally) -> u64 {
    t.left()
}

pub fn fast_calls() -> u64 {
    FAST_CALLS.with(Cell::get)
}

pub fn memo_hits() -> u64 {
    MEMO_HITS.with(Cell::get)
}

pub fn mode_seen() -> String {
    match MODE.with(Cell::get).map(Global::value) {
        Some(Value::Str(s)) => s.to_string(),
        _ => String::new(),
    }
}

pub fn budget_seen() -> u64 {
    BUDGET.with(Cell::get).map_or(0, |g| Tally::from_ref(&g.value()).left())
}

fn joined(g: &[Sym]) -> Sym {
    Sym(g.iter().map(|s| s.0.to_string()).collect::<String>().into())
}

pub fn best<S: Step<Vec<Sym>, Vec<Sym>>>(cx: &Cx, k: usize, ps: &[S], g: Vec<Sym>) -> Result<Vec<Sym>, Error> {
    if past() {
        return Ok(g);
    }
    let mut out: Vec<Sym> = Vec::new();
    for p in ps {
        for v in p.call(cx, g.clone())? {
            if !out.iter().any(|o| o.same(&v)) {
                out.push(v);
            }
        }
    }
    out.sort_by_key(size);
    out.truncate(k.max(1));
    Ok(out)
}

pub fn on_chars<S: Step<Vec<Sym>, Vec<Sym>>>(cx: &Cx, p: &S, s: &Sym) -> Result<Sym, Error> {
    if past() {
        return Ok(s.clone());
    }
    Ok(joined(&p.call(cx, each_char(s))?))
}

pub fn retry<C: Cond<Vec<Sym>>, P: Step<Vec<Sym>, Vec<Sym>>, Q: Step<Vec<Sym>, Vec<Sym>>>(cx: &Cx, c: &C, a: &P, b: &Q, g: Vec<Sym>) -> Result<Vec<Sym>, Error> {
    if past() {
        return Ok(g);
    }
    let out = a.call(cx, g.clone())?;
    if !c.holds(cx, &out)? {
        return Ok(out);
    }
    let again = b.call(cx, g)?;
    let take = match (again.first(), out.first()) {
        (Some(b), Some(a)) => size(b) <= size(a),
        (b, _) => b.is_some(),
    };
    Ok(if take { again } else { out })
}

pub fn relate<S: Step<Vec<Sym>, Vec<Sym>>>(cx: &Cx, t: &Tally, k: (usize, usize), sub: &S, s: &Sym) -> Result<Sym, Error> {
    if past() {
        return Ok(s.clone());
    }
    let (a, b) = k;
    let s = cut(a.saturating_add(b), &cut(usize::try_from(t.left()).unwrap_or(usize::MAX), s));
    Ok(joined(&sub.call(cx, each_char(&s))?))
}

pub fn scope<S: Step<Vec<Sym>, Vec<Sym>>>(cx: &Cx, p: &S, g: Vec<Sym>) -> Result<Vec<Sym>, Error> {
    if past() {
        return Ok(g);
    }
    let d = cx.state::<Depth>().map_or(0, |d| d.0);
    cx.with_state(Rc::new(Depth(d + 1)), || p.call(cx, g))
}

pub fn scopes(cx: &Cx) -> u64 {
    cx.state::<Depth>().map_or(0, |d| d.0)
}

pub fn tag<S: Step<Vec<Sym>, Vec<Sym>>>(cx: &Cx, _: &str, p: &S, g: Vec<Sym>) -> Result<Vec<Sym>, Error> {
    if past() {
        return Ok(g);
    }
    p.call(cx, g)
}

pub fn counted<S: Step<Vec<Sym>, Vec<Sym>>>(cx: &Cx, p: &S, g: Vec<Sym>) -> Result<(Vec<Sym>, u64), Error> {
    let out = p.call(cx, g)?;
    let n = out.len() as u64;
    Ok((out, n))
}

/// `p` on `g`: where its body is `caps` mapped over the list, `caps` called here directly.
fn run_fast<S: Step<Vec<Sym>, Vec<Sym>>>(cx: &Cx, p: &S, g: Vec<Sym>) -> Result<Vec<Sym>, Error> {
    let direct = p.native(cx).filter(|n| {
        let b = n.builtin();
        b.module == "toy" && b.name == "caps" && n.junction().is_some_and(|d| d.is("toy.map"))
    });
    match direct {
        Some(n) => n.with_values(|vals, _| {
            FAST_CALLS.with(|f| f.set(f.get() + 1));
            let k = match vals[0] {
                Value::Word(k) => usize::try_from(k).unwrap_or(usize::MAX),
                _ => unreachable!("a number"),
            };
            g.iter().map(|v| capitals(k, v)).collect()
        }),
        None => p.call(cx, g),
    }
}

pub fn memo<S: Step<Vec<Sym>, Vec<Sym>>>(cx: &Cx, k: &str, t: &Tally, p: &S, g: Vec<Sym>) -> Result<Vec<Sym>, Error> {
    if past() {
        return Ok(g);
    }
    let key = p.id(cx).map(|id| (k.to_string(), id, format!("{:?}", g.iter().map(Sym::show).collect::<Vec<_>>())));
    if let Some(v) = key.as_ref().and_then(|k| MEMO.with(|m| m.borrow().get(k).cloned())) {
        MEMO_HITS.with(|h| h.set(h.get() + 1));
        return Ok(v);
    }
    if !t.take() {
        return Ok(g);
    }
    let out = run_fast(cx, p, g)?;
    if let Some(k) = key {
        MEMO.with(|m| m.borrow_mut().insert(k, out.clone()));
    }
    Ok(out)
}

pub fn skip<T>(x: T) -> T {
    x
}

pub fn alt<A>(k: u64, p: TailParam<A>, q: TailParam<A>, x: A) -> Tail<A> {
    match k % 2 {
        1 => p.on(x),
        _ => q.on(x),
    }
}

fn past() -> bool {
    let Some(g) = TIME_LIMIT.with(Cell::get) else { return false };
    let Some(at) = g.word().filter(|at| *at != UNLIMITED) else { return false };
    clock_ns() >= at.saturating_mul(1_000_000)
}

fn start(s: &Start) {
    static NAMES: LazyLock<[Full; 3]> = LazyLock::new(|| ["toy.time_limit", "toy.mode", "toy.budget"].map(Full::of_text));
    let [time_limit, mode, budget] = *NAMES;
    TIME_LIMIT.with(|t| t.set(s.global(time_limit)));
    MODE.with(|m| m.set(s.global(mode)));
    BUDGET.with(|b| b.set(s.global(budget)));
    MEMO.with(|m| m.borrow_mut().clear());
    FAST_CALLS.with(|f| f.set(0));
    MEMO_HITS.with(|h| h.set(0));
}

/// The library `toy`: the sources `sym`, which every program opens, and `toy`.
pub fn library() -> Library {
    let mut l = Library::new("toy");
    l.source("sym", include_str!("sym.tn"), "the toy host's element type");
    l.source("toy", include_str!("toy.tn"), "the toy host's library");
    l.opens("sym");
    l.foreign::<Sym>(tenon_lang::rust_path!(Sym)).foreign::<Tally>(tenon_lang::rust_path!(Tally));
    l.typed("sym.sym", typed!(sym));
    l.typed("toy.sym_of", typed!(sym_of));
    l.typed("sym.size", typed!(size));
    l.typed("sym.vowels", typed!(vowels));
    l.typed("sym.(eq sym).==", typed!(eq));
    l.typed("sym.(show sym).show", typed!(show_sym));
    l.typed("toy.(show tally).show", typed!(show_tally));
    l.typed("toy.shorter", typed!(shorter));
    l.typed("toy.low32", typed!(low32));
    l.typed("toy.byte_at", typed!(byte_at));
    l.typed("toy.total", typed!(total));
    l.typed("toy.scaled", typed!(scaled));
    l.typed("toy.upper", typed!(upper));
    l.typed("toy.caps", typed!(caps));
    l.typed("toy.trim", typed!(trim));
    l.typed("toy.clip", typed!(clip));
    l.typed("toy.drop_first", typed!(drop_first));
    l.typed("toy.chars", typed!(chars));
    l.typed("toy.new_tally", typed!(new_tally));
    l.typed("toy.tally", typed!(tally));
    l.typed("toy.left", typed!(left));
    l.typed("toy.fast_calls", typed!(fast_calls));
    l.typed("toy.memo_hits", typed!(memo_hits));
    l.typed("toy.mode_seen", typed!(mode_seen));
    l.typed("toy.budget_seen", typed!(budget_seen));
    l.typed("toy.scopes", typed!(scopes));
    l.typed("toy.on_chars", typed!(on_chars::<Syms>));
    l.typed("toy.best", typed!(best::<Syms>));
    l.typed("toy.retry", typed!(retry::<RunCond<Vec<Sym>>, Syms, Syms>));
    l.typed("toy.relate", typed!(relate::<Syms>));
    l.typed("toy.scope", typed!(scope::<Syms>));
    l.typed("toy.tag", typed!(tag::<Syms>));
    l.typed("toy.counted", typed!(counted::<Syms>));
    l.typed("toy.memo", typed!(memo::<Syms>));
    l.typed("toy.skip", typed!(skip::<Value>));
    l.typed("toy.alt", typed!(alt::<Value>));
    l.on_start(start);
    l
}
