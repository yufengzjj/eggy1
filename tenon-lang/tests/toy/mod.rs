//! The toy host of the language's tests: the library `toy`, with the element type `sym` (module
//! `sym`, which every program opens) and the module `toy` (`(import "toy")`): a budget type
//! `tally`, built-ins taking functions, the library state and a time limit. It uses only the
//! public interface of `tenon_lang`.

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;
use tenon_lang::{Call, Error, Foreign, Fun, Global, INF, Library, NativeFn, Obj, Sig, Start, Value, clock_ns, native};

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
            INF => "tally(inf)".into(),
            n => format!("tally({n})"),
        }
    }
}

/// The scopes a call is in, the library's state.
struct Depth(u64);

thread_local! {
    static TIME_LIMIT: Cell<Option<Global>> = const { Cell::new(None) };
    static MEMO: RefCell<HashMap<(String, u64, String), Value>> = RefCell::new(HashMap::new());
    static FAST_CALLS: Cell<u64> = const { Cell::new(0) };
}

fn sym(s: &str) -> Sym {
    Sym(s.into())
}

fn size(s: &Sym) -> usize {
    s.0.chars().count()
}

fn vowels(s: &Sym) -> usize {
    s.0.chars().filter(|c| "aeiouAEIOU".contains(*c)).count()
}

fn eq(x: &Sym, y: &Sym) -> bool {
    x.same(y)
}

fn show_sym(s: &Sym) -> String {
    s.show()
}

fn show_tally(t: &Tally) -> String {
    t.show()
}

fn upper(s: &Sym) -> Sym {
    Sym(s.0.to_uppercase().into())
}

fn caps(n: usize, s: &Sym) -> Sym {
    let (head, tail): (String, String) = (s.0.chars().take(n).collect(), s.0.chars().skip(n).collect());
    Sym(format!("{}{tail}", head.to_uppercase()).into())
}

fn trim(n: usize, s: &Sym) -> Sym {
    Sym(s.0.chars().take(n).collect::<String>().into())
}

fn clip(t: &Tally, s: &Sym) -> Sym {
    trim(usize::try_from(t.left()).unwrap_or(usize::MAX), s)
}

fn drop_first(s: &Sym) -> Option<Sym> {
    let mut c = s.0.chars();
    c.next().map(|_| Sym(c.as_str().into()))
}

fn chars(s: &Sym) -> Vec<Sym> {
    s.0.chars().map(|c| Sym(c.to_string().into())).collect()
}

fn new_tally(n: u64) -> Tally {
    Tally(Rc::new(Node { left: Cell::new(n), from: None }))
}

fn tally(n: u64, from: &Tally) -> Tally {
    Tally(Rc::new(Node { left: Cell::new(n.min(from.left())), from: Some(from.0.clone()) }))
}

fn left(t: &Tally) -> u64 {
    t.left()
}

fn fast_calls() -> u64 {
    FAST_CALLS.with(Cell::get)
}

fn of_sym(v: &Value) -> &Sym {
    match v {
        Value::Obj(o) => o.get::<Sym>().expect("a symbol"),
        _ => unreachable!("a symbol"),
    }
}

fn best(c: &Call, g: Value) -> Result<Value, Error> {
    let k = c.arg::<usize>(0);
    let mut out: Vec<Value> = Vec::new();
    for i in 1..c.arg_count() {
        for v in c.run(i, g.clone())?.into_elems() {
            if !out.iter().any(|o| o.same(&v)) {
                out.push(v);
            }
        }
    }
    out.sort_by_key(|v| size(of_sym(v)));
    out.truncate(k.max(1));
    Ok(Value::Seq(out))
}

fn on_chars(c: &Call, s: Value) -> Result<Value, Error> {
    let cs = chars(of_sym(&s)).into_iter().map(|c| Value::Obj(Obj::new(c))).collect();
    let out = c.run(0, Value::Seq(cs))?;
    Ok(Value::Obj(Obj::new(Sym(out.elems().iter().map(|v| of_sym(v).0.to_string()).collect::<String>().into()))))
}

fn retry(c: &Call, g: Value) -> Result<Value, Error> {
    let out = c.run(1, g.clone())?;
    if !c.holds(0, &out) {
        return Ok(out);
    }
    let again = c.run(2, g)?;
    let take = match (again.elems().first(), out.elems().first()) {
        (Some(b), Some(a)) => size(of_sym(b)) <= size(of_sym(a)),
        (b, _) => b.is_some(),
    };
    Ok(if take { again } else { out })
}

fn relate(c: &Call, s: Value) -> Result<Value, Error> {
    let (a, b) = c.arg::<(usize, usize)>(1);
    let cut = trim(a.saturating_add(b), &clip(c.arg::<&Tally>(0), of_sym(&s)));
    let cs = chars(&cut).into_iter().map(|c| Value::Obj(Obj::new(c))).collect();
    let out = c.run(2, Value::Seq(cs))?;
    Ok(Value::Obj(Obj::new(Sym(out.elems().iter().map(|v| of_sym(v).0.to_string()).collect::<String>().into()))))
}

fn scope(c: &Call, g: Value) -> Result<Value, Error> {
    let d = c.state::<Depth>().map_or(0, |d| d.0);
    c.with_state(Rc::new(Depth(d + 1)), || c.run(0, g))
}

fn scopes(c: &Call) -> u64 {
    c.state::<Depth>().map_or(0, |d| d.0)
}

fn counted(c: &Call, g: Value) -> Result<Value, Error> {
    let out = c.run(0, g)?;
    let n = out.elems().len() as u64;
    Ok(Value::Tuple(Rc::new([out, Value::Word(n)])))
}

/// `p` on `g`: where its body is `caps` mapped over the list, `caps` called here directly.
fn run_fast(p: &Fun, g: Value) -> Result<Value, Error> {
    let direct = p.native().filter(|n| {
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
            Value::Seq(g.elems().iter().map(|v| Value::Obj(Obj::new(caps(k, of_sym(v))))).collect())
        }),
        None => p.call(g),
    }
}

fn memo(c: &Call, g: Value) -> Result<Value, Error> {
    let p = Fun::of(c, 2);
    let key = p.id().map(|id| (c.arg::<&str>(0).to_string(), id, format!("{:?}", g.elems().iter().map(|v| of_sym(v).show()).collect::<Vec<_>>())));
    if let Some(v) = key.as_ref().and_then(|k| MEMO.with(|m| m.borrow().get(k).cloned())) {
        return Ok(v);
    }
    let t = c.arg::<&Tally>(1);
    if !t.take() {
        return Ok(g);
    }
    let out = run_fast(&p, g)?;
    if let Some(k) = key {
        MEMO.with(|m| m.borrow_mut().insert(k, out.clone()));
    }
    Ok(out)
}

fn past() -> bool {
    let Some(g) = TIME_LIMIT.with(Cell::get) else { return false };
    let at = g.word();
    at != INF && clock_ns() >= at.saturating_mul(1_000_000)
}

/// The built-ins that give their last parameter back past the time limit.
const TIMED: [&str; 13] = ["upper", "caps", "trim", "clip", "drop_first", "chars", "on_chars", "best", "retry", "relate", "scope", "tag", "memo"];

/// `f`, which past the time limit gives its last parameter as the value of `sig`'s result.
fn timed(sig: &'static Sig, f: NativeFn) -> NativeFn {
    let last = sig.last.as_ref().expect("a timed built-in takes a last parameter").ty.clone();
    let give: fn(Value) -> Value = match &sig.result {
        r if *r == last => |x| x,
        r if r.opt_of() == Some(&last) => Value::some,
        _ => |x| Value::Seq(vec![x]),
    };
    NativeFn::new(move |c, x| match past() {
        true => Ok(give(x.value())),
        false => f.call(c, x),
    })
}

fn start(s: &Start) {
    TIME_LIMIT.with(|t| t.set(s.global("toy.time_limit")));
}

/// The library `toy`: the sources `sym`, which every program opens, and `toy`.
pub fn library() -> Library {
    let mut l = Library::new("toy");
    l.source("sym", include_str!("sym.tn"), "the toy host's element type");
    l.source("toy", include_str!("toy.tn"), "the toy host's library");
    l.opens("sym");
    l.foreign::<Sym>(tenon_lang::rust_path!(Sym)).foreign::<Tally>(tenon_lang::rust_path!(Tally));
    l.func("sym.sym", native!(sym));
    l.func("sym.size", native!(size));
    l.func("sym.vowels", native!(vowels));
    l.func("sym.(eq sym).==", native!(eq));
    l.func("sym.(show sym).show", native!(show_sym));
    l.func("toy.(show tally).show", native!(show_tally));
    l.func("toy.upper", native!(upper));
    l.func("toy.caps", native!(caps));
    l.func("toy.trim", native!(trim));
    l.func("toy.clip", native!(clip));
    l.func("toy.drop_first", native!(drop_first));
    l.func("toy.chars", native!(chars));
    l.func("toy.new_tally", native!(new_tally));
    l.func("toy.tally", native!(tally));
    l.func("toy.left", native!(left));
    l.func("toy.fast_calls", native!(fast_calls));
    l.native("toy.scopes", NativeFn::of_call(scopes));
    l.native("toy.on_chars", NativeFn::owned(on_chars));
    l.native("toy.best", NativeFn::owned(best));
    l.native("toy.retry", NativeFn::owned(retry));
    l.native("toy.relate", NativeFn::owned(relate));
    l.native("toy.scope", NativeFn::owned(scope));
    l.native("toy.tag", NativeFn::owned(|c, g| c.run(1, g)));
    l.native("toy.counted", NativeFn::owned(counted));
    l.native("toy.memo", NativeFn::owned(memo));
    l.native("toy.skip", NativeFn::owned(|_, x| Ok(x)));
    l.native("toy.alt", NativeFn::tail(|c, x| Ok((if c.arg::<u64>(0) % 2 == 1 { 1 } else { 2 }, x.value()))));
    l.around(|sig, f| match TIMED.contains(&sig.name.as_str()) {
        true => timed(sig, f),
        false => f,
    });
    l.on_start(start);
    l
}
