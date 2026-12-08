//! The global variables of the runs on a thread: their positions and types, their values,
//! dynamically scoped by shallow binding.

use super::eval::Value;
use crate::parse::source::prelude_names;
use crate::sym::{Full, Sym};
use crate::types::Ty;

/// A variable of the runs on this thread, one the source files define.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Var {
    pub name: Sym,
    pub module: Sym,
}

impl Var {
    /// `MODULE.NAME`.
    pub fn full(&self) -> Full {
        Full::new(self.module, self.name)
    }

    /// The name as the parse under way writes it (`names::shown`).
    pub fn shown(&self) -> String {
        crate::parse::names::shown(self.module, self.name)
    }
}

/// The modules and names of the variables, in the order the source files first defined them in
/// this process; each keeps its position.
static GLOBALS: std::sync::RwLock<Vec<Full>> = std::sync::RwLock::new(Vec::new());

/// The position in `GLOBALS` of each full name.
type Index = std::sync::RwLock<crate::hash::FastMap<Full, usize>>;
static GLOBAL_INDEX: std::sync::LazyLock<Index> = std::sync::LazyLock::new(Default::default);

/// The variable at position `i`.
pub fn var(i: usize) -> Var {
    let f = GLOBALS.read().unwrap()[i];
    Var { name: f.name, module: f.module }
}

/// What a parse defines that its later items and the runs of its program read: the variables
/// the source files define, by position, their types (by position; `None` until the check of a
/// definition gives one), and the modules (`names::Space`).
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Parsed {
    pub vars: Vec<usize>,
    pub types: std::sync::Arc<Vec<Option<Ty>>>,
    pub space: crate::parse::names::Space,
    /// The literals the program converts when it starts, by number, in the order first read.
    pub(crate) literals: std::sync::Arc<Vec<crate::sema::ast::Literal>>,
    /// The numbers of the literals by a hash of their function and text.
    literal_at: std::sync::Arc<crate::hash::FastMap<u64, Vec<usize>>>,
}

/// The number of the literal `callee` converts from `text` to a value of `ty` in the parse under
/// way, which it records where it is new.
pub(crate) fn literal_id(text: &str, callee: Full, ty: &Ty) -> usize {
    use std::hash::BuildHasher;
    let key = std::hash::BuildHasherDefault::<crate::hash::FastHasher>::default().hash_one((callee, text));
    crate::parse::names::parsed_mut(|p| {
        let at = p.literal_at.get(&key).and_then(|is| is.iter().copied().find(|&i| *p.literals[i].text == *text && p.literals[i].callee == callee && p.literals[i].ty == *ty));
        match at {
            Some(i) => i,
            None => {
                let ls = std::sync::Arc::make_mut(&mut p.literals);
                ls.push(crate::sema::ast::Literal { text: text.into(), callee, ty: ty.clone() });
                let i = ls.len() - 1;
                std::sync::Arc::make_mut(&mut p.literal_at).entry(key).or_default().push(i);
                i
            }
        }
    })
}

thread_local! {
    /// What the parse under way on this thread defines (`Compiled::globals`), while one is.
    pub(crate) static PARSED: std::cell::RefCell<Option<Parsed>> = const { std::cell::RefCell::new(None) };
}

/// The position of the variable the name `w` stands for (`names::resolve`) where the source
/// files of the parse under way, else the prelude, define it.
pub fn var_index(w: Sym) -> Option<usize> {
    defaults_read();
    let i = position(crate::parse::names::resolve(w)?)?;
    is_defined(i).then_some(i)
}

/// Whether the parse under way, else the prelude, defines the variable at `i`.
pub(crate) fn is_defined(i: usize) -> bool {
    match PARSED.with(|p| p.borrow().as_ref().map(|g| g.vars.contains(&i))) {
        Some(found) => found,
        None => prelude_names().vars.contains(&i),
    }
}

/// The type of the variable at `i` where the parse under way, else the prelude, gives it one.
pub(crate) fn type_of(i: usize) -> Option<Ty> {
    match PARSED.with(|p| p.borrow().as_ref().map(|g| g.types.get(i).cloned().flatten())) {
        Some(t) => t,
        None => prelude_names().types.get(i).cloned().flatten(),
    }
}

/// Records `t` as the type of the variable at `i` in the parse under way.
pub(crate) fn set_type(i: usize, t: Ty) {
    crate::parse::names::parsed_mut(|p| {
        let types = std::sync::Arc::make_mut(&mut p.types);
        if types.len() <= i {
            types.resize(i + 1, None);
        }
        types[i] = Some(t);
    });
}

/// The position of the variable of the full name `f`, defined or not, whichever source file
/// defined it.
pub(crate) fn position(f: Full) -> Option<usize> {
    GLOBAL_INDEX.read().unwrap().get(&f).copied()
}

/// Whether the parse under way has defined the variable of the full name `f`.
pub(crate) fn parsed_defines(f: Full) -> bool {
    let Some(i) = position(f) else { return false };
    PARSED.with(|p| p.borrow().as_ref().is_some_and(|g| g.vars.contains(&i)))
}

/// `f` with what `globals` holds defined, as a parse that defines it sees it; `f` may add more.
pub(crate) fn parsing<R>(globals: &mut Parsed, f: impl FnOnce() -> R) -> R {
    crate::parse::names::forget_all();
    let outer = PARSED.with(|p| p.replace(Some(std::mem::take(globals))));
    let r = f();
    crate::parse::names::forget_all();
    *globals = PARSED.with(|p| p.replace(outer)).unwrap_or_default();
    r
}

/// Records the variable at `i` as defined by the parse under way, in its module.
pub(crate) fn define(i: usize) {
    let v = var(i);
    crate::parse::names::parsed_mut(|p| {
        p.vars.push(i);
        p.space.define(v.module, v.name);
    });
}

/// The position of the variable of the full name `f`, given one when it has
/// none, and recorded as defined by the parse under way.
pub(crate) fn global_slot(f: Full) -> usize {
    let i = {
        let mut g = GLOBALS.write().unwrap();
        let mut index = GLOBAL_INDEX.write().unwrap();
        match index.get(&f) {
            Some(i) => *i,
            None => {
                index.insert(f, g.len());
                g.push(f);
                g.len() - 1
            }
        }
    };
    define(i);
    i
}

/// Outside a parse, the variables the prelude defines read first, as `var_index` finds them.
fn defaults_read() {
    if PARSED.with(|p| p.borrow().is_none()) {
        prelude_names();
    }
}

/// The names of all variables `var_index` finds, in order.
pub fn var_names() -> Vec<&'static str> {
    defined_vars().into_iter().map(|v| v.name.as_str()).collect()
}

/// The variables the parse under way, else the prelude, defines, in the order of their
/// positions.
pub(crate) fn defined_vars() -> Vec<Var> {
    defaults_read();
    let globals = GLOBALS.read().unwrap();
    let mut defined = vec![false; globals.len()];
    let mut mark = |g: &[usize]| g.iter().for_each(|i| defined[*i] = true);
    PARSED.with(|p| match p.borrow().as_ref() {
        Some(g) => mark(&g.vars),
        None => mark(&prelude_names().vars),
    });
    let at = globals.iter().zip(defined).filter(|(_, d)| *d);
    at.map(|(f, _)| Var { name: f.name, module: f.module }).collect()
}

thread_local! {
    /// The current values of the variables, by position. Shallow binding:
    /// `bind` keeps the outer value in `SAVED` for the innermost scope, which puts it back when
    /// it ends.
    static GLOBAL_VALS: std::cell::RefCell<Vec<Value>> = const { std::cell::RefCell::new(Vec::new()) };
    /// The variables bound in the scopes under way and their values outside, innermost last, each
    /// with the depth of its scope.
    static SAVED: std::cell::RefCell<Vec<(u32, usize, Value)>> = const { std::cell::RefCell::new(Vec::new()) };
    /// The depth of the scope of the last entry of `SAVED`, 0 for none.
    static TOP: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
    /// By variable, the depth of the scope `SAVED` last kept its value for, 0 for none: the
    /// scope under way at that depth has kept it. A scope that ends sets those it kept to 0.
    static KEPT: std::cell::RefCell<Vec<u32>> = const { std::cell::RefCell::new(Vec::new()) };
    /// How many scopes are under way.
    static DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
    /// How many times a global variable was given a value (`version`).
    static VERSION: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// The scopes ending now end for a call in tail position (`leaving_for_tail_call`).
    static TAIL_CALL: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// A number that changes whenever a global variable is given a value (an assignment, a binding,
/// a scope putting one back, the Rust code setting one): every global variable has the same
/// value while it is the same.
pub(crate) fn version() -> u64 {
    VERSION.with(|v| v.get())
}

/// The number variable `i` holds; `None` where it holds none.
pub fn get(i: usize) -> Option<u64> {
    GLOBAL_VALS.with(|g| match g.borrow().get(i) {
        Some(Value::Word(n)) => Some(*n),
        _ => None,
    })
}

/// The value of variable `i`, a placeholder where it holds none.
pub fn value(i: usize) -> Value {
    GLOBAL_VALS.with(|g| g.borrow().get(i).cloned().unwrap_or(Value::Nothing))
}

/// Binds variable `i` to `v` in the innermost scope (`in_scope`) until it ends.
pub fn bind(i: usize, v: Value) {
    let d = DEPTH.with(|d| d.get());
    let keeps = d > 0 && (TOP.with(|t| t.get()) < d || KEPT.with(|k| k.borrow().get(i) != Some(&d)));
    VERSION.with(|n| n.set(n.get() + 1));
    let old = GLOBAL_VALS.with(|g| {
        let mut g = g.borrow_mut();
        if i >= g.len() {
            g.resize(i + 1, Value::Nothing);
        }
        std::mem::replace(&mut g[i], v)
    });
    if keeps {
        SAVED.with(|s| s.borrow_mut().push((d, i, old)));
        TOP.with(|t| t.set(d));
        mark(i, d);
    }
}

/// Records in `KEPT` that the scope at depth `d` keeps the value of variable `i`.
fn mark(i: usize, d: u32) {
    KEPT.with(|k| {
        let mut k = k.borrow_mut();
        if i >= k.len() {
            k.resize(i + 1, 0);
        }
        k[i] = d;
    });
}

/// `f` as a scope: the variables bound inside it are back after.
#[inline]
pub fn in_scope<R>(f: impl FnOnce() -> R) -> R {
    let d = DEPTH.with(|d| {
        d.set(d.get() + 1);
        d.get()
    });
    let r = f();
    DEPTH.with(|x| x.set(d - 1));
    if TOP.with(|t| t.get()) >= d {
        end_scope(d);
    }
    r
}

/// Ends the scope at depth `d`, which has bindings: puts back the values they hid, or, where it
/// ends for a call in tail position, hands them to the scope around it, which keeps the oldest
/// value of each variable, so the rounds of a body keep one per variable however often they bind.
#[inline(never)]
fn end_scope(d: u32) {
    if !TAIL_CALL.with(|t| t.get()) {
        VERSION.with(|n| n.set(n.get() + 1));
        SAVED.with(|s| {
            KEPT.with(|k| {
                GLOBAL_VALS.with(|g| {
                    let (mut s, mut k, mut g) = (s.borrow_mut(), k.borrow_mut(), g.borrow_mut());
                    while let Some((_, i, old)) = s.pop_if(|e| e.0 >= d) {
                        k[i] = 0;
                        g[i] = old;
                    }
                })
            })
        });
    } else {
        SAVED.with(|s| {
            let mut s = s.borrow_mut();
            let start = s.iter().rposition(|e| e.0 < d).map_or(0, |k| k + 1);
            let outer = s[..start].iter().rposition(|e| e.0 < d - 1).map_or(0, |k| k + 1);
            let inner: Vec<(u32, usize, Value)> = s.drain(start..).collect();
            for (_, i, old) in inner {
                mark(i, d - 1);
                if !s[outer..].iter().any(|e| e.1 == i) {
                    s.push((d - 1, i, old));
                }
            }
        });
    }
    TOP.with(|t| t.set(SAVED.with(|s| s.borrow().last().map_or(0, |e| e.0))));
}

/// The scopes that end from now until `left_for_tail_call` end for a call in tail position,
/// which runs in place of the body they are in (`Tail::Loop`): their bindings stay with the
/// scope of that body's rounds.
pub(crate) fn leaving_for_tail_call() {
    TAIL_CALL.with(|t| t.set(true));
}

/// The scopes end as usual again.
pub(crate) fn left_for_tail_call() {
    TAIL_CALL.with(|t| t.set(false));
}

/// `f` with `vals` as the values of the variables and no scope under way, so that its
/// assignments outside scopes stay; `vals` holds the values it leaves.
pub(crate) fn with_values<R>(vals: &mut Vec<Value>, f: impl FnOnce() -> R) -> R {
    let swap = |vals: &mut Vec<Value>, saved: &mut Vec<(u32, usize, Value)>, kept: &mut Vec<u32>, depth: &mut u32, top: &mut u32| {
        VERSION.with(|n| n.set(n.get() + 1));
        GLOBAL_VALS.with(|g| std::mem::swap(&mut *g.borrow_mut(), vals));
        SAVED.with(|s| std::mem::swap(&mut *s.borrow_mut(), saved));
        KEPT.with(|k| std::mem::swap(&mut *k.borrow_mut(), kept));
        DEPTH.with(|d| *depth = d.replace(*depth));
        TOP.with(|t| *top = t.replace(*top));
    };
    let (mut saved, mut kept, mut depth, mut top) = (Vec::new(), Vec::new(), 0, 0);
    swap(vals, &mut saved, &mut kept, &mut depth, &mut top);
    let r = f();
    swap(vals, &mut saved, &mut kept, &mut depth, &mut top);
    r
}
