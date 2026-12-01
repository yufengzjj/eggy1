//! The global variables of the runs on a thread: their positions, kinds and types, their
//! values, dynamically scoped by shallow binding, and the deadline.

use super::eval::Value;
use super::source::prelude_names;
use super::types::Ty;

/// Which variable it is, which decides how a binding combines with the outer ones.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum VarKind {
    /// The deadline, the variable a registered source defines `@deadline` (`time.time_limit`):
    /// a time in ms of `epoch_ns`, the largest word for none; a binding is never later than
    /// the outer one.
    Deadline,
    /// Any other variable a source file defines.
    Global,
}

/// The position of the deadline, which `@timed` calls compare the clock with.
pub const DEADLINE: usize = 0;

/// The module and name of the deadline and its type, which the item `@deadline NAME = VALUE` of a
/// registered source gives.
static DEADLINE_VAR: std::sync::OnceLock<(&'static str, &'static str)> = std::sync::OnceLock::new();
static DEADLINE_TYPE: std::sync::OnceLock<Ty> = std::sync::OnceLock::new();

/// Makes the variable of the full name `f` the deadline; an error where another one is.
pub(crate) fn declare_deadline(f: &str) -> Result<(), String> {
    let (m, n) = super::names::split(intern(f));
    let (dm, dn) = *DEADLINE_VAR.get_or_init(|| (m, n));
    match (dm, dn) == (m, n) {
        true => Ok(()),
        false => Err(format!("the deadline is {}; a program has one", super::names::full(dm, dn))),
    }
}

/// Records `t`, the type of the definition of the deadline, which a word carries.
pub(crate) fn deadline_type(t: Ty) -> Result<(), String> {
    match &t {
        Ty::Foreign(e, _) if e.ty().carrier == super::rep::Carrier::Word => {
            let _ = DEADLINE_TYPE.set(t);
            Ok(())
        }
        t => Err(format!("{} is the deadline, a time held in a word; found {t}", var(DEADLINE).shown())),
    }
}

/// The position of the first variable the source files define besides the deadline.
const FIRST: usize = DEADLINE + 1;

/// A variable of the runs on this thread: the deadline, or one the source files define.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Var {
    pub name: &'static str,
    pub module: &'static str,
    pub kind: VarKind,
}

impl Var {
    /// `MODULE.NAME`.
    pub fn full(&self) -> String {
        super::names::full(self.module, self.name)
    }

    /// The name as the parse under way writes it (`names::shown`).
    pub fn shown(&self) -> String {
        super::names::shown(self.module, self.name)
    }
}

/// The largest word: the deadline that sets no limit, and the value of every variable until it
/// is assigned.
pub const INF: u64 = u64::MAX;

/// The kind of the variable at position `i`.
pub fn kind(i: usize) -> VarKind {
    if i == DEADLINE { VarKind::Deadline } else { VarKind::Global }
}

/// The modules and names of the variables past the deadline, in the order the source files
/// first defined them in this process; each keeps its position.
static GLOBALS: std::sync::RwLock<Vec<(&'static str, &'static str)>> = std::sync::RwLock::new(Vec::new());

/// The position in `GLOBALS` of each full name.
static GLOBAL_INDEX: std::sync::LazyLock<std::sync::RwLock<super::host::FastMap<&'static str, usize>>> = std::sync::LazyLock::new(Default::default);

/// The variable at position `i`.
pub fn var(i: usize) -> Var {
    let (module, name) = if i == DEADLINE { DEADLINE_VAR.get().copied().unwrap_or(("", "")) } else { GLOBALS.read().unwrap()[i - FIRST] };
    Var { name, module, kind: kind(i) }
}

/// What a parse defines that its later items and the runs of its program read: the variables
/// the source files define, by position, the types of those past the deadline (by position
/// less `FIRST`; `None` until the check of a definition gives one), and the modules
/// (`names::Space`).
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Parsed {
    pub vars: Vec<usize>,
    pub types: Vec<Option<Ty>>,
    pub space: super::names::Space,
}

thread_local! {
    /// What the parse under way on this thread defines (`Compiled::globals`), while one is.
    pub(crate) static PARSED: std::cell::RefCell<Option<Parsed>> = const { std::cell::RefCell::new(None) };
}

/// The position of the variable the name `w` stands for (`names::resolve`) where the source
/// files of the parse under way, else the prelude, define it.
pub fn var_index(w: &str) -> Option<usize> {
    defaults_read();
    let i = position(&super::names::resolve(w)?)?;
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
    if i == DEADLINE {
        return DEADLINE_TYPE.get().cloned();
    }
    let k = i - FIRST;
    match PARSED.with(|p| p.borrow().as_ref().map(|g| g.types.get(k).cloned().flatten())) {
        Some(t) => t,
        None => prelude_names().types.get(k).cloned().flatten(),
    }
}

/// Records `t` as the type of the variable at `i`, past the deadline, in the parse under way.
pub(crate) fn set_type(i: usize, t: Ty) {
    super::names::parsed_mut(|p| {
        let k = i - FIRST;
        if p.types.len() <= k {
            p.types.resize(k + 1, None);
        }
        p.types[k] = Some(t);
    });
}

/// The position of the variable of the full name `f`, defined or not.
pub(crate) fn position(f: &str) -> Option<usize> {
    fixed_position(f).or_else(|| global_position(f))
}

/// The position of the deadline where `f` is its full name.
pub(crate) fn fixed_position(f: &str) -> Option<usize> {
    DEADLINE_VAR.get().is_some_and(|(m, n)| super::names::is_full(f, m, n)).then_some(DEADLINE)
}

/// The position of the variable past the deadline of the full name `f`, whichever source file
/// defined it.
fn global_position(f: &str) -> Option<usize> {
    Some(*GLOBAL_INDEX.read().unwrap().get(f)? + FIRST)
}

/// Whether the parse under way has defined the variable of the full name `f`.
pub(crate) fn parsed_defines(f: &str) -> bool {
    let Some(i) = position(f) else { return false };
    PARSED.with(|p| p.borrow().as_ref().is_some_and(|g| g.vars.contains(&i)))
}

/// `f` with what `globals` holds defined, as a parse that defines it sees it; `f` may add more.
pub(crate) fn parsing<R>(globals: &mut Parsed, f: impl FnOnce() -> R) -> R {
    super::names::forget_all();
    let outer = PARSED.with(|p| p.replace(Some(std::mem::take(globals))));
    let r = f();
    super::names::forget_all();
    *globals = PARSED.with(|p| p.replace(outer)).unwrap_or_default();
    r
}

/// Records the variable at `i` as defined by the parse under way, in its module.
pub(crate) fn define(i: usize) {
    let v = var(i);
    super::names::parsed_mut(|p| {
        p.vars.push(i);
        p.space.define(v.module, v.name);
    });
}

/// The position of a variable past the deadline of the full name `f`, given one when it has
/// none, and recorded as defined by the parse under way.
pub(crate) fn global_slot(f: &str) -> usize {
    let i = {
        let mut g = GLOBALS.write().unwrap();
        let mut index = GLOBAL_INDEX.write().unwrap();
        match index.get(f) {
            Some(i) => FIRST + i,
            None => {
                let full = intern(f);
                index.insert(full, g.len());
                g.push(super::names::split(full));
                FIRST + g.len() - 1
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
    defaults_read();
    let globals = GLOBALS.read().unwrap();
    let mut defined = vec![false; FIRST + globals.len()];
    let mut mark = |g: &[usize]| g.iter().for_each(|i| defined[*i] = true);
    PARSED.with(|p| match p.borrow().as_ref() {
        Some(g) => mark(&g.vars),
        None => mark(&prelude_names().vars),
    });
    let name = |i: usize| if i == DEADLINE { var(DEADLINE).name } else { globals[i - FIRST].1 };
    (0..defined.len()).filter(|i| defined[*i]).map(name).collect()
}

thread_local! {
    /// The current value of the deadline. Shallow binding, for it and the others: `bind` keeps
    /// the outer value in the innermost scope of `FRAMES`, which puts it back when it ends.
    static DEADLINE_AT: std::cell::Cell<u64> = const { std::cell::Cell::new(INF) };
    /// The current values of the variables past the deadline, by position less `FIRST`; `inf`
    /// past the end.
    static GLOBAL_VALS: std::cell::RefCell<Vec<Value>> = const { std::cell::RefCell::new(Vec::new()) };
    /// The scopes under way, innermost last: each variable bound there and its value outside.
    static FRAMES: std::cell::RefCell<Vec<Vec<(usize, Value)>>> = const { std::cell::RefCell::new(Vec::new()) };
    /// How many times a global variable was given a value (`version`).
    static VERSION: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// A number that changes whenever a global variable is given a value (an assignment, a binding,
/// a scope putting one back, the Rust code setting one): every global variable has the same
/// value while it is the same.
pub(crate) fn version() -> u64 {
    VERSION.with(|v| v.get())
}

/// The value of variable `i`, which holds a number; `inf` where it holds none.
pub fn get(i: usize) -> u64 {
    if i == DEADLINE {
        return DEADLINE_AT.with(|v| v.get());
    }
    GLOBAL_VALS.with(|g| match g.borrow().get(i - FIRST) {
        Some(Value::Word(n)) => *n,
        Some(_) => unreachable!("a global variable read as a number holds another value"),
        None => INF,
    })
}

/// The value of variable `i`.
pub fn value(i: usize) -> Value {
    if i == DEADLINE {
        return Value::Word(DEADLINE_AT.with(|v| v.get()));
    }
    GLOBAL_VALS.with(|g| g.borrow().get(i - FIRST).cloned().unwrap_or(Value::Word(INF)))
}

/// Sets variable `i` outside any binding: a scope that binds it later restores this value.
pub fn set(i: usize, v: u64) {
    set_value(i, Value::Word(v));
}

/// `set` for a value of any type; the deadline holds a number.
pub fn set_value(i: usize, v: Value) {
    VERSION.with(|n| n.set(n.get() + 1));
    if i != DEADLINE {
        GLOBAL_VALS.with(|g| {
            let mut g = g.borrow_mut();
            let k = i - FIRST;
            if k >= g.len() {
                g.resize(k + 1, Value::Word(INF));
            }
            g[k] = v;
        });
        return;
    }
    let Value::Word(v) = v else { unreachable!("{} holds a number", var(i).full()) };
    DEADLINE_AT.with(|a| a.set(v));
}

/// Binds variable `i` to `v` in the innermost scope (`in_scope`) until it ends; a deadline no
/// later than the outer one.
pub fn bind(i: usize, v: Value) {
    let new = FRAMES.with(|f| {
        let mut f = f.borrow_mut();
        let Some(frame) = f.last_mut() else { return v };
        let outer = match frame.iter().position(|e| e.0 == i) {
            Some(s) => frame[s].1.clone(),
            None => {
                let cur = value(i);
                frame.push((i, cur.clone()));
                cur
            }
        };
        match (kind(i), v, outer) {
            (VarKind::Deadline, Value::Word(v), Value::Word(outer)) => Value::Word(v.min(outer)),
            (_, v, _) => v,
        }
    });
    set_value(i, new);
}

/// `f` as a scope: the variables bound inside it are back after.
pub fn in_scope<R>(f: impl FnOnce() -> R) -> R {
    FRAMES.with(|fr| fr.borrow_mut().push(Vec::new()));
    let r = f();
    let frame = FRAMES.with(|fr| fr.borrow_mut().pop()).unwrap_or_default();
    for (i, old) in frame {
        set_value(i, old);
    }
    r
}

/// Nanoseconds since the first call in the process; `DEADLINE` holds a time in ms of it.
pub fn epoch_ns() -> u64 {
    static EPOCH: std::sync::LazyLock<std::time::Instant> = std::sync::LazyLock::new(std::time::Instant::now);
    EPOCH.elapsed().as_nanos() as u64
}

/// `s` for as long as the program runs: the name of a variable a source file defines.
pub(crate) fn intern(s: &str) -> &'static str {
    static NAMES: std::sync::Mutex<Vec<&'static str>> = std::sync::Mutex::new(Vec::new());
    let mut names = NAMES.lock().unwrap();
    if let Some(n) = names.iter().find(|n| **n == s) {
        return n;
    }
    let n: &'static str = Box::leak(s.to_string().into_boxed_str());
    names.push(n);
    n
}
