//! The IR (`ir::lower`) made into closures: each function lowered and made on its first call,
//! its statements nested closures over a frame, each local of the IR that is stored at a place
//! of its own (`At`). A temporary read once by the next statements that read it is made part of
//! their code instead of stored. The closures of function arguments run in the frame they are
//! written in, reading it and binding only its cells; function values copy what they read.

use crate::host::builtins::{BUILTINS, Builtin, Impl, NativeFn};
use crate::host::call::{Call, IrArgs};
use crate::error::Error;
use super::eval::{Closure, Last, Run, Value, failed, no_word_of, scoped};
use crate::hash::FastMap;
use crate::ir::{self, Atom, Block, ClosureKind, Conv, DictExpr, FnDef, FnId, Form, IdRule, LocalId, LocalKind, ParamKind, Rhs, StmtKind, Tail, Ty};
use crate::sema::defs::Def;
use crate::sema::program::Compiled;
use crate::types::traits::{Dict, ImplDef, Trait, WhereDicts};
use std::cell::{Cell, RefCell};
use std::rc::Rc;
use std::sync::{Arc, Mutex, OnceLock};

type E = Box<dyn Fn(&mut Ctx) -> Result<Value, Error> + Send + Sync>;
pub(crate) type W = Box<dyn Fn(&mut Ctx) -> Result<u64, Error> + Send + Sync>;
type S = Box<dyn Fn(&mut Ctx) -> Result<(), Error> + Send + Sync>;
type R<T> = Result<T, String>;

/// The code made so far for a program (`Table`), made where it first runs.
#[derive(Default)]
pub(crate) struct Made(OnceLock<Arc<Table>>);

/// The code made for a program, its only owner: its functions by `FnId`, the methods that are
/// `def`s by implementation and place, and the code of the arguments of the call of a built-in a
/// function without parameters is (`NativeCode::Def`) by its definition and the built-in. Code
/// names other code by these numbers and keys, never holding it, so recursion makes no cycle;
/// a function value holds the table of its code.
#[derive(Default)]
pub(crate) struct Table {
    fns: Grown<FnCode>,
    methods: Keyed<(usize, usize), MethodCode>,
    vals: Keyed<(usize, usize), Option<NativeVals>>,
    /// A session put a definition in the place of one whose code it may hold: until then every
    /// `Target` runs the definition it was lowered with.
    redefined: std::sync::atomic::AtomicBool,
}

fn table(p: &Compiled) -> &Arc<Table> {
    p.made.0.get_or_init(Default::default)
}

const FIRST: u32 = 5;

/// Values by number, each set once and never moved: chunk `c` holds `2^(c + FIRST)` of them.
struct Grown<T> {
    chunks: [OnceLock<Box<[OnceLock<T>]>>; 28],
}

impl<T> Default for Grown<T> {
    fn default() -> Grown<T> {
        Grown { chunks: [const { OnceLock::new() }; 28] }
    }
}

impl<T> Grown<T> {
    #[inline]
    fn place(i: u32) -> (usize, usize) {
        let j = u64::from(i) + (1 << FIRST);
        let c = 63 - j.leading_zeros() - FIRST;
        (c as usize, (j - (1 << (c + FIRST))) as usize)
    }

    #[inline]
    fn get(&self, i: u32) -> Option<&T> {
        self.at(Self::place(i))
    }

    /// The value at the place `place` gives.
    #[inline]
    fn at(&self, (c, k): (usize, usize)) -> Option<&T> {
        self.chunks[c].get()?.get(k)?.get()
    }

    /// The value at `i`: `v` where none was set before.
    fn set(&self, i: u32, v: T) -> &T {
        let (c, k) = Self::place(i);
        let chunk = self.chunks[c].get_or_init(|| (0..1usize << (c as u32 + FIRST)).map(|_| OnceLock::new()).collect());
        chunk[k].get_or_init(|| v)
    }
}

/// Values by key, numbered in the order the keys are first asked for.
struct Keyed<K, T> {
    numbers: Mutex<FastMap<K, u32>>,
    values: Grown<T>,
}

impl<K, T> Default for Keyed<K, T> {
    fn default() -> Keyed<K, T> {
        Keyed { numbers: Mutex::new(FastMap::default()), values: Grown::default() }
    }
}

impl<K: std::hash::Hash + Eq, T> Keyed<K, T> {
    /// The number of `k` and its value, made by `make` where it is not yet.
    fn get_or_make<Er>(&self, k: K, make: impl FnOnce() -> Result<T, Er>) -> Result<(u32, &T), Er> {
        let i = {
            let mut numbers = self.numbers.lock().unwrap_or_else(|e| e.into_inner());
            let n = numbers.len() as u32;
            *numbers.entry(k).or_insert(n)
        };
        if let Some(v) = self.values.get(i) {
            return Ok((i, v));
        }
        let v = make()?;
        Ok((i, self.values.set(i, v)))
    }
}

impl Clone for Made {
    fn clone(&self) -> Made {
        Made::default()
    }
}

impl PartialEq for Made {
    fn eq(&self, _: &Made) -> bool {
        true
    }
}

impl std::fmt::Debug for Made {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str("Made")
    }
}

/// The code of the top level of `p`.
fn main_code(p: &Compiled) -> Result<FnCode, Error> {
    p.with_lowered(None, |fd, st| Cc::new(fd, st).function())?.map_err(Error::new)
}

/// The code of the function `f` of `p`, lowered and made where it is not yet.
fn function(p: &Compiled, f: FnId) -> Result<&FnCode, Error> {
    let t = table(p);
    if let Some(c) = t.fns.get(f) {
        return Ok(c);
    }
    let code = p.with_lowered(Some(f), |fd, st| Cc::new(fd, st).function())?.map_err(Error::new)?;
    Ok(t.fns.set(f, code))
}

/// Runs the top level of `p` (`run::execute_then`).
pub(crate) fn run_program<T>(p: &Compiled, max_depth: u32, f: impl FnOnce() -> T) -> Result<(super::run::Ran, T), Error> {
    crate::host::registry::start();
    super::eval::clear_failed();
    scoped(|| {
        let main = main_code(p)?;
        let env = Run::new(p, max_depth, literals(p)?);
        let v = with_frame(&main.size, |own, cells| main.body.run(&mut Ctx { own: own, v: &View { env: &env, table: table(p), plain: &[], cells: cells, fns: &[], dicts: None, next: None } }))?;
        failed().map_or(Ok(()), Err)?;
        let value = main.gives.then_some(v);
        let written = super::run::written(&env, value.as_ref(), p.shows.clone())?;
        Ok((super::run::Ran { value, written }, f()))
    })
}

/// The literals of `p`, each converted by the function its `(literal ...)` item names, in order.
pub(crate) fn literals(p: &Compiled) -> Result<Rc<[Value]>, Error> {
    let ls = &p.globals.literals;
    if ls.is_empty() {
        return Ok(Rc::from([]));
    }
    let env = Run::new(p, super::run::DEFAULT_MAX_DEPTH, Rc::from([]));
    ls.iter()
        .map(|l| convert(&env, l.callee, l.text.clone()).unwrap_or_else(|| Err(Error::new(format!("{} has no code to convert {}", l.callee, crate::parse::lexer::quoted(&l.text))))))
        .collect()
}

/// The value the function `callee` converts the literal `text` to; `None` where its code is not
/// installed.
fn convert(env: &Run, callee: crate::sym::Full, text: Arc<str>) -> Option<Result<Value, Error>> {
    match crate::host::builtins::builtin(callee).map(|b| b.imp.clone()) {
        Some(crate::host::builtins::Impl::Native(f)) => Some(f.call(&Call::of_ir(&NoFns, &[], env), Last::Own(Value::Str(Rc::new(text))))),
        _ => None,
    }
}

/// `convert` while a program is read, so that a literal the function refuses is an error there.
pub(crate) fn convert_now(callee: crate::sym::Full, text: &str) -> Option<Result<Value, Error>> {
    thread_local! {
        static EMPTY: Compiled = Compiled::default();
    }
    EMPTY.with(|p| convert(&Run::new(p, super::run::DEFAULT_MAX_DEPTH, Rc::from([])), callee, text.into()))
}

/// The method `m` of the implementation `imp`, a `def`, on the values `vals` (function values
/// for its function parameters) and `last`, `subs` the dictionaries of the implementation's
/// context: a call one level deeper.
pub(crate) fn run_method(env: &Run, imp: &Arc<ImplDef>, m: usize, subs: &Arc<[Dict]>, vals: &[Value], last: Value) -> Result<Value, Error> {
    call_method(env, table(env.passes), method_code(env.passes, imp, m)?.1, subs, vals, last)
}

/// `run_method` of the code `mc`, which `t` holds.
fn call_method(env: &Run, t: &Arc<Table>, mc: &MethodCode, subs: &Arc<[Dict]>, vals: &[Value], last: Value) -> Result<Value, Error> {
    let (code, t) = mc.target.code(env.passes, t)?;
    let dicts = mc.dicts.eval(Some(subs));
    with_frame(&code.size, |own, cells| {
        let mut fns = Vec::new();
        for (k, p) in code.params.iter().enumerate() {
            let v = || vals.get(k).cloned().unwrap_or_else(|| last.clone());
            match p {
                ParamAt::Value(Some(at)) => put(own, cells, *at, v()),
                ParamAt::Value(None) => {}
                ParamAt::Fn(_) => fns.push(FnRef::Val(fn_of(v())?)),
            }
        }
        if let Some(at) = code.input {
            put(own, cells, at, last);
        }
        after(env.deeper(|| short_name(&code.name), || code.run(env, t, own, cells, &mut fns, dicts)))
    })
}

/// The code of the method `m` of `imp`, a `def`: the function and the dictionaries a call
/// passes it, made once for the program.
struct MethodCode {
    target: Target,
    dicts: Dicts,
}

/// The number and code of the method `m` of `imp` in the table of `p`.
fn method_code<'p>(p: &'p Compiled, imp: &Arc<ImplDef>, m: usize) -> Result<(u32, &'p MethodCode), Error> {
    table(p).methods.get_or_make((Arc::as_ptr(imp) as usize, m), || {
        p.with_method(imp, m, |f, ds, st| -> R<MethodCode> { Ok(MethodCode { target: Target::new(st, f), dicts: dicts_code(st, ds)? }) })?.map_err(Error::new)
    })
}

/// The native code `f` of a method that is an `extern`, on the values `vals` (function values
/// for its function parameters) and `last`.
pub(crate) fn call_native(f: &NativeFn, env: &Run, vals: &[Value], last: Last) -> Result<Value, Error> {
    let fns = ValFns { vals, env };
    f.call(&Call::of_ir(&fns, vals, env), last)
}

/// The function arguments of a call that are function values among its values.
struct ValFns<'a> {
    vals: &'a [Value],
    env: &'a Run<'a>,
}

impl IrArgs for ValFns<'_> {
    fn len(&self) -> usize {
        self.vals.len()
    }

    fn run(&self, i: usize, v: Value) -> Result<Value, Error> {
        match &self.vals[i] {
            Value::Fn(c) => call_closure(self.env, c, v, None),
            _ => Err(Error::new(format!("internal error: argument {i} is no function"))),
        }
    }

    fn fun(&self, i: usize) -> crate::host::fun::Fun<'_> {
        let f = match &self.vals[i] {
            Value::Fn(c) => FnRef::Val(c.clone()),
            _ => FnRef::Gone,
        };
        crate::host::fun::Fun::ir(f, self.env)
    }
}

/// The function `d` of `p` without parameters, as a function argument naming it is
/// (`Compiled::function`).
pub(crate) fn function_of<'p>(p: &'p Compiled, d: &Arc<Def>) -> Result<crate::host::fun::Fun<'p>, Error> {
    let code = p.with_value_of(d, |fd, st| Cc::new(fd, st).function())?.map_err(Error::new)?;
    let literals = literals(p)?;
    let env = Run::new(p, super::run::DEFAULT_MAX_DEPTH, literals.clone());
    let v = with_frame(&code.size, |own, cells| code.body.run(&mut Ctx { own: own, v: &View { env: &env, table: table(p), plain: &[], cells: cells, fns: &[], dicts: None, next: None } }))?;
    Ok(crate::host::fun::Fun::ir_own(FnRef::Val(fn_of(v)?), p, literals))
}

/// Runs the top-level steps of `p` from `from` on, after steps that left in their sequences
/// what `before` says, with the values `values` (`ir::Lowering::items`): what they leave, and
/// its values, sequence by sequence.
pub(crate) fn run_items(p: &Compiled, from: usize, before: &[ir::Left], values: &[Vec<Value>]) -> Result<(Vec<ir::Left>, Vec<Vec<Value>>), Error> {
    let (code, left) = p.with_items(from, before, |fd, st| Cc::new(fd, st).function())?;
    let code = code.map_err(Error::new)?;
    let env = Run::new(p, super::run::DEFAULT_MAX_DEPTH, literals(p)?);
    let v = with_frame(&code.size, |own, cells| {
        for (p, v) in code.params.iter().zip(values.iter().flatten()) {
            if let ParamAt::Value(Some(at)) = p {
                put(own, cells, *at, v.clone());
            }
        }
        code.body.run(&mut Ctx { own: own, v: &View { env: &env, table: table(p), plain: &[], cells: cells, fns: &[], dicts: None, next: None } })
    })?;
    failed().map_or(Ok(()), Err)?;
    let Value::Tuple(vs) = v else { return Err(Error::new("internal error: the steps of a session give no tuple")) };
    let mut vs = vs.iter().cloned();
    let values = left.iter().map(|l| vs.by_ref().take(usize::from(l.value.is_some()) + l.vars.len()).collect()).collect();
    Ok((left, values))
}

// Frames.

/// Where a local is kept: among the values of the frame only the run of the function reads
/// and writes, or in a cell, which code that runs while the frame is borrowed (the closure of a
/// step) binds (`mark_cells`): a number's a word, another value's a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum At {
    Own(u32),
    Word(u32),
    Cell(u32),
}

/// A cell of a frame, holding a number as a word or another value.
pub(crate) struct Slot {
    word: Cell<u64>,
    val: RefCell<Value>,
}

impl Slot {
    fn new() -> Slot {
        Slot { word: Cell::new(0), val: RefCell::new(Value::Nothing) }
    }

    /// A copy of it.
    fn copy(&self) -> Slot {
        Slot { word: Cell::new(self.word.get()), val: RefCell::new(self.val.borrow().clone()) }
    }

    #[inline]
    fn get(&self) -> Value {
        self.val.borrow().clone()
    }

    #[inline]
    fn take(&self) -> Value {
        self.val.replace(Value::Nothing)
    }

    #[inline]
    fn set(&self, v: Value) {
        drop_value(self.val.replace(v));
    }
}

/// The sizes of a frame: its own values and its cells.
#[derive(Default, Clone, Copy)]
pub(crate) struct Size {
    own: u32,
    cells: u32,
}

/// `f` on a frame of at least the sizes `size`, its own values on the stack where they are few.
#[inline(always)]
fn with_frame<T>(size: &Size, f: impl FnOnce(&mut [Value], &[Slot]) -> T) -> T {
    match size.cells {
        0 => with_own(size.own, |own| f(own, &[])),
        m => {
            let cells: Vec<Slot> = (0..m).map(|_| Slot::new()).collect();
            with_own(size.own, |own| f(own, &cells))
        }
    }
}

#[inline(always)]
fn with_own<T>(n: u32, f: impl FnOnce(&mut [Value]) -> T) -> T {
    fn new<const N: usize>() -> [Value; N] {
        std::array::from_fn(|_| Value::Nothing)
    }
    match n {
        0 => f(&mut []),
        1..=2 => f(&mut new::<2>()),
        3..=4 => f(&mut new::<4>()),
        5..=8 => f(&mut new::<8>()),
        9..=16 => f(&mut new::<16>()),
        _ => with_kept_own(n as usize, f),
    }
}

thread_local! {
    /// The frames of more than 16 values made so far and no longer in use, cleared.
    static FRAMES: RefCell<Vec<Vec<Value>>> = const { RefCell::new(Vec::new()) };
}

/// `with_own` on a frame of the thread's that is free, made where none is.
#[inline(never)]
fn with_kept_own<T>(n: usize, f: impl FnOnce(&mut [Value]) -> T) -> T {
    let mut frame = FRAMES.with(|p| p.borrow_mut().pop()).unwrap_or_default();
    if frame.len() < n {
        frame.resize_with(n, || Value::Nothing);
    }
    let r = f(&mut frame[..n]);
    frame[..n].iter_mut().for_each(|v| *v = Value::Nothing);
    FRAMES.with(|p| p.borrow_mut().push(frame));
    r
}

/// Puts `v` in `place`, dropping what was there only where it holds anything.
#[inline(always)]
fn replace(place: &mut Value, v: Value) {
    match place {
        Value::Nothing | Value::Word(_) => std::mem::forget(std::mem::replace(place, v)),
        _ => *place = v,
    }
}

/// Puts `v` at `at` of the frame of `own` and `cells`.
#[inline(always)]
fn put(own: &mut [Value], cells: &[Slot], at: At, v: Value) {
    match at {
        At::Own(s) => replace(&mut own[s as usize], v),
        At::Word(s) => {
            let n = match &v {
                Value::Word(n) => *n,
                _ => 0,
            };
            drop_value(v);
            cells[s as usize].word.set(n);
        }
        At::Cell(s) => cells[s as usize].set(v),
    }
}

/// What code runs in: the run, the frame, the function arguments and dictionaries of the call
/// whose frame it is, and where that call loops, the call of itself its body made. The code of a
/// function writes its own values (`own`); the closure of a step, run while the frame is
/// borrowed, reads them (`View::plain`) and writes only cells.
pub(crate) struct Ctx<'a> {
    own: &'a mut [Value],
    /// The rest of the frame; where `own` is not empty, its values are `own`, not `View::plain`.
    v: &'a View<'a>,
}

impl<'a> std::ops::Deref for Ctx<'a> {
    type Target = View<'a>;

    #[inline]
    fn deref(&self) -> &View<'a> {
        self.v
    }
}

impl<'a> Ctx<'a> {
    /// The frame read only, as the closures of its steps take it.
    #[inline]
    fn view(&self) -> View<'_> {
        let plain: &[Value] = match self.own.is_empty() {
            true => self.v.plain,
            false => self.own,
        };
        View { plain, ..*self.v }
    }
}

/// A frame read only: what a closure of a step runs in.
#[derive(Clone, Copy)]
pub(crate) struct View<'a> {
    env: &'a Run<'a>,
    /// The table of the code that runs, which its numbers name.
    table: &'a Arc<Table>,
    plain: &'a [Value],
    cells: &'a [Slot],
    fns: &'a [FnRef<'a>],
    dicts: Option<&'a Arc<[Dict]>>,
    next: Option<&'a Next>,
}

impl<'a> View<'a> {
    /// The same frame in the run `env`.
    fn in_run<'b>(&'b self, env: &'b Run<'b>) -> View<'b> {
        View { env, table: self.table, plain: self.plain, cells: self.cells, fns: self.fns, dicts: self.dicts, next: None }
    }

    /// The context of code run in it.
    #[inline]
    fn ctx<'b>(&'b self) -> Ctx<'b> {
        Ctx { own: &mut [], v: self }
    }

    #[inline]
    fn get(&self, at: At) -> Value {
        match at {
            At::Own(s) => self.plain[s as usize].clone(),
            At::Word(s) => Value::Word(self.cells[s as usize].word.get()),
            At::Cell(s) => self.cells[s as usize].get(),
        }
    }
}

/// How a function argument or value finds the number `Fun::id` gives (`ir::IdRule`): `Fixed`
/// holds it before `fun::Ids::of`; `Param` and `Slot` take a function argument's or the function
/// value's a local holds.
#[derive(Clone, Copy, Debug)]
pub(crate) enum IdCode {
    None,
    Fixed(u64),
    Param(u32),
    Slot(At),
}

impl IdCode {
    fn eval(self, cx: &View) -> Option<u64> {
        match self {
            IdCode::None => None,
            IdCode::Fixed(n) => Some(cx.env.passes.ids.of(n)),
            IdCode::Param(k) => cx.fns[k as usize].id(),
            IdCode::Slot(at) => match cx.get(at) {
                Value::Fn(c) => c.id(),
                _ => None,
            },
        }
    }
}

/// A self tail call made: `Taken::InFrame` where it put its values in the frame itself, else
/// `Taken::Left` with what it left for the loop in `left`.
struct Next {
    made: Cell<Taken>,
    left: RefCell<Left>,
}

#[derive(Clone, Copy, PartialEq)]
enum Taken {
    No,
    InFrame,
    Left,
}

/// What a self tail call leaves for the loop to put in the frame: the values of the parameters
/// (none for a function parameter or one already put), the function arguments it gives anew by
/// parameter, and the value it is fed where not already put; its lists kept for the next round.
struct Left {
    vals: Vec<Option<Value>>,
    fns: Vec<(usize, Closure)>,
    input: Option<Value>,
}

/// A function argument: the closure of a step written in a frame, run there, or a function value.
#[derive(Clone)]
pub(crate) enum FnRef<'a> {
    ByRef(&'a Arc<ByRef>, &'a View<'a>),
    Val(Closure),
    /// One a function value made of a closure does not read.
    Gone,
}

impl<'a> FnRef<'a> {
    pub(crate) fn name(&self) -> String {
        match self {
            FnRef::ByRef(c, ..) => c.name.to_string(),
            FnRef::Val(c) => c.name(),
            FnRef::Gone => String::new(),
        }
    }

    /// The number `Fun::id` gives.
    pub(crate) fn id(&self) -> Option<u64> {
        match self {
            FnRef::ByRef(c, cx) => c.id.eval(cx),
            FnRef::Val(c) => c.id(),
            FnRef::Gone => None,
        }
    }

    /// The function it passes on where it is the closure of a function written by its name
    /// (`ir::IdRule::Same`), as `fun::Fun::new` finds it; else itself.
    pub(crate) fn resolved(&self) -> FnRef<'a> {
        let mut f = self.clone();
        loop {
            let FnRef::ByRef(c, cx) = &f else { return f };
            f = match &c.through {
                None => return f,
                Some(Through::Param(k)) => cx.fns[*k as usize].clone(),
                Some(Through::Static(s)) => FnRef::ByRef(s, cx),
                Some(Through::Slot(at)) => match cx.get(*at) {
                    Value::Fn(c) => FnRef::Val(c),
                    _ => return f,
                },
            };
        }
    }

    /// It applied to `v`, `handed` the value an application hands it.
    #[inline]
    fn call(&self, env: &Run, v: Value, handed: Option<Value>) -> Result<Value, Error> {
        match self {
            FnRef::ByRef(c, cx) => c.call(cx, v),
            FnRef::Val(c) => call_closure(env, c, v, handed),
            FnRef::Gone => Err(Error::new("internal error: a function argument a function value does not hold")),
        }
    }

    /// Its function value: the closure of a step copies what it reads of its frame now; each
    /// call of it starts from those copies, or where `shared`, keeps what the last one bound.
    fn freeze(&self, shared: bool) -> Closure {
        match self {
            FnRef::ByRef(c, cx) => c.freeze(cx, shared),
            FnRef::Val(c) => c.clone(),
            FnRef::Gone => unreachable!("a function argument a function value does not hold"),
        }
    }
}

fn closure_of(v: FnValue) -> Closure {
    Closure(Rc::new(v))
}

/// The closure `c` applied to `v` (`handed`: the value an application hands it).
#[inline]
pub(crate) fn call_closure(env: &Run, c: &Closure, v: Value, handed: Option<Value>) -> Result<Value, Error> {
    c.0.call(env, v, handed)
}

/// A frame a closure of a step froze: the values it reads, and the cells, the copies of those it
/// reads among them.
pub(crate) struct Frozen {
    plain: Rc<[Value]>,
    cells: Rc<[Slot]>,
}

impl Frozen {
    /// The cells a call runs on: these where `shared`, else copies.
    fn with_cells<T>(&self, shared: bool, f: impl FnOnce(&[Slot]) -> T) -> T {
        match shared {
            true => f(&self.cells),
            false => f(&self.cells.iter().map(Slot::copy).collect::<Vec<_>>()),
        }
    }
}

/// A function value the code of the IR makes; one of code holds the table of its code.
pub(crate) enum FnValue {
    /// A closure of its own frame, holding copies of what it reads.
    Copy { code: Arc<CopyCode>, captured: Box<[Value]>, dicts: Option<Arc<[Dict]>>, id: Option<u64>, table: Arc<Table> },
    /// The closure of a step, with copies of the locals and function arguments of its frame it
    /// reads (`FnRef::freeze`).
    Frozen { code: Arc<ByRef>, frame: Frozen, fns: Box<[Option<Closure>]>, dicts: Option<Arc<[Dict]>>, shared: bool, id: Option<u64>, table: Arc<Table> },
    /// A function value given its first arguments and its last.
    Partial { f: Closure, given: Box<[Option<Value>]> },
    /// A function value whose result the conversion makes.
    Then { f: Closure, conv: Arc<ConvCode>, dicts: Option<Arc<[Dict]>>, table: Arc<Table> },
}

impl FnValue {
    pub(crate) fn name(&self) -> String {
        match self {
            FnValue::Copy { code, .. } => code.name.to_string(),
            FnValue::Frozen { code, .. } => code.value_name.to_string(),
            FnValue::Partial { f, .. } | FnValue::Then { f, .. } => f.name(),
        }
    }

    /// The number `Fun::id` gives: a conversion's the function's, none for a partial application.
    pub(crate) fn id(&self) -> Option<u64> {
        match self {
            FnValue::Copy { id, .. } | FnValue::Frozen { id, .. } => *id,
            FnValue::Partial { .. } => None,
            FnValue::Then { f, .. } => f.id(),
        }
    }

    pub(crate) fn call(&self, env: &Run, v: Value, handed: Option<Value>) -> Result<Value, Error> {
        match self {
            FnValue::Copy { code, captured, dicts, table, .. } => with_frame(&code.size, |own, cells| {
                for (s, v) in code.captures.iter().zip(captured.iter()) {
                    if let Some(at) = s {
                        put(own, cells, *at, v.clone());
                    }
                }
                if let Some(at) = code.handed {
                    put(own, cells, at, handed.unwrap_or_else(|| last_of(code.params.len(), &v)));
                }
                bind(&code.params, own, cells, v);
                run_out(&code.body, &code.out, &mut Ctx { own: own, v: &View { env: env, table: table, plain: &[], cells: cells, fns: &[], dicts: dicts.as_ref(), next: None } })
            }),
            FnValue::Frozen { code, frame, fns, dicts, shared, table, .. } => {
                let fns: Vec<FnRef> = fns.iter().map(|c| c.clone().map_or(FnRef::Gone, FnRef::Val)).collect();
                frame.with_cells(*shared, |cells| {
                    let view = View { env, table, plain: &frame.plain, cells, fns: &fns, dicts: dicts.as_ref(), next: None };
                    code.call(&view, v)
                })
            }
            FnValue::Partial { f, given } => {
                let left = given.iter().filter(|g| g.is_none()).count();
                let mut more = match left {
                    1 => vec![v],
                    _ => match v {
                        Value::Tuple(vs) => vs.to_vec(),
                        v => vec![v],
                    },
                }
                .into_iter();
                let all: Vec<Value> = given.iter().map(|g| g.clone().or_else(|| more.next()).unwrap_or(Value::Nothing)).collect();
                call_closure(env, f, Value::Tuple(Rc::new(all.into())), None)
            }
            FnValue::Then { f, conv, dicts, table } => {
                let r = call_closure(env, f, v, handed)?;
                conv.apply(&mut Ctx { own: &mut [], v: &View { env: env, table: table, plain: &[], cells: &[], fns: &[], dicts: dicts.as_ref(), next: None } }, r)
            }
        }
    }
}

/// The value of the last of `n` parameters `v` gives.
fn last_of(n: usize, v: &Value) -> Value {
    match (n, v) {
        (k, Value::Tuple(vs)) if k > 1 => vs.last().cloned().unwrap_or(Value::Nothing),
        (_, v) => v.clone(),
    }
}

/// Binds the parameters at `ps` to `v`, the positions of a tuple where there are several.
#[inline(always)]
fn bind(ps: &[Option<At>], own: &mut [Value], cells: &[Slot], v: Value) {
    match ps {
        [Some(at)] => put(own, cells, *at, v),
        [] | [None] => drop_value(v),
        ps => bind_tuple(ps, own, cells, v),
    }
}

/// Drops `v`, a word without a call.
#[inline(always)]
fn drop_value(v: Value) {
    match v {
        Value::Word(_) | Value::Nothing => std::mem::forget(v),
        v => drop(v),
    }
}

fn bind_tuple(ps: &[Option<At>], own: &mut [Value], cells: &[Slot], v: Value) {
    if let Value::Tuple(vs) = v {
        for (p, x) in ps.iter().zip(vs.iter()) {
            if let Some(at) = p {
                put(own, cells, *at, x.clone());
            }
        }
    }
}

/// What `body` gives, made by `out` where it has one.
#[inline(always)]
fn run_out(body: &BlockCode, out: &Option<Arc<ConvCode>>, cx: &mut Ctx) -> Result<Value, Error> {
    match out {
        None => body.run(cx),
        Some(c) => {
            let r = body.run(cx)?;
            c.apply(cx, r)
        }
    }
}

/// `r`, or the error a nested run recorded, which comes first.
#[inline]
fn after(r: Result<Value, Error>) -> Result<Value, Error> {
    match failed() {
        Some(e) => Err(e),
        None => r,
    }
}

// Code.

/// Statements, then the value of the block.
struct BlockCode {
    stmts: Box<[S]>,
    ret: Ex,
}

impl BlockCode {
    #[inline]
    fn run(&self, cx: &mut Ctx) -> Result<Value, Error> {
        for s in self.stmts.iter() {
            s(cx)?;
        }
        self.ret.eval(cx)
    }

    /// The block whose code runs, and is dropped, on a new stack where this one runs low.
    fn nested(self) -> BlockCode {
        let stmts = self.stmts.into_iter().map(|s| -> S {
            let s = Nested(Some(s));
            Box::new(move |cx| crate::interp::eval::nested(|| s.get()(cx)))
        });
        let ret = match self.ret {
            Ex::V(e) => {
                let e = Nested(Some(e));
                Ex::V(Box::new(move |cx| crate::interp::eval::nested(|| e.get()(cx))))
            }
            Ex::W(w) => {
                let w = Nested(Some(w));
                Ex::W(Box::new(move |cx| crate::interp::eval::nested(|| w.get()(cx))))
            }
        };
        BlockCode { stmts: stmts.collect(), ret }
    }
}

/// How many levels of code nested in code (blocks in blocks, operands made part of the
/// statement reading them) run between two checks of the stack: few enough that their frames
/// fit in its red zone, many enough that common programs never check.
const NEST: u32 = 16;

/// Code at a level `NEST` divides, dropped on a new stack where this one runs low.
struct Nested<T>(Option<T>);

impl<T> Nested<T> {
    fn get(&self) -> &T {
        self.0.as_ref().expect("code not yet dropped")
    }
}

impl<T> Drop for Nested<T> {
    fn drop(&mut self) {
        if let Some(t) = self.0.take() {
            crate::interp::eval::deep(|| drop(t));
        }
    }
}

/// A function: its frame's sizes, where its parameters go (a place, none where unread, or a
/// function argument's place), its body.
pub(crate) struct FnCode {
    name: crate::sym::Sym,
    size: Size,
    params: Box<[ParamAt]>,
    input: Option<At>,
    scope: bool,
    loops: bool,
    /// For the top level: it has a value.
    gives: bool,
    body: BlockCode,
}

enum ParamAt {
    Value(Option<At>),
    Fn(u32),
}

impl FnCode {
    /// The call on the frame `own` and `cells` its arguments are bound in, its function
    /// arguments `fns`.
    fn run<'a>(&self, env: &'a Run<'a>, table: &'a Arc<Table>, own: &mut [Value], cells: &'a [Slot], fns: &mut [FnRef<'a>], dicts: Option<Arc<[Dict]>>) -> Result<Value, Error> {
        let mut go = || -> Result<Value, Error> {
            if !self.loops {
                return self.body.run(&mut Ctx { own: &mut *own, v: &View { env: env, table: table, plain: &[], cells: cells, fns: &fns, dicts: dicts.as_ref(), next: None } });
            }
            let next = Next { made: Cell::new(Taken::No), left: RefCell::new(Left { vals: Vec::new(), fns: Vec::new(), input: None }) };
            loop {
                let r = self.body.run(&mut Ctx { own: &mut *own, v: &View { env: env, table: table, plain: &[], cells: cells, fns: &fns, dicts: dicts.as_ref(), next: Some(&next) } });
                super::vars::left_for_tail_call();
                let made = next.made.replace(Taken::No);
                if r.is_err() || made == Taken::No {
                    return r;
                }
                drop_value(r?);
                if made == Taken::Left {
                    self.take_left(&mut next.left.borrow_mut(), own, cells, fns);
                }
            }
        };
        match self.scope {
            true => scoped(go),
            false => go(),
        }
    }

    #[inline(never)]
    fn take_left<'a>(&self, n: &mut Left, own: &mut [Value], cells: &[Slot], fns: &mut [FnRef<'a>]) {
        for (p, v) in self.params.iter().zip(n.vals.iter_mut()) {
            if let (ParamAt::Value(Some(at)), Some(v)) = (p, v.take()) {
                put(own, cells, *at, v);
            }
        }
        for (k, c) in n.fns.drain(..) {
            if let ParamAt::Fn(j) = self.params[k] {
                fns[j as usize] = FnRef::Val(c);
            }
        }
        match (n.input.take(), self.input) {
            (Some(v), Some(at)) => put(own, cells, at, v),
            (Some(v), None) => drop_value(v),
            (None, _) => {}
        }
    }
}

/// The closure of a step run in the frame it is written in.
pub(crate) struct ByRef {
    params: Box<[Option<At>]>,
    /// Some parameter is read.
    reads: bool,
    body: BlockCode,
    out: Option<Arc<ConvCode>>,
    name: ir::Text,
    value_name: ir::Text,
    /// The locals and function arguments of its frame it reads, which its function value copies.
    free: Box<[At]>,
    free_fns: Box<[u32]>,
    /// How it finds the number `Fun::id` gives, as the code made before it left it.
    id: IdCode,
    /// The function it passes on (`FnRef::resolved`).
    through: Option<Through>,
    /// Its body as a call of a built-in (`ir::Native`).
    native: Option<Arc<NativeAt>>,
}

/// The call of a built-in a closure is (`ir::Native`) as a host makes it itself
/// (`fun::NativeCall`).
pub(crate) struct NativeAt {
    builtin: &'static Builtin,
    junction: Option<Arc<crate::sema::defs::Def>>,
    code: NativeCode,
}

/// Where the arguments of that call are evaluated: in the closure's frame, or in a frame of its
/// own where the closure calls a function without parameters, made when first asked for.
enum NativeCode {
    Here(NativeVals),
    /// Its number in the table, once found there.
    Def(Arc<Def>, OnceLock<u32>),
}

/// The code that evaluates the arguments of the call: its frame's size where it has one of its
/// own, the statements before the call, the value arguments by place, `m` of them, and the
/// function arguments; `kept`: where the statements are groups of `Stmt::keep` and the value
/// arguments their values or literals, the number the run keeps the values by while no global
/// variable changes (`kept_key`).
pub(crate) struct NativeVals {
    size: Size,
    stmts: BlockCode,
    m: usize,
    vals: Box<[(usize, Ex)]>,
    fns: Box<[FnSrc]>,
    kept: Option<u64>,
}

impl NativeAt {
    /// The code of its arguments and the table that holds it, made where it is not yet in the
    /// table of `p`; none where it cannot be. `own` is the table of the code it is part of.
    fn vals<'t>(&'t self, p: &'t Compiled, own: &'t Arc<Table>) -> Option<(&'t NativeVals, &'t Arc<Table>)> {
        match &self.code {
            NativeCode::Here(v) => Some((v, own)),
            NativeCode::Def(d, at) => {
                if let Some(&i) = at.get()
                    && let Some(v) = own.vals.values.get(i)
                {
                    return v.as_ref().map(|v| (v, own));
                }
                let home = table(p);
                let (i, v) = def_vals(p, d, self.builtin.id);
                if Arc::ptr_eq(own, home) {
                    at.get_or_init(|| i);
                }
                v.as_ref().map(|v| (v, home))
            }
        }
    }
}

/// The number and code of the arguments of the call of the built-in `id` the body of the
/// function `d` without parameters is, in a frame of its own, made once for the program.
fn def_vals<'p>(p: &'p Compiled, d: &Arc<Def>, id: usize) -> (u32, &'p Option<NativeVals>) {
    let made = table(p).vals.get_or_make((Arc::as_ptr(d) as usize, id), || Ok::<_, std::convert::Infallible>(made_def_vals(p, d, id).ok().flatten()));
    match made {
        Ok(m) => m,
        Err(e) => match e {},
    }
}

fn made_def_vals(p: &Compiled, d: &Arc<Def>, id: usize) -> Result<Option<NativeVals>, Error> {
    let f = p.lower_def(d)?;
    let r = p.with_lowered(Some(f), |fd, st| -> R<Option<NativeVals>> {
        if !fd.params.is_empty() || !fd.dicts.is_empty() {
            return Ok(None);
        }
        let mut cc = Cc::new(fd, st);
        cc.sizes.push(Size::default());
        let v = cc.native_vals(&fd.body, id, fd.input.into_iter().collect())?;
        let size = cc.sizes.pop().expect("a frame");
        Ok(v.map(|v| NativeVals { size, ..v }))
    })?;
    r.map_err(Error::new)
}

impl NativeVals {
    /// `f` on the values of the arguments and the function arguments, evaluated in `cx`, the
    /// values those the run keeps where it keeps them.
    fn run(&self, cx: &mut Ctx, f: &mut dyn FnMut(&[Value], &[crate::host::fun::Fun<'_>])) -> Result<(), Error> {
        let env = cx.env;
        let shared = &env.cx.shared;
        let kept = match self.kept.and_then(|k| shared.kept_value(k)) {
            Some(Value::Tuple(vals)) => Some(vals),
            _ => None,
        };
        let mut made: [Value; 8] = std::array::from_fn(|_| Value::Nothing);
        let mut more = Vec::new();
        let vals: &[Value] = match &kept {
            Some(vals) => vals,
            None => {
                let at = super::vars::version();
                self.stmts.run(cx)?;
                let vals: &mut [Value] = match self.m {
                    m @ 0..=8 => &mut made[..m],
                    m => {
                        more.resize(m, Value::Nothing);
                        &mut more
                    }
                };
                for (k, e) in self.vals.iter() {
                    vals[*k] = e.eval(cx)?;
                }
                failed().map_or(Ok(()), Err)?;
                if let Some(k) = self.kept {
                    shared.keep_value(k, at, &Value::Tuple(Rc::new(vals.to_vec().into())));
                }
                vals
            }
        };
        match &self.fns[..] {
            [] => f(vals, &[]),
            [s] => {
                let pre = s.pre(cx)?;
                let view = cx.view();
                f(vals, &[crate::host::fun::Fun::ir(s.get(&view, pre), env)])
            }
            fns => {
                let mut pres = Vec::with_capacity(fns.len());
                for s in fns {
                    pres.push(s.pre(cx)?);
                }
                let view = cx.view();
                let funs: Vec<_> = fns.iter().zip(pres).map(|(s, pre)| crate::host::fun::Fun::ir(s.get(&view, pre), env)).collect();
                f(vals, &funs)
            }
        }
        Ok(())
    }
}

/// A function of this code as a host's handle (`fun::Fun`): the function, the one it passes on
/// (`FnRef::resolved`), whose name and call of a built-in it has, that call's built-in and
/// junction once found, and the frame of its own its arguments were last evaluated in, kept for
/// the next evaluation.
pub(crate) struct IrFun<'a> {
    f: FnRef<'a>,
    r: FnRef<'a>,
    native: std::cell::OnceCell<Option<(&'static Builtin, Option<Arc<crate::sema::defs::Def>>)>>,
    frame: RefCell<Option<(Vec<Value>, Vec<Slot>)>>,
}

impl<'a> IrFun<'a> {
    pub(crate) fn new(f: FnRef<'a>) -> IrFun<'a> {
        IrFun { r: f.resolved(), f, native: std::cell::OnceCell::new(), frame: RefCell::new(None) }
    }

    pub(crate) fn name(&self) -> String {
        self.r.name()
    }

    /// It applied to `x` in the run `env` (`Fun::call`).
    pub(crate) fn call(&self, env: &Run, x: Value) -> Result<Value, Error> {
        match &self.f {
            FnRef::ByRef(c, cx) => c.call(&cx.in_run(env), x),
            FnRef::Val(c) => call_closure(env, c, x, None),
            FnRef::Gone => Err(Error::new("internal error: a function argument a function value does not hold")),
        }
    }

    /// The built-in and junction of the call it is (`Fun::native`).
    pub(crate) fn native(&self, p: &Compiled) -> Option<(&'static Builtin, Option<Arc<crate::sema::defs::Def>>)> {
        let n = self.native.get_or_init(|| {
            let (n, own) = self.native_at()?;
            n.vals(p, own)?;
            Some((n.builtin, n.junction.clone()))
        });
        n.as_ref().map(|(b, j)| (*b, j.clone()))
    }

    /// The call of a built-in it is, and the table of its code.
    fn native_at(&self) -> Option<(&NativeAt, &Arc<Table>)> {
        match &self.r {
            FnRef::ByRef(c, cx) => Some((c.native.as_deref()?, cx.table)),
            FnRef::Val(c) => match &*c.0 {
                FnValue::Frozen { code, table, .. } => Some((code.native.as_deref()?, table)),
                FnValue::Copy { code, table, .. } => Some((code.native.as_deref()?, table)),
                _ => None,
            },
            FnRef::Gone => None,
        }
    }

    /// `f` on the values of the arguments of the call it is (`native`), evaluated in the run
    /// `env` where it is written.
    pub(crate) fn with_native(&self, env: &Run, f: &mut dyn FnMut(&[Value], &[crate::host::fun::Fun<'_>])) -> Result<(), Error> {
        let (n, own) = self.native_at().expect("a native call");
        let (v, table) = n.vals(env.passes, own).expect("the code of a native call");
        if let NativeCode::Def(..) = &n.code {
            let (mut own, mut cells) = self.frame.take().unwrap_or_default();
            if own.len() < v.size.own as usize {
                own.resize_with(v.size.own as usize, || Value::Nothing);
            }
            if cells.len() < v.size.cells as usize {
                cells.resize_with(v.size.cells as usize, Slot::new);
            }
            let r = v.run(&mut Ctx { own: &mut own, v: &View { env: env, table: table, plain: &[], cells: &cells, fns: &[], dicts: None, next: None } }, f);
            *self.frame.borrow_mut() = Some((own, cells));
            return r;
        }
        match &self.r {
            FnRef::ByRef(_, cx) => v.run(&mut cx.in_run(env).ctx(), f),
            FnRef::Val(c) => match &*c.0 {
                FnValue::Frozen { frame, fns, dicts, shared, table, .. } => {
                    let fns: Vec<FnRef> = fns.iter().map(|c| c.clone().map_or(FnRef::Gone, FnRef::Val)).collect();
                    frame.with_cells(*shared, |cells| {
                        let view = View { env, table, plain: &frame.plain, cells, fns: &fns, dicts: dicts.as_ref(), next: None };
                        v.run(&mut view.ctx(), f)
                    })
                }
                FnValue::Copy { code, captured, dicts, table, .. } => with_frame(&code.size, |own, cells| {
                    for (s, x) in code.captures.iter().zip(captured.iter()) {
                        if let Some(at) = s {
                            put(own, cells, *at, x.clone());
                        }
                    }
                    v.run(&mut Ctx { own: own, v: &View { env: env, table: table, plain: &[], cells: cells, fns: &[], dicts: dicts.as_ref(), next: None } }, f)
                }),
                _ => unreachable!("a native call"),
            },
            FnRef::Gone => unreachable!("a native call"),
        }
    }
}

/// Where the function a closure passes on is: a function argument, the closure of a step of
/// the frame, or the function value a local holds.
enum Through {
    Param(u32),
    Static(Arc<ByRef>),
    Slot(At),
}

impl ByRef {
    /// It applied to `v` in the frame `view` it is written in; it binds only cells there.
    #[inline(always)]
    fn call(&self, view: &View, v: Value) -> Result<Value, Error> {
        let mut cx = view.ctx();
        bind(&self.params, &mut [], cx.cells, v);
        run_out(&self.body, &self.out, &mut cx)
    }

    /// Whether it gives a number other than 0 for `v` in the frame `view`.
    #[inline]
    fn test(&self, view: &View, v: &Value) -> Result<bool, Error> {
        let mut cx = view.ctx();
        if self.reads {
            bind(&self.params, &mut [], cx.cells, v.clone());
        }
        match (&self.out, &self.body.ret) {
            (None, Ex::W(w)) => {
                for s in self.body.stmts.iter() {
                    s(&mut cx)?;
                }
                Ok(w(&mut cx)? != 0)
            }
            _ => crate::host::call::nonzero(run_out(&self.body, &self.out, &mut cx)?),
        }
    }

    fn freeze(self: &Arc<ByRef>, cx: &View, shared: bool) -> Closure {
        let id = self.id.eval(cx);
        let mut plain = vec![Value::Nothing; cx.plain.len()];
        let cells: Rc<[Slot]> = (0..cx.cells.len()).map(|_| Slot::new()).collect();
        for &at in self.free.iter() {
            match at {
                At::Own(s) => plain[s as usize] = cx.plain[s as usize].clone(),
                At::Word(s) => cells[s as usize].word.set(cx.cells[s as usize].word.get()),
                At::Cell(s) => cells[s as usize].set(cx.cells[s as usize].get()),
            }
        }
        let frame = Frozen { plain: plain.into(), cells };
        let mut fns: Vec<Option<Closure>> = vec![None; cx.fns.len()];
        for &k in self.free_fns.iter() {
            fns[k as usize] = Some(cx.fns[k as usize].freeze(false));
        }
        closure_of(FnValue::Frozen { code: self.clone(), frame, fns: fns.into(), dicts: cx.dicts.cloned(), shared, id, table: cx.table.clone() })
    }
}

/// The closure of a function value: its frame's size, where its parameters, the value it is
/// handed and its copies go, its body and the conversion of its result.
pub(crate) struct CopyCode {
    size: Size,
    params: Box<[Option<At>]>,
    handed: Option<At>,
    captures: Box<[Option<At>]>,
    body: BlockCode,
    out: Option<Arc<ConvCode>>,
    name: ir::Text,
    id: IdCode,
    native: Option<Arc<NativeAt>>,
}

/// A conversion of a value.
pub(crate) enum ConvCode {
    Fn(Target, Dicts),
    Tag(crate::sym::Sym),
    Native(NativeFn, bool, Dicts),
}

impl ConvCode {
    fn apply(&self, cx: &Ctx, v: Value) -> Result<Value, Error> {
        match self {
            ConvCode::Fn(t, ds) => {
                let (code, table) = t.code(cx.env.passes, cx.table)?;
                let dicts = ds.eval(cx.dicts);
                with_frame(&code.size, |own, cells| {
                    for p in code.params.iter() {
                        if let ParamAt::Value(Some(at)) = p {
                            put(own, cells, *at, v.clone());
                        }
                    }
                    if let Some(at) = code.input {
                        put(own, cells, at, v);
                    }
                    cx.env.deeper(|| short_name(&code.name), || code.run(cx.env, table, own, cells, &mut [], dicts))
                })
            }
            ConvCode::Tag(t) => Ok(Value::Sum(*t, Some(Rc::new(v.into())))),
            ConvCode::Native(f, constrained, ds) => {
                let call = Call::of_ir(&NoFns, &[], cx.env);
                let r = match constrained {
                    false => f.call(&call, Last::Own(v)),
                    true => cx.env.with_state(Rc::new(WhereDicts(ds.eval(cx.dicts).unwrap_or_else(|| Arc::from([])))), || f.call(&call, Last::Own(v))),
                };
                after(r)
            }
        }
    }
}

/// The function a call runs: its number, the definition it was lowered with and the place in
/// `Compiled::defs` a later definition of the same name takes over where it is late bound
/// (`Def::late`).
pub(crate) struct Target {
    f: FnId,
    at: (usize, usize),
    def: Arc<Def>,
    late: Option<usize>,
}

impl Target {
    fn new(st: &ir::State, f: FnId) -> Target {
        let def = st.def_of(f).clone();
        let late = def.slot.filter(|_| def.late());
        Target { f, at: Grown::<FnCode>::place(f), def, late }
    }

    /// Its code and the table that holds it, `t` the table of the code that calls it and `p`
    /// the program that runs: the code `t` holds, unless a session put a definition in an
    /// earlier one's place.
    #[inline]
    fn code<'t>(&self, p: &'t Compiled, t: &'t Arc<Table>) -> Result<(&'t FnCode, &'t Arc<Table>), Error> {
        if !t.redefined.load(std::sync::atomic::Ordering::Relaxed)
            && let Some(c) = t.fns.at(self.at)
        {
            return Ok((c, t));
        }
        self.find(p, t)
    }

    /// `code`: that of the definition that took the place of its own where one did; else made
    /// in `t` where `t` is the table of `p`, else in the table of `p`.
    #[cold]
    fn find<'t>(&self, p: &'t Compiled, t: &'t Arc<Table>) -> Result<(&'t FnCode, &'t Arc<Table>), Error> {
        let home = table(p);
        if let Some(d) = self.late.and_then(|i| p.defs.get(i))
            && !Arc::ptr_eq(d, &self.def)
            && d.name == self.def.name
            && d.module == self.def.module
        {
            return Ok((code_of(p, d)?, home));
        }
        if let Some(c) = t.fns.get(self.f) {
            return Ok((c, t));
        }
        match Arc::ptr_eq(t, home) {
            true => Ok((function(p, self.f)?, home)),
            false => Ok((code_of(p, &self.def)?, home)),
        }
    }
}

/// Notes that a session put a definition of `p` in the place of an earlier one.
pub(crate) fn redefined(p: &Compiled) {
    table(p).redefined.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// The code of the function a call of `d` runs, lowered and made where it is not yet.
fn code_of<'p>(p: &'p Compiled, d: &Arc<Def>) -> Result<&'p FnCode, Error> {
    let f = p.lower_def(d)?;
    function(p, f)
}

/// The dictionaries a call passes: made once where they name none of the caller's.
pub(crate) struct Dicts {
    fixed: Option<Arc<[Dict]>>,
    codes: Box<[DictCode]>,
}

enum DictCode {
    Param(u32),
    Make(Arc<Trait>, Option<Arc<ImplDef>>, Box<[DictCode]>),
}

impl DictCode {
    fn eval(&self, run: Option<&Arc<[Dict]>>) -> Dict {
        match self {
            DictCode::Param(k) => run.expect("the dictionaries of the call")[*k as usize].clone(),
            DictCode::Make(tr, imp, subs) => Dict::make(tr.clone(), imp.as_ref(), subs.iter().map(|s| s.eval(run)).collect()),
        }
    }

    fn reads_run(&self) -> bool {
        match self {
            DictCode::Param(_) => true,
            DictCode::Make(_, _, subs) => subs.iter().any(DictCode::reads_run),
        }
    }
}

impl Dicts {
    fn new(codes: Vec<DictCode>) -> Dicts {
        let fixed = (!codes.is_empty() && !codes.iter().any(DictCode::reads_run)).then(|| codes.iter().map(|c| c.eval(None)).collect());
        Dicts { fixed, codes: codes.into() }
    }

    #[inline]
    fn eval(&self, run: Option<&Arc<[Dict]>>) -> Option<Arc<[Dict]>> {
        match (&self.fixed, self.codes.is_empty()) {
            (Some(f), _) => Some(f.clone()),
            (None, true) => None,
            (None, false) => Some(self.codes.iter().map(|c| c.eval(run)).collect()),
        }
    }
}

/// The function arguments of a call without arguments.
pub(crate) struct NoFns;

impl IrArgs for NoFns {
    fn len(&self) -> usize {
        0
    }

    fn run(&self, i: usize, _: Value) -> Result<Value, Error> {
        Err(Error::new(format!("internal error: argument {i} is no function")))
    }

    fn fun(&self, _: usize) -> crate::host::fun::Fun<'_> {
        unreachable!("a call without function arguments")
    }
}

/// Where a function argument comes from: a closure of a step of the frame, a function argument
/// of the call whose frame it is, or a function value.
enum FnSrc {
    Static(Arc<ByRef>),
    Param(u32),
    Val(E),
}

impl FnSrc {
    /// The function value a source that is one gives, evaluated now; none for the others, which
    /// `get` finds in the frame.
    #[inline]
    fn pre(&self, cx: &mut Ctx) -> Result<Option<Closure>, Error> {
        match self {
            FnSrc::Val(e) => Ok(Some(fn_of(e(cx)?)?)),
            _ => Ok(None),
        }
    }

    /// The function argument, `pre` what `pre` gave.
    #[inline]
    fn get<'a>(&'a self, view: &'a View<'a>, pre: Option<Closure>) -> FnRef<'a> {
        match (self, pre) {
            (_, Some(c)) => FnRef::Val(c),
            (FnSrc::Static(c), None) => FnRef::ByRef(c, view),
            (FnSrc::Param(k), None) => view.fns[*k as usize].clone(),
            (FnSrc::Val(_), None) => FnRef::Gone,
        }
    }

    /// Its function value.
    fn value(&self, cx: &mut Ctx, shared: bool) -> Result<Closure, Error> {
        match self {
            FnSrc::Static(c) => Ok(c.freeze(&cx.view(), shared)),
            FnSrc::Param(k) => Ok(cx.fns[*k as usize].freeze(false)),
            FnSrc::Val(e) => fn_of(e(cx)?),
        }
    }
}

fn fn_of(v: Value) -> Result<Closure, Error> {
    match v {
        Value::Fn(c) => Ok(c),
        v => Err(Error::new(format!("internal error: {} where a function value is read", super::eval::kind_of(&v)))),
    }
}

/// A call's argument: a value, or a function.
enum Arg {
    Val(Ex),
    Fn(FnSrc),
    /// A branch of a built-in that chooses one (`branches`).
    Branch(Arc<BranchCode>),
}

/// The closure of a step that only a built-in choosing among its branches runs, after it
/// chose: run in the frame as the code around it is, binding its own values there.
struct BranchCode {
    params: Box<[Option<At>]>,
    body: BlockCode,
    out: Option<Arc<ConvCode>>,
}

impl BranchCode {
    fn run(&self, cx: &mut Ctx, v: Value) -> Result<Value, Error> {
        bind(&self.params, cx.own, cx.cells, v);
        run_out(&self.body, &self.out, cx)
    }
}

/// What a statement makes of a value: one code read as a value or as a word.
enum Ex {
    V(E),
    W(W),
}

impl Ex {
    #[inline]
    fn eval(&self, cx: &mut Ctx) -> Result<Value, Error> {
        match self {
            Ex::V(e) => e(cx),
            Ex::W(w) => w(cx).map(Value::Word),
        }
    }

    /// Puts what it gives at `at` of the frame of `cx`.
    #[inline(always)]
    fn put_cx(&self, cx: &mut Ctx, at: At) -> Result<(), Error> {
        match (self, at) {
            (Ex::W(w), At::Own(s)) => {
                let n = w(cx)?;
                replace(&mut cx.own[s as usize], Value::Word(n));
            }
            (Ex::W(w), At::Word(s)) => {
                let n = w(cx)?;
                cx.cells[s as usize].word.set(n);
            }
            (e, at) => {
                let v = e.eval(cx)?;
                set(cx, at, v);
            }
        }
        Ok(())
    }

    /// Puts what it gives at `at` of the frame of `own` and `cells`.
    #[inline(always)]
    fn put(&self, cx: &mut Ctx, own: &mut [Value], cells: &[Slot], at: At) -> Result<(), Error> {
        match (self, at) {
            (Ex::W(w), At::Own(s)) => replace(&mut own[s as usize], Value::Word(w(cx)?)),
            (Ex::W(w), At::Word(s)) => cells[s as usize].word.set(w(cx)?),
            (e, at) => put(own, cells, at, e.eval(cx)?),
        }
        Ok(())
    }

    fn e(self) -> E {
        match self {
            Ex::V(e) => e,
            Ex::W(w) => Box::new(move |cx| w(cx).map(Value::Word)),
        }
    }

    fn w(self) -> W {
        match self {
            Ex::W(w) => w,
            Ex::V(e) => Box::new(move |cx| {
                let v = e(cx)?;
                match v {
                    Value::Word(n) => {
                        std::mem::forget(v);
                        Ok(n)
                    }
                    v => Err(no_word_of("an operand", &v)),
                }
            }),
        }
    }
}

/// The statement that stores what `ex` gives at `at`.
fn store(at: At, ex: Ex) -> S {
    match (at, ex) {
        (At::Own(s), Ex::W(w)) => Box::new(move |cx| {
            let n = w(cx)?;
            replace(&mut cx.own[s as usize], Value::Word(n));
            Ok(())
        }),
        (At::Own(s), Ex::V(e)) => Box::new(move |cx| {
            let v = e(cx)?;
            replace(&mut cx.own[s as usize], v);
            Ok(())
        }),
        (At::Word(s), Ex::W(w)) => Box::new(move |cx| {
            let n = w(cx)?;
            cx.cells[s as usize].word.set(n);
            Ok(())
        }),
        (At::Word(s), Ex::V(e)) => Box::new(move |cx| {
            let v = e(cx)?;
            put(&mut [], cx.cells, At::Word(s), v);
            Ok(())
        }),
        (At::Cell(s), Ex::W(w)) => Box::new(move |cx| {
            let n = w(cx)?;
            cx.cells[s as usize].set(Value::Word(n));
            Ok(())
        }),
        (At::Cell(s), Ex::V(e)) => Box::new(move |cx| {
            let v = e(cx)?;
            cx.cells[s as usize].set(v);
            Ok(())
        }),
    }
}

/// Puts `v` at `at` of the frame of `cx`.
#[inline]
fn set(cx: &mut Ctx, at: At, v: Value) {
    put(cx.own, cx.cells, at, v);
}

fn short_name(full: &str) -> String {
    let full = full.trim_end_matches(" (role)");
    full.rsplit('.').next().unwrap_or(full).to_string()
}

// Making the code of a function.

/// The code of one function being made.
struct Cc<'f> {
    f: &'f FnDef,
    st: &'f ir::State,
    /// How many times each local is read.
    uses: Vec<u32>,
    /// Whether code that runs while the frame is borrowed binds each local (`mark_cells`).
    cells: Vec<bool>,
    /// The code being made is the closure of a step: it writes only cells.
    byref: bool,
    /// Where each local is in the frame of the code it belongs to.
    slot: Vec<Option<At>>,
    /// The sizes of the frames being made, innermost last.
    sizes: Vec<Size>,
    /// The place among the function arguments of each function parameter.
    fnp: Vec<Option<u32>>,
    statics: Vec<Option<Arc<ByRef>>>,
    /// The closures of steps that are only branches a built-in chooses among (`branches`), and
    /// their code.
    branch: Vec<bool>,
    branches: Vec<Option<Arc<BranchCode>>>,
    /// The function values applied where they are made, their bodies run in place.
    inline: Vec<Option<&'f ir::Closure>>,
    /// Whether the code of the run made so far has bound a local variable (`IdRule::IfBare`).
    bound: bool,
    reads: Reads,
    /// The block each temporary was bound in, by the number `seq` gives each block it makes.
    blk: Vec<u32>,
    blocks: u32,
    /// How deep the block being made is nested in the function's.
    depth: u32,
    /// How deep the code of each temporary made part of the statement reading it nests.
    nest: Vec<u32>,
}

/// The block whose statements are being made, as `Cc::blk` numbers it; 0 for none.
#[derive(Clone, Copy)]
struct Here(u32);

impl<'f> Cc<'f> {
    fn new(f: &'f FnDef, st: &'f ir::State) -> Cc<'f> {
        let n = f.locals.len();
        let mut uses = vec![0; n];
        count(&f.body, &mut uses);
        let mut branch = vec![false; n];
        let mut named = vec![false; n];
        same_ids(&f.body, &mut named);
        branches(&f.body, &uses, &named, &mut branch);
        let mut cells = vec![false; n];
        mark_cells(&f.body, false, &branch, &mut cells);
        Cc { f, st, uses, cells, byref: false, slot: vec![None; n], sizes: Vec::new(), fnp: vec![None; n], statics: vec![None; n], branch, branches: vec![None; n], inline: vec![None; n], bound: false, reads: Reads::new(n), blk: vec![u32::MAX; n], blocks: 0, depth: 0, nest: vec![0; n] }
    }

    fn function(mut self) -> R<FnCode> {
        let f = self.f;
        self.sizes.push(Size::default());
        let mut nfns = 0;
        let mut params = Vec::new();
        for p in &f.params {
            params.push(match p.kind {
                ParamKind::Fn => {
                    self.fnp[p.local as usize] = Some(nfns);
                    nfns += 1;
                    ParamAt::Fn(nfns - 1)
                }
                ParamKind::Value => ParamAt::Value(self.slot_if_read(p.local)),
            });
        }
        let input = f.input.and_then(|l| self.slot_if_read(l));
        let body = self.block(&f.body)?;
        let size = self.sizes.pop().expect("a frame");
        Ok(FnCode { name: f.name, size, params: params.into(), input, scope: f.scope, loops: f.loops, gives: f.body.ret != Atom::Nothing, body })
    }

    fn slot(&mut self, l: LocalId) -> At {
        if let Some(at) = self.slot[l as usize] {
            return at;
        }
        let num = self.local(l).ty.carrier() == Some(crate::host::rep::Carrier::Word);
        let fr = self.sizes.last_mut().expect("a frame");
        let at = match self.cells[l as usize] {
            true if num => {
                fr.cells += 1;
                At::Word(fr.cells - 1)
            }
            true => {
                fr.cells += 1;
                At::Cell(fr.cells - 1)
            }
            false => {
                fr.own += 1;
                At::Own(fr.own - 1)
            }
        };
        self.slot[l as usize] = Some(at);
        at
    }

    fn slot_if_read(&mut self, l: LocalId) -> Option<At> {
        (self.uses[l as usize] > 0).then(|| self.slot(l))
    }

    /// Where the code being made binds `l`: a cell where it is the closure of a step.
    fn target(&mut self, l: LocalId) -> R<At> {
        match self.slot(l) {
            At::Own(_) if self.byref => Err(format!("the closure of a step binds the local {l} of its frame, which is no cell")),
            at => Ok(at),
        }
    }

    fn target_if_read(&mut self, l: LocalId) -> R<Option<At>> {
        match self.uses[l as usize] > 0 {
            true => self.target(l).map(Some),
            false => Ok(None),
        }
    }

    fn local(&self, l: LocalId) -> &'f ir::Local {
        self.f.local(l)
    }

    fn is_fn(&self, l: LocalId) -> bool {
        matches!(self.local(l).ty, Ty::Fn(..))
    }

    /// A local the code may bind again while a value read of it waits.
    fn mutable(&self, l: LocalId) -> bool {
        matches!(self.local(l).kind, LocalKind::Var | LocalKind::Capture) || self.local(l).shared
    }

    // Blocks.

    fn block(&mut self, b: &'f Block) -> R<BlockCode> {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.block(b));
        }
        let stmts: Vec<&'f ir::Stmt> = b.stmts.iter().collect();
        self.depth += 1;
        let code = self.seq(&stmts, &b.ret, false);
        self.depth -= 1;
        match self.depth % NEST {
            0 if self.depth > 0 => code.map(BlockCode::nested),
            _ => code,
        }
    }

    /// The code of `stmts`, then the value of `ret`; `kept`: they are the group of `Stmt::keep`
    /// the first one starts.
    fn seq(&mut self, stmts: &[&'f ir::Stmt], ret: &Atom, kept: bool) -> R<BlockCode> {
        self.find_inline(stmts);
        let all_ops: Vec<Vec<Option<LocalId>>> = stmts.iter().map(|st| self.operands(st)).collect();
        let mut direct: Vec<LocalId> = all_ops.iter().flatten().flatten().copied().collect();
        if let Atom::Local(l) = ret {
            direct.push(*l);
        }
        direct.sort_unstable();
        let mut out: Vec<S> = Vec::new();
        let mut pending: Vec<(LocalId, Ex)> = Vec::new();
        self.blocks += 1;
        let here = Here(self.blocks);
        let mut i = 0;
        while i < stmts.len() {
            let st = stmts[i];
            if let Some(n) = st.keep.filter(|_| !(kept && i == 0))
                && let Some((l, code)) = self.kept_group(&stmts[i..], n as usize)?
            {
                self.store(&mut pending, &mut out)?;
                out.push(code);
                self.blk[l as usize] = here.0;
                i += n as usize;
                continue;
            }
            i += 1;
            match &st.kind {
                StmtKind::Let(l, Rhs::Closure(c)) if c.kind == ClosureKind::ByRef && self.branch[*l as usize] => {
                    let params = c.params.iter().map(|p| self.target_if_read(*p)).collect::<R<_>>()?;
                    let body = self.block(&c.body)?;
                    let out = self.conv_opt(&c.out)?;
                    self.branches[*l as usize] = Some(Arc::new(BranchCode { params, body, out }));
                    continue;
                }
                StmtKind::Let(l, Rhs::Closure(c)) if c.kind == ClosureKind::ByRef => {
                    let code = self.by_ref(c)?;
                    self.statics[*l as usize] = Some(Arc::new(code));
                    continue;
                }
                StmtKind::Let(l, Rhs::Closure(_)) if self.inline[*l as usize].is_some() => continue,
                _ => {}
            }
            let k = self.consumable(&pending, &all_ops[i - 1]);
            let mut fused = pending.split_off(pending.len() - k);
            let nest = fused.iter().map(|(l, _)| self.nest[*l as usize]).max().map_or(1, |n| n + 1);
            let deferred = match &st.kind {
                StmtKind::Let(l, _) => nest < NEST && self.local(*l).kind == LocalKind::Temp && self.uses[*l as usize] == 1 && direct.binary_search(l).is_ok() && !self.is_static(*l),
                _ => false,
            };
            let code: Option<S> = match &st.kind {
                StmtKind::Let(l, r) if deferred => {
                    let ex = self.rhs(r, &mut fused, here)?;
                    pending.push((*l, ex));
                    self.nest[*l as usize] = nest;
                    None
                }
                StmtKind::Let(l, r) => {
                    let ex = self.rhs(r, &mut fused, here)?;
                    self.binds(*l);
                    Some(match self.target_if_read(*l)? {
                        Some(at) => store(at, ex),
                        None => {
                            let e = ex.e();
                            Box::new(move |cx| e(cx).map(drop))
                        }
                    })
                }
                StmtKind::Do(r) => {
                    let e = self.rhs(r, &mut fused, here)?.e();
                    Some(Box::new(move |cx| e(cx).map(drop)))
                }
                StmtKind::SetGlobal(g, a) => {
                    let e = self.operand(a, &mut fused, here)?.e();
                    let i = self.st.global_var(*g);
                    Some(Box::new(move |cx| {
                        let v = e(cx)?;
                        super::vars::bind(i, v);
                        Ok(())
                    }))
                }
                StmtKind::Unpack(ls, a) => {
                    let e = self.operand(a, &mut fused, here)?.e();
                    ls.iter().flatten().for_each(|l| self.binds(*l));
                    let at: Vec<Option<At>> = ls.iter().map(|l| l.map_or(Ok(None), |l| self.target_if_read(l))).collect::<R<_>>()?;
                    Some(Box::new(move |cx| {
                        let Value::Tuple(vs) = e(cx)? else { return Err(Error::new("internal error: a tuple taken apart is no tuple")) };
                        for (s, v) in at.iter().zip(vs.iter()) {
                            if let Some(at) = s {
                                set(cx, *at, v.clone());
                            }
                        }
                        Ok(())
                    }))
                }
            };
            if !fused.is_empty() {
                return Err("an operand made part of a statement that does not read it".into());
            }
            if let Some(code) = code {
                self.store(&mut pending, &mut out)?;
                out.push(code);
            }
            if let StmtKind::Let(l, _) = &st.kind {
                self.blk[*l as usize] = here.0;
            }
        }
        let ops = vec![match ret {
            Atom::Local(l) => Some(*l),
            _ => None,
        }];
        let k = self.consumable(&pending, &ops);
        let mut fused = pending.split_off(pending.len() - k);
        self.store(&mut pending, &mut out)?;
        let ret = self.operand(ret, &mut fused, here)?;
        Ok(BlockCode { stmts: out.into(), ret })
    }

    /// The statement that puts in its place the value the group of `Stmt::keep` that starts
    /// `stmts`, `n` long, ends binding: the value the run kept for it, else the group's; `None`
    /// where the group does not end binding a value.
    fn kept_group(&mut self, stmts: &[&'f ir::Stmt], n: usize) -> R<Option<(LocalId, S)>> {
        let Some(group) = contiguous(stmts.get(..n)) else { return Ok(None) };
        let Some(StmtKind::Let(l, _)) = group.last().map(|s| &s.kind) else { return Ok(None) };
        if self.is_fn(*l) {
            return Ok(None);
        }
        let l = *l;
        let code = self.seq(group, &Atom::Local(l), true)?;
        let at = self.target(l)?;
        let key = super::eval::kept_key();
        Ok(Some((
            l,
            Box::new(move |cx| {
                let shared = &cx.env.cx.shared;
                let v = match shared.kept_value(key) {
                    Some(v) => v,
                    None => {
                        let at = super::vars::version();
                        let v = code.run(cx)?;
                        if failed().is_none() {
                            shared.keep_value(key, at, &v);
                        }
                        v
                    }
                };
                set(cx, at, v);
                Ok(())
            }),
        )))
    }

    /// Marks `l` bound, where it is a local variable (`bound`).
    fn binds(&mut self, l: LocalId) {
        if self.local(l).kind == LocalKind::Var {
            self.bound = true;
        }
    }

    /// How the closure of the rule `id` made here finds its number.
    fn id_code(&mut self, id: IdRule) -> IdCode {
        match id {
            IdRule::None => IdCode::None,
            IdRule::Fixed(k) => IdCode::Fixed(self.st.serial(k)),
            IdRule::IfBare(k) if !self.bound => IdCode::Fixed(self.st.serial(k)),
            IdRule::IfBare(_) => IdCode::None,
            IdRule::Same(l) => {
                if let Some(k) = self.fnp[l as usize] {
                    return IdCode::Param(k);
                }
                if let Some(c) = &self.statics[l as usize] {
                    return c.id;
                }
                IdCode::Slot(self.slot(l))
            }
        }
    }

    /// The statements that store the values `pending` waits with, in order.
    fn store(&mut self, pending: &mut Vec<(LocalId, Ex)>, out: &mut Vec<S>) -> R<()> {
        for (l, ex) in pending.drain(..) {
            out.push(store(self.target(l)?, ex));
        }
        Ok(())
    }

    /// How many of the last values `pending` waits with the statement reading `ops` in order may
    /// compute itself, in their order and before any variable it reads.
    fn consumable(&self, pending: &[(LocalId, Ex)], ops: &[Option<LocalId>]) -> usize {
        let first_var = ops.iter().position(|o| o.is_some_and(|l| self.mutable(l)));
        let mut k = 0;
        let mut before = usize::MAX;
        for (l, _) in pending.iter().rev() {
            match ops.iter().position(|o| *o == Some(*l)) {
                Some(p) if p < before && first_var.is_none_or(|v| p < v) => {
                    k += 1;
                    before = p;
                }
                _ => break,
            }
        }
        k
    }

    fn is_static(&self, l: LocalId) -> bool {
        self.statics[l as usize].is_some() || self.branches[l as usize].is_some() || self.fnp[l as usize].is_some() || self.inline[l as usize].is_some()
    }

    /// Marks the function values of `b` applied once in place, where they are made, as the
    /// next statements apply them (`generate`'s `inline_apply`).
    fn find_inline(&mut self, stmts: &[&'f ir::Stmt]) {
        for (i, st) in stmts.iter().enumerate() {
            let StmtKind::Let(l, Rhs::Closure(c)) = &st.kind else { continue };
            if c.kind != ClosureKind::Copy || self.uses[*l as usize] != 1 {
                continue;
            }
            for later in &stmts[i + 1..] {
                if let StmtKind::Let(_, Rhs::Apply(a)) = &later.kind
                    && a.f == Atom::Local(*l)
                {
                    if a.args.len() + usize::from(a.last.is_some()) >= c.params.len() {
                        self.inline[*l as usize] = Some(c);
                    }
                    break;
                }
                if c.captures.iter().any(|(o, _)| stmt_binds(later, *o)) {
                    break;
                }
            }
        }
    }

    /// The locals a statement reads itself, in the order it reads them; `None` for a literal.
    fn operands(&self, st: &'f ir::Stmt) -> Vec<Option<LocalId>> {
        let mut out = Vec::new();
        let mut add = |a: &Atom| out.push(match a {
            Atom::Local(l) => Some(*l),
            _ => None,
        });
        match &st.kind {
            StmtKind::Let(_, r) | StmtKind::Do(r) => match r {
                Rhs::Apply(a) => match a.f {
                    Atom::Local(f) if let Some(c) = self.inline[f as usize] => {
                        a.args.iter().chain(&a.last).for_each(&mut add);
                        if c.handed.is_some()
                            && let Some(h) = &a.handed
                        {
                            add(h);
                        }
                        c.captures.iter().for_each(|(o, _)| add(&Atom::Local(*o)));
                    }
                    _ => {
                        add(&a.f);
                        a.args.iter().chain(&a.last).chain(&a.handed).for_each(&mut add);
                    }
                },
                Rhs::Closure(c) if c.kind == ClosureKind::ByRef => {}
                r => rhs_atoms(r, &mut add),
            },
            StmtKind::SetGlobal(_, a) | StmtKind::Unpack(_, a) => add(a),
        }
        out
    }

    // Values.

    /// The code of `a` read by a statement: the value waiting for it in `fused`, else its place's,
    /// taken where `here` binds it and nothing else reads it.
    fn operand(&mut self, a: &Atom, fused: &mut Vec<(LocalId, Ex)>, here: Here) -> R<Ex> {
        let l = match a {
            Atom::Word(n, _) => {
                let n = *n;
                return Ok(Ex::W(Box::new(move |_| Ok(n))));
            }
            Atom::Float(x, _) => {
                let x = *x;
                return Ok(Ex::V(Box::new(move |_| Ok(Value::Float(x)))));
            }
            Atom::Lit(i) => {
                let i = *i as usize;
                return Ok(Ex::V(Box::new(move |cx| cx.env.cx.shared.literal(i))));
            }
            Atom::Nothing => return Ok(Ex::V(Box::new(|_| Ok(Value::Nothing)))),
            Atom::Local(l) => *l,
        };
        if let Some(i) = fused.iter().position(|(x, _)| *x == l) {
            return Ok(fused.remove(i).1);
        }
        if self.is_fn(l) && (self.statics[l as usize].is_some() || self.fnp[l as usize].is_some()) {
            let src = self.fn_src(a, fused, here)?;
            return Ok(Ex::V(Box::new(move |cx| src.value(cx, false).map(Value::Fn))));
        }
        if self.inline[l as usize].is_some() {
            return Err("a function value applied in place read as a value".into());
        }
        let at = self.slot(l);
        let take = self.uses[l as usize] == 1 && self.blk[l as usize] == here.0 && self.local(l).kind == LocalKind::Temp;
        let word = |v: &Value| match v {
            Value::Word(n) => Ok(*n),
            _ => Err(Error::new("internal error: a number read is no word")),
        };
        Ok(match (at, self.byref, take, self.local(l).ty.carrier() == Some(crate::host::rep::Carrier::Word)) {
            (At::Own(s), false, _, true) => Ex::W(Box::new(move |cx| word(&cx.own[s as usize]))),
            (At::Own(s), false, true, false) => Ex::V(Box::new(move |cx| Ok(std::mem::replace(&mut cx.own[s as usize], Value::Nothing)))),
            (At::Own(s), false, false, false) => Ex::V(Box::new(move |cx| Ok(cx.own[s as usize].clone()))),
            (At::Own(s), true, _, true) => Ex::W(Box::new(move |cx| word(&cx.plain[s as usize]))),
            (At::Own(s), true, _, false) => Ex::V(Box::new(move |cx| Ok(cx.plain[s as usize].clone()))),
            (At::Word(s), _, _, _) => Ex::W(Box::new(move |cx| Ok(cx.cells[s as usize].word.get()))),
            (At::Cell(s), _, _, true) => Ex::W(Box::new(move |cx| word(&cx.cells[s as usize].val.borrow()))),
            (At::Cell(s), _, true, false) => Ex::V(Box::new(move |cx| Ok(cx.cells[s as usize].take()))),
            (At::Cell(s), _, false, false) => Ex::V(Box::new(move |cx| Ok(cx.cells[s as usize].get()))),
        })
    }

    fn fn_src(&mut self, a: &Atom, fused: &mut Vec<(LocalId, Ex)>, here: Here) -> R<FnSrc> {
        if let Atom::Local(l) = a
            && !fused.iter().any(|(x, _)| x == l)
        {
            if let Some(c) = &self.statics[*l as usize] {
                return Ok(FnSrc::Static(c.clone()));
            }
            if let Some(k) = self.fnp[*l as usize] {
                return Ok(FnSrc::Param(k));
            }
        }
        Ok(FnSrc::Val(self.operand(a, fused, here)?.e()))
    }

    fn rhs(&mut self, r: &'f Rhs, fused: &mut Vec<(LocalId, Ex)>, here: Here) -> R<Ex> {
        Ok(match r {
            Rhs::Atom(a) => self.operand(a, fused, here)?,
            Rhs::Global(g) => {
                let i = self.st.global_var(*g);
                Ex::V(Box::new(move |_| Ok(super::vars::value(i))))
            }
            Rhs::Call(c) => self.call(c, fused, here)?,
            Rhs::Builtin(b) => self.builtin(b, fused, here)?,
            Rhs::Same(a, b) if [a, b].iter().all(|x| match x {
                Atom::Word(..) => true,
                Atom::Local(l) => self.local(*l).ty.carrier() == Some(crate::host::rep::Carrier::Word),
                _ => false,
            }) => {
                let (a, b) = (self.operand(a, fused, here)?.w(), self.operand(b, fused, here)?.w());
                Ex::W(Box::new(move |cx| Ok(u64::from(a(cx)? == b(cx)?))))
            }
            Rhs::Same(a, b) => {
                let (a, b) = (self.operand(a, fused, here)?.e(), self.operand(b, fused, here)?.e());
                Ex::W(Box::new(move |cx| Ok(u64::from(a(cx)?.same(&b(cx)?)))))
            }
            Rhs::Method(m) => self.method(m, fused, here)?,
            Rhs::Case(c) => self.case(c, fused, here)?,
            Rhs::Tag(t) => {
                let id = t.name;
                match &t.value {
                    None => Ex::V(Box::new(move |_| Ok(Value::Sum(id, None)))),
                    Some(a) => {
                        let e = self.operand(a, fused, here)?.e();
                        Ex::V(Box::new(move |cx| Ok(Value::Sum(id, Some(Rc::new(e(cx)?.into()))))))
                    }
                }
            }
            Rhs::Tuple(xs) => {
                let es: Vec<E> = xs.iter().map(|a| self.operand(a, fused, here).map(Ex::e)).collect::<R<_>>()?;
                Ex::V(Box::new(move |cx| {
                    let mut vs = Vec::with_capacity(es.len());
                    for e in &es {
                        vs.push(e(cx)?);
                    }
                    Ok(Value::Tuple(Rc::new(vs.into())))
                }))
            }
            Rhs::Closure(c) => self.copy_value(c, fused, here)?,
            Rhs::Apply(a) => self.apply(a, fused, here)?,
            Rhs::Freeze(a) => {
                let src = self.fn_src(a, fused, here)?;
                Ex::V(Box::new(move |cx| src.value(cx, false).map(Value::Fn)))
            }
            Rhs::Then(a, c) => {
                let src = self.fn_src(a, fused, here)?;
                let conv = Arc::new(self.conv(c)?);
                Ex::V(Box::new(move |cx| {
                    let f = src.value(cx, false)?;
                    Ok(Value::Fn(closure_of(FnValue::Then { f, conv: conv.clone(), dicts: cx.dicts.cloned(), table: cx.table.clone() })))
                }))
            }
            Rhs::Convert(c, a) => {
                let e = self.operand(a, fused, here)?.e();
                let conv = self.conv(c)?;
                Ex::V(Box::new(move |cx| {
                    let v = e(cx)?;
                    conv.apply(cx, v)
                }))
            }
            Rhs::Scope(b) => {
                let b = self.block(b)?;
                Ex::V(Box::new(move |cx| scoped(|| b.run(cx))))
            }
            Rhs::Define(g, b) => {
                let b = self.block(b)?;
                let i = self.st.global_var(*g);
                Ex::V(Box::new(move |cx| {
                    let v = b.run(cx)?;
                    super::vars::bind(i, v);
                    Ok(Value::Nothing)
                }))
            }
        })
    }

    // Calls.

    fn arg(&mut self, a: &Atom, function: bool, fused: &mut Vec<(LocalId, Ex)>, here: Here) -> R<Arg> {
        Ok(match function {
            true => Arg::Fn(self.fn_src(a, fused, here)?),
            false => Arg::Val(self.operand(a, fused, here)?),
        })
    }

    fn call(&mut self, c: &'f ir::Call, fused: &mut Vec<(LocalId, Ex)>, here: Here) -> R<Ex> {
        let reads: Vec<Touch> = match c.tail {
            Tail::Loop { .. } => c.args.iter().chain([&c.input]).map(|a| self.touch(a, fused)).collect(),
            Tail::No => Vec::new(),
        };
        let mut args = Vec::new();
        for a in &c.args {
            let function = matches!(a, Atom::Local(l) if self.is_fn(*l));
            args.push(self.arg(a, function, fused, here)?);
        }
        let input = match c.input {
            Atom::Nothing => None,
            ref a => Some(self.operand(a, fused, here)?),
        };
        let dicts = self.dicts(&c.dicts)?;
        let code = CallCode { target: Target::new(self.st, c.f), args: args.into(), input, dicts, depth: c.depth };
        Ok(Ex::V(match c.tail {
            Tail::No => Box::new(move |cx| code.run(cx)),
            Tail::Loop { through } => {
                let params: Vec<Option<bool>> = self.f.params.iter().zip(&c.args).map(|(p, a)| match p.kind {
                    ParamKind::Value => None,
                    ParamKind::Fn => Some(through || *a == Atom::Local(p.local)),
                }).collect();
                match self.tail_puts(c, &params, &reads) {
                    Some((mut puts, input)) => {
                        for (p, a) in puts.iter_mut().zip(&code.args) {
                            if let (Put::Later(at), Arg::Val(Ex::W(_))) = (*p, a) {
                                *p = Put::LaterWord(at);
                            }
                        }
                        let vals = puts.iter().any(|p| matches!(p, Put::Later(_)));
                        let words = puts.iter().any(|p| matches!(p, Put::LaterWord(_)));
                        match (vals, words) {
                            (false, false) => Box::new(move |cx| code.tail_in_frame::<0, 0>(cx, &puts, input)),
                            (false, true) => Box::new(move |cx| code.tail_in_frame::<0, LATER>(cx, &puts, input)),
                            (true, false) => Box::new(move |cx| code.tail_in_frame::<LATER, 0>(cx, &puts, input)),
                            (true, true) => Box::new(move |cx| code.tail_in_frame::<LATER, LATER>(cx, &puts, input)),
                        }
                    }
                    None => Box::new(move |cx| code.tail(cx, &params)),
                }
            }
        }))
    }

    /// What evaluating `a` as an operand of the statement being made may read of the frame.
    fn touch(&self, a: &Atom, fused: &[(LocalId, Ex)]) -> Touch {
        match a {
            Atom::Local(l) if self.is_fn(*l) || fused.iter().any(|(x, _)| x == l) => Touch::Any,
            Atom::Local(l) => Touch::Local(*l),
            _ => Touch::None,
        }
    }

    /// Where the self tail call `c` puts its arguments and the value it is fed, writing the frame
    /// itself; none where its code runs in a frame it cannot write or waits on too many values.
    /// `reads` says what each argument, then the value fed, reads.
    fn tail_puts(&self, c: &ir::Call, params: &[Option<bool>], reads: &[Touch]) -> Option<(Box<[Put]>, Put)> {
        if self.byref || self.sizes.len() != 1 {
            return None;
        }
        let f = self.f;
        let mut puts: Vec<Put> = f.params.iter().zip(&c.args).zip(params).map(|((p, a), k)| match k {
            Some(true) => Put::Keep,
            Some(false) => Put::Fn,
            None if *a == Atom::Local(p.local) && !self.mutable(p.local) => Put::Keep,
            None => self.slot[p.local as usize].map_or(Put::Drop, Put::Now),
        }).collect();
        let input = match (&c.input, f.input.and_then(|l| self.slot[l as usize])) {
            (_, Some(at)) => Put::Now(at),
            (Atom::Nothing, None) => Put::Keep,
            (_, None) => Put::Drop,
        };
        let evaluated: Vec<bool> = puts.iter().chain([&input]).map(|p| !matches!(p, Put::Keep)).collect();
        let mut later = 0;
        for k in 0..puts.len() {
            let Put::Now(at) = puts[k] else { continue };
            let l = f.params[k].local;
            if !matches!(at, At::Own(_)) || (k + 1..evaluated.len()).any(|j| evaluated[j] && (reads[j] == Touch::Any || reads[j] == Touch::Local(l))) {
                puts[k] = Put::Later(at);
                later += 1;
            }
        }
        (later <= LATER).then(|| (puts.into(), input))
    }

    fn builtin(&mut self, bc: &'f ir::BuiltinCall, fused: &mut Vec<(LocalId, Ex)>, here: Here) -> R<Ex> {
        let id = bc.callee.id.ok_or_else(|| format!("the built-in {} made while the program was read", bc.callee.name))?;
        let b: &'static Builtin = &BUILTINS[id];
        let mut args = Vec::new();
        for (k, a) in bc.args.iter().enumerate() {
            if let Atom::Local(l) = a
                && let Some(c) = &self.branches[*l as usize]
            {
                args.push(Arg::Branch(c.clone()));
                continue;
            }
            let function = b.sig.param(k).is_some_and(|p| matches!(p.ty, Ty::Fn(..)));
            args.push(self.arg(a, function, fused, here)?);
        }
        let last = match &bc.last {
            Some(a) => Some(self.operand(a, fused, here)?),
            None => None,
        };
        let dicts = self.dicts(&bc.dicts)?;
        let f = match &b.imp {
            Impl::Native(f) => f.clone(),
            Impl::Declared => {
                let msg = format!("{} is declared without code, which a program read to be lowered does not run", b.name);
                return Ok(Ex::V(Box::new(move |_| Err(Error::new(msg.clone())))));
            }
            _ => return Err(format!("the built-in {} has no code", bc.callee.name)),
        };
        if !b.constrained && f.choose().is_none() && f.words().is_some() && args.iter().all(|a| matches!(a, Arg::Val(_))) {
            let ws = args.into_iter().filter_map(|a| if let Arg::Val(e) = a { Some(e.w()) } else { None }).chain(last.map(Ex::w)).collect();
            return Ok(Ex::W((f.words().expect("its code on words").code)(ws)));
        }
        if !b.constrained && f.choose().is_none() && args.iter().all(|a| matches!(a, Arg::Val(_))) {
            let vals: Box<[Ex]> = args.into_iter().filter_map(|a| if let Arg::Val(e) = a { Some(e) } else { None }).collect();
            return Ok(Ex::V(Box::new(move |cx| plain_call(&f, &vals, &last, cx))));
        }
        let evaluates = args.iter().any(|a| matches!(a, Arg::Val(_) | Arg::Fn(FnSrc::Val(_))));
        let code = BuiltinCode { choose: f.choose().cloned(), f, constrained: b.constrained, args: args.into(), evaluates, last, dicts };
        Ok(Ex::V(Box::new(move |cx| code.run(cx))))
    }

    fn method(&mut self, m: &'f ir::MethodCall, fused: &mut Vec<(LocalId, Ex)>, here: Here) -> R<Ex> {
        if let DictExpr::Impl { imp, subs, .. } = &m.dict
            && subs.is_empty()
            && let Some(f) = on_words(self.st.impl_def(*imp), m.index)
        {
            let mut ws = Vec::new();
            for a in m.args.iter().chain(&m.last) {
                ws.push(self.operand(a, fused, here)?.w());
            }
            return Ok(Ex::W((f.words().expect("its code on words").code)(ws)));
        }
        let dict = self.dict(&m.dict)?;
        let fixed = (!dict.reads_run()).then(|| dict.eval(None));
        let mut args = Vec::new();
        for a in &m.args {
            args.push(match a {
                Atom::Local(l) if self.is_fn(*l) => self.capture(*l, fused, here)?,
                a => self.operand(a, fused, here)?.e(),
            });
        }
        let last = match &m.last {
            Some(a) => Some(self.operand(a, fused, here)?.e()),
            None => None,
        };
        let index = m.index;
        let call = match fixed {
            Some(d) => MethodAt::of(d, index),
            None => MethodAt::Dict(dict),
        };
        Ok(Ex::V(Box::new(move |cx| {
            let mut vals = Vec::with_capacity(args.len());
            for e in &args {
                vals.push(e(cx)?);
            }
            let last = match &last {
                Some(e) => e(cx)?,
                None => Value::Nothing,
            };
            after(call.run(cx, index, &vals, last))
        })))
    }

    fn case(&mut self, c: &'f ir::Case, fused: &mut Vec<(LocalId, Ex)>, here: Here) -> R<Ex> {
        let on = self.operand(&c.on, fused, here)?.e();
        let mut arms: Vec<(Option<crate::sym::Sym>, Form, Option<At>, BlockCode)> = Vec::new();
        let before = self.bound;
        let mut after = before;
        for a in &c.arms {
            self.bound = before;
            let bind = match a.bind {
                Some(l) => self.target_if_read(l)?,
                None => None,
            };
            let body = self.block(&a.body)?;
            after |= self.bound;
            arms.push((a.tag, a.form, bind, body));
        }
        self.bound = after;
        Ok(Ex::V(Box::new(move |cx| {
            let v = on(cx)?;
            let Value::Sum(t, _) = &v else { return Err(Error::new("internal error: case takes apart a value of no sum")) };
            let t = *t;
            let k = arms.iter().position(|a| a.0 == Some(t)).or_else(|| arms.iter().position(|a| a.0.is_none()));
            let Some((_, form, bind, body)) = k.map(|k| &arms[k]) else { return Err(Error::new("internal error: a case without the branch")) };
            if let Some(at) = bind {
                match (form, v) {
                    (Form::Carried, Value::Sum(_, Some(c))) => set(cx, *at, Rc::try_unwrap(c).map_or_else(|c| (**c).clone(), super::eval::Inner::take)),
                    (Form::Whole, v) => set(cx, *at, v),
                    _ => {}
                }
            }
            body.run(cx)
        })))
    }

    fn apply(&mut self, a: &'f ir::Apply, fused: &mut Vec<(LocalId, Ex)>, here: Here) -> R<Ex> {
        let Atom::Local(fl) = a.f else { return Err("an application of no function".into()) };
        let n = self.local(fl).ty.params_of().0.len();
        let given = a.args.len() + usize::from(a.last.is_some());
        let inner: E = match self.inline[fl as usize] {
            Some(c) => self.applied(a, c, fused, here)?,
            None => {
                let f = self.fn_src(&a.f, fused, here)?;
                let args: Vec<E> = a.args.iter().chain(&a.last).map(|x| self.operand(x, fused, here).map(Ex::e)).collect::<R<_>>()?;
                let handed = match &a.handed {
                    Some(h) => Some(self.operand(h, fused, here)?.e()),
                    None => None,
                };
                match given >= n {
                    true => Box::new(move |cx| {
                        let pre = f.pre(cx)?;
                        let x = pack(cx, &args)?;
                        let h = match &handed {
                            Some(e) => Some(e(cx)?),
                            None => None,
                        };
                        let view = cx.view();
                        let fr = f.get(&view, pre);
                        view.env.deeper(|| fr.name(), || fr.call(view.env, x, h))
                    }),
                    false => {
                        let (before, last) = (a.args.len(), a.last.is_some());
                        Box::new(move |cx| {
                            let f = f.value(cx, false)?;
                            let mut given: Vec<Option<Value>> = vec![None; n];
                            for (k, e) in args.iter().enumerate() {
                                let v = e(cx)?;
                                match k < before {
                                    true => given[k] = Some(v),
                                    false if last => given[n - 1] = Some(v),
                                    false => {}
                                }
                            }
                            if let Some(e) = &handed {
                                e(cx)?;
                            }
                            Ok(Value::Fn(closure_of(FnValue::Partial { f, given: given.into() })))
                        })
                    }
                }
            }
        };
        Ok(Ex::V(match a.written.clone() {
            None => inner,
            Some(w) => Box::new(move |cx| {
                let env = cx.env;
                env.deeper(|| w.to_string(), || inner(cx))
            }),
        }))
    }

    /// The function value `c`, made where `a` applies it, run in place: one call deeper, its
    /// parameters and copies bound in this frame.
    fn applied(&mut self, a: &'f ir::Apply, c: &'f ir::Closure, fused: &mut Vec<(LocalId, Ex)>, here: Here) -> R<E> {
        let params: Vec<Option<At>> = c.params.iter().map(|p| self.target_if_read(*p)).collect::<R<_>>()?;
        let mut vals = Vec::new();
        for (k, x) in a.args.iter().chain(&a.last).enumerate() {
            vals.push((self.operand(x, fused, here)?, params.get(k).copied().flatten()));
        }
        let handed = match (c.handed, &a.handed) {
            (Some(_), Some(h)) => Some(self.operand(h, fused, here)?),
            _ => None,
        };
        let hslot = match c.handed {
            Some(h) => self.target_if_read(h)?,
            None => None,
        };
        let last = (hslot.is_some() && handed.is_none()).then(|| params.len().checked_sub(1)).flatten();
        let mut caps = Vec::new();
        for (o, i) in &c.captures {
            let e = self.capture(*o, fused, here)?;
            caps.push((e, self.target_if_read(*i)?));
        }
        let body = self.block(&c.body)?;
        let out = self.conv_opt(&c.out)?;
        let name = c.name.clone();
        Ok(Box::new(move |cx| {
            let mut kept = None;
            for (k, (e, s)) in vals.iter().enumerate() {
                match (s, last == Some(k)) {
                    (Some(at), false) => e.put_cx(cx, *at)?,
                    (s, _) => {
                        let v = e.eval(cx)?;
                        if last == Some(k) {
                            kept = Some(v.clone());
                        }
                        if let Some(at) = s {
                            set(cx, *at, v);
                        }
                    }
                }
            }
            if let Some(hs) = hslot {
                let h = match &handed {
                    Some(e) => e.eval(cx)?,
                    None => kept.unwrap_or(Value::Nothing),
                };
                set(cx, hs, h);
            }
            for (e, s) in &caps {
                let v = e(cx)?;
                if let Some(at) = s {
                    set(cx, *at, v);
                }
            }
            let env = cx.env;
            env.deeper(|| name.to_string(), || run_out(&body, &out, cx))
        }))
    }

    /// The copy a function value takes of the local `o`: a function's value, frozen.
    fn capture(&mut self, o: LocalId, fused: &mut Vec<(LocalId, Ex)>, here: Here) -> R<E> {
        let a = Atom::Local(o);
        match self.is_fn(o) {
            true => {
                let src = self.fn_src(&a, fused, here)?;
                Ok(Box::new(move |cx| src.value(cx, false).map(Value::Fn)))
            }
            false => Ok(self.operand(&a, fused, here)?.e()),
        }
    }

    fn copy_value(&mut self, c: &'f ir::Closure, fused: &mut Vec<(LocalId, Ex)>, here: Here) -> R<Ex> {
        let mut caps = Vec::new();
        for (o, _) in &c.captures {
            caps.push(self.capture(*o, fused, here)?);
        }
        self.sizes.push(Size::default());
        let saved = std::mem::replace(&mut self.bound, !c.captures.is_empty());
        let byref = std::mem::replace(&mut self.byref, false);
        let code = self.copy_code(c);
        self.byref = byref;
        self.bound = saved;
        let size = self.sizes.pop().expect("a frame");
        let code = Arc::new(CopyCode { size, ..code? });
        Ok(Ex::V(Box::new(move |cx| {
            let mut captured = Vec::with_capacity(caps.len());
            for e in &caps {
                captured.push(e(cx)?);
            }
            let id = code.id.eval(&cx.view());
            Ok(Value::Fn(closure_of(FnValue::Copy { code: code.clone(), captured: captured.into(), dicts: cx.dicts.cloned(), id, table: cx.table.clone() })))
        })))
    }

    fn copy_code(&mut self, c: &'f ir::Closure) -> R<CopyCode> {
        let captures = c.captures.iter().map(|(_, i)| self.slot_if_read(*i)).collect();
        let params = c.params.iter().map(|p| self.slot_if_read(*p)).collect();
        let handed = c.handed.and_then(|h| self.slot_if_read(h));
        let at = self.bound;
        let body = self.block(&c.body)?;
        let out = self.conv_opt(&c.out)?;
        self.bound = at;
        let id = match c.id {
            IdRule::Fixed(k) => IdCode::Fixed(self.st.serial(k)),
            IdRule::IfBare(k) if c.captures.is_empty() => IdCode::Fixed(self.st.serial(k)),
            _ => IdCode::None,
        };
        let native = self.native_at(c)?;
        Ok(CopyCode { size: Size::default(), params, handed, captures, body, out, name: c.name.clone(), id, native })
    }

    fn by_ref(&mut self, c: &'f ir::Closure) -> R<ByRef> {
        let byref = std::mem::replace(&mut self.byref, true);
        let r = self.by_ref_code(c);
        self.byref = byref;
        r
    }

    fn by_ref_code(&mut self, c: &'f ir::Closure) -> R<ByRef> {
        let params: Box<[Option<At>]> = c.params.iter().map(|p| self.target_if_read(*p)).collect::<R<_>>()?;
        let id = self.id_code(c.id);
        c.params.iter().for_each(|p| self.reads.bind(*p));
        self.reads.block(&c.body);
        let used = self.reads.take();
        let at = self.bound;
        let body = self.block(&c.body)?;
        let out = self.conv_opt(&c.out)?;
        let after = std::mem::replace(&mut self.bound, at);
        let native = self.native_at(c);
        self.bound = after;
        let native = native?;
        let through = match c.id {
            IdRule::Same(l) => Some(match (self.fnp[l as usize], &self.statics[l as usize]) {
                (Some(k), _) => Through::Param(k),
                (None, Some(s)) => Through::Static(s.clone()),
                (None, None) => Through::Slot(self.slot(l)),
            }),
            _ => None,
        };
        let (mut free, mut free_fns) = (Vec::new(), Vec::new());
        for l in used {
            if let Some(s) = &self.statics[l as usize] {
                free.extend_from_slice(&s.free);
                free_fns.extend_from_slice(&s.free_fns);
            } else if let Some(k) = self.fnp[l as usize] {
                free_fns.push(k);
            } else if let Some(s) = self.slot[l as usize] {
                free.push(s);
            }
        }
        free.sort_unstable();
        free.dedup();
        free_fns.sort_unstable();
        free_fns.dedup();
        Ok(ByRef { reads: params.iter().any(Option::is_some), params, body, out, name: c.name.clone(), value_name: c.value_name.clone(), free: free.into(), free_fns: free_fns.into(), id, through, native })
    }

    /// The call of a built-in the closure `c` is, as a host makes it itself (`ir::Native`).
    fn native_at(&mut self, c: &'f ir::Closure) -> R<Option<Arc<NativeAt>>> {
        let Some(n) = &c.native else { return Ok(None) };
        let Some(id) = n.callee.id else { return Ok(None) };
        let (builtin, junction) = (&BUILTINS[id], n.junction.clone());
        if let ([st], Atom::Local(r)) = (&c.body.stmts[..], &c.body.ret)
            && let StmtKind::Let(l, Rhs::Call(call)) = &st.kind
            && l == r
            && call.args.is_empty()
            && call.dicts.is_empty()
        {
            let code = NativeCode::Def(self.st.def_of(call.f).clone(), OnceLock::new());
            return Ok(Some(Arc::new(NativeAt { builtin, junction, code })));
        }
        let saved = self.bound;
        let vals = self.native_vals(&c.body, id, c.params.clone());
        self.bound = saved;
        Ok(vals?.map(|v| Arc::new(NativeAt { builtin, junction, code: NativeCode::Here(v) })))
    }

    /// The code that evaluates the arguments of the call of the built-in `id` the block `b` gives
    /// the value of (`find_native`) in the frame of `b`: the statements on the way to it that read
    /// none of `given`, then the value and function arguments.
    fn native_vals(&mut self, b: &'f Block, id: usize, mut given: Vec<LocalId>) -> R<Option<NativeVals>> {
        let (mut steps, mut path) = (Vec::new(), Vec::new());
        if !find_native(b, id, &mut given, &mut steps, &mut path) {
            return Ok(None);
        }
        let Some(&(blk, j)) = path.last() else { return Ok(None) };
        let StmtKind::Let(_, Rhs::Builtin(bc)) = &blk.stmts[j].kind else { return Ok(None) };
        let mut before = Vec::new();
        for st in path.iter().flat_map(|(b, j)| &b.stmts[..*j]) {
            if matches!(&st.kind, StmtKind::Let(l, _) if steps.contains(l)) {
                continue;
            }
            self.reads.stmt(st);
            let reads = self.reads.take();
            if reads.iter().any(|l| given.contains(l)) {
                given.extend(stmt_defines(st));
            } else if !matches!(&st.kind, StmtKind::Let(l, _) if self.statics[*l as usize].is_some() || self.branches[*l as usize].is_some()) {
                before.push(st);
            }
        }
        let builtin = &BUILTINS[id];
        let given_arg = |a: &Atom| matches!(a, Atom::Local(l) if given.contains(l));
        if bc.args.iter().any(given_arg) {
            return Ok(None);
        }
        let mut grouped = Vec::new();
        let mut covered = 0;
        let mut k = 0;
        while k < before.len() {
            match before[k].keep.map(|n| n as usize) {
                Some(n) if contiguous(before.get(k..k + n)).is_some_and(|g| matches!(g[n - 1].kind, StmtKind::Let(..))) => {
                    grouped.extend(stmt_defines(before[k + n - 1]));
                    covered += n;
                    k += n;
                }
                _ => k += 1,
            }
        }
        let quick = |a: &Atom| !matches!(a, Atom::Local(l) if !grouped.contains(l));
        let m = builtin.values_end(bc.args.len());
        let pure = covered == before.len() && bc.args.iter().take(m).enumerate().all(|(k, a)| !builtin.is_value(k) || quick(a));
        let stmts = self.seq(&before, &Atom::Nothing, false)?;
        let (mut vals, mut fns) = (Vec::new(), Vec::new());
        for (k, a) in bc.args.iter().enumerate() {
            match builtin.sig.param(k) {
                Some(p) if p.ty.is_step() => fns.push(self.fn_src(a, &mut Vec::new(), Here(0))?),
                _ if k < m && builtin.is_value(k) => vals.push((k, self.operand(a, &mut Vec::new(), Here(0))?)),
                _ => {}
            }
        }
        let kept = pure.then(super::eval::kept_key);
        Ok(Some(NativeVals { size: Size::default(), stmts, m, vals: vals.into(), fns: fns.into(), kept }))
    }

    fn conv_opt(&mut self, c: &Option<Conv>) -> R<Option<Arc<ConvCode>>> {
        Ok(match c {
            Some(c) => Some(Arc::new(self.conv(c)?)),
            None => None,
        })
    }

    fn conv(&mut self, c: &Conv) -> R<ConvCode> {
        Ok(match c {
            Conv::Fn { f, dicts, .. } => ConvCode::Fn(Target::new(self.st, *f), self.dicts(dicts)?),
            Conv::Builtin { callee, dicts, .. } => match callee.id.map(|id| &BUILTINS[id]) {
                Some(b) => match &b.imp {
                    Impl::Native(f) => ConvCode::Native(f.clone(), b.constrained, self.dicts(dicts)?),
                    _ => return Err(format!("the conversion {} runs in place", callee.name)),
                },
                None => ConvCode::Tag(callee.name.name),
            },
        })
    }

    fn dict(&self, d: &DictExpr) -> R<DictCode> {
        dict_code(self.st, d)
    }

    fn dicts(&self, ds: &[DictExpr]) -> R<Dicts> {
        dicts_code(self.st, ds)
    }
}

/// The code that makes the dictionary `d`.
fn dict_code(st: &ir::State, d: &DictExpr) -> R<DictCode> {
    Ok(match d {
        DictExpr::Param(k) => DictCode::Param(*k),
        DictExpr::Impl { imp, subs, .. } => {
            let def = st.impl_def(*imp).clone();
            DictCode::Make(def.tr.clone(), Some(def), subs.iter().map(|s| dict_code(st, s)).collect::<R<_>>()?)
        }
        DictExpr::Tuple { tr, subs } => {
            let t = st.trait_named(*tr).ok_or_else(|| format!("the trait {tr}"))?.clone();
            DictCode::Make(t, None, subs.iter().map(|s| dict_code(st, s)).collect::<R<_>>()?)
        }
    })
}

fn dicts_code(st: &ir::State, ds: &[DictExpr]) -> R<Dicts> {
    Ok(Dicts::new(ds.iter().map(|d| dict_code(st, d)).collect::<R<_>>()?))
}

/// What a call of a method runs: its implementation's `def`, the dictionaries of the
/// implementation's context and its number in the table once found there; its `extern`'s
/// native code and the dictionaries its constraints are; else the method of the dictionary the
/// run makes.
enum MethodAt {
    Def(Arc<ImplDef>, Arc<[Dict]>, OnceLock<u32>),
    Native(NativeFn, Arc<[Dict]>),
    Fixed(Dict),
    Dict(DictCode),
}

impl MethodAt {
    fn of(d: Dict, m: usize) -> MethodAt {
        let (_, imp, subs) = d.parts();
        let Some(imp) = imp else { return MethodAt::Fixed(d) };
        match &imp.methods[m] {
            crate::types::traits::Method::Def { .. } => MethodAt::Def(imp.clone(), subs.into(), OnceLock::new()),
            crate::types::traits::Method::Extern { sig, imp: Impl::Native(f) } => {
                let ctx = imp.context();
                let mine = sig.wheres.iter().map(|w| subs[ctx.iter().position(|c| c == w).expect("a constraint of the context")].clone()).collect();
                MethodAt::Native(f.clone(), mine)
            }
            _ => MethodAt::Fixed(d),
        }
    }

    fn run(&self, cx: &Ctx, m: usize, vals: &[Value], last: Value) -> Result<Value, Error> {
        match self {
            MethodAt::Def(imp, subs, at) => {
                if let Some(&i) = at.get()
                    && let Some(c) = cx.table.methods.values.get(i)
                {
                    return call_method(cx.env, cx.table, c, subs, vals, last);
                }
                let home = table(cx.env.passes);
                let (i, c) = method_code(cx.env.passes, imp, m)?;
                if Arc::ptr_eq(cx.table, home) {
                    at.get_or_init(|| i);
                }
                call_method(cx.env, home, c, subs, vals, last)
            }
            MethodAt::Native(f, mine) if mine.is_empty() => call_native(f, cx.env, vals, Last::Own(last)),
            MethodAt::Native(f, mine) => cx.env.with_state(Rc::new(WhereDicts(mine.clone())), || call_native(f, cx.env, vals, Last::Own(last))),
            MethodAt::Fixed(d) => d.run(m, vals, Last::Own(last), cx.env),
            MethodAt::Dict(code) => code.eval(cx.dicts).run(m, vals, Last::Own(last), cx.env),
        }
    }
}

/// A call of a function.
struct CallCode {
    target: Target,
    args: Box<[Arg]>,
    input: Option<Ex>,
    dicts: Dicts,
    depth: u8,
}

impl CallCode {
    #[inline]
    fn run(&self, cx: &mut Ctx) -> Result<Value, Error> {
        let (code, table) = self.target.code(cx.env.passes, cx.table)?;
        let dicts = self.dicts.eval(cx.dicts);
        with_frame(&code.size, |own, cells| self.in_frame(cx, code, table, dicts, own, cells))
    }

    // Out of line, so `with_frame`'s arms pass the captures as arguments, not as an aggregate copy that stalls store forwarding.
    #[inline(never)]
    fn in_frame(&self, cx: &mut Ctx, code: &FnCode, table: &Arc<Table>, dicts: Option<Arc<[Dict]>>, own: &mut [Value], cells: &[Slot]) -> Result<Value, Error> {
        let mut pres = Vec::new();
        for (a, p) in self.args.iter().zip(code.params.iter()) {
            match (a, p) {
                (Arg::Val(e), ParamAt::Value(Some(at))) => e.put(cx, own, cells, *at)?,
                (Arg::Val(e), ParamAt::Value(None)) => drop(e.eval(cx)?),
                (Arg::Fn(f), ParamAt::Fn(_)) => pres.push(f.pre(cx)?),
                (Arg::Val(e), ParamAt::Fn(_)) => pres.push(Some(fn_of(e.eval(cx)?)?)),
                (Arg::Fn(f), ParamAt::Value(s)) => {
                    let v = Value::Fn(f.value(cx, false)?);
                    if let Some(at) = s {
                        put(own, cells, *at, v);
                    }
                }
                (Arg::Branch(_), _) => return Err(Error::new("internal error: a branch passed to a function")),
            }
        }
        match (&self.input, code.input) {
            (Some(e), Some(at)) => e.put(cx, own, cells, at)?,
            (Some(e), None) => drop(e.eval(cx)?),
            (None, _) => {}
        }
        let env = cx.env;
        let view;
        let mut fns = Vec::new();
        if !pres.is_empty() {
            view = cx.view();
            fns.reserve(pres.len());
            let mut pres = pres.into_iter();
            for (a, p) in self.args.iter().zip(code.params.iter()) {
                if let ParamAt::Fn(_) = p {
                    let pre = pres.next().flatten();
                    fns.push(match a {
                        Arg::Fn(f) => f.get(&view, pre),
                        Arg::Val(_) | Arg::Branch(_) => pre.map_or(FnRef::Gone, FnRef::Val),
                    });
                }
            }
        }
        if code.loops || code.scope {
            return match self.depth {
                0 => code.run(env, table, own, cells, &mut fns, dicts),
                1 => env.deeper(|| short_name(&code.name), || code.run(env, table, own, cells, &mut fns, dicts)),
                k => {
                    let mut once = Some(move || code.run(env, table, own, cells, &mut fns, dicts));
                    deeper_by(env, code.name, k, &mut || once.take().expect("one call")())
                }
            };
        }
        let view = View { env, table, plain: &[], cells, fns: &fns, dicts: dicts.as_ref(), next: None };
        match self.depth {
            0 => code.body.run(&mut Ctx { own, v: &view }),
            1 => env.deeper(|| short_name(&code.name), || code.body.run(&mut Ctx { own, v: &view })),
            k => {
                let mut once = Some(move || code.body.run(&mut Ctx { own, v: &view }));
                deeper_by(env, code.name, k, &mut || once.take().expect("one call")())
            }
        }
    }

    /// The call of the function whose body runs, made in tail position: kept for that body's
    /// next round. `params` says which parameters are function parameters, and of those which
    /// it passes on as they are.
    fn tail(&self, cx: &mut Ctx, params: &[Option<bool>]) -> Result<Value, Error> {
        let next = cx.next.ok_or_else(outside_body)?;
        let (mut vals, mut fns) = {
            let mut n = next.left.borrow_mut();
            (std::mem::take(&mut n.vals), std::mem::take(&mut n.fns))
        };
        vals.clear();
        fns.clear();
        for (k, (a, p)) in self.args.iter().zip(params).enumerate() {
            match (a, p) {
                (Arg::Val(e), None) => vals.push(Some(e.eval(cx)?)),
                (Arg::Fn(f), None) => vals.push(Some(Value::Fn(f.value(cx, false)?))),
                (_, Some(true)) => vals.push(None),
                (Arg::Fn(f), Some(false)) => {
                    vals.push(None);
                    fns.push((k, f.value(cx, matches!(f, FnSrc::Static(_)))?));
                }
                (Arg::Val(e), Some(false)) => {
                    vals.push(None);
                    fns.push((k, fn_of(e.eval(cx)?)?));
                }
                (Arg::Branch(_), _) => return Err(Error::new("internal error: a branch passed to a function")),
            }
        }
        let input = match &self.input {
            Some(e) => e.eval(cx)?,
            None => Value::Nothing,
        };
        let mut n = next.left.borrow_mut();
        n.vals = vals;
        n.fns = fns;
        n.input = Some(input);
        drop(n);
        next.made.set(Taken::Left);
        super::vars::leaving_for_tail_call();
        Ok(Value::Nothing)
    }

    /// `tail` writing the frame itself as `puts` and `input` say: every argument is evaluated
    /// before a parameter another one reads is put, the `V` values and `W` numbers at most it
    /// keeps till then.
    fn tail_in_frame<const V: usize, const W: usize>(&self, cx: &mut Ctx, puts: &[Put], input: Put) -> Result<Value, Error> {
        let next = cx.next.ok_or_else(outside_body)?;
        let mut later: [Value; V] = [const { Value::Nothing }; V];
        let mut words = [0u64; W];
        let (mut n, mut m) = (0, 0);
        let mut made = Taken::InFrame;
        for (k, (a, p)) in self.args.iter().zip(puts).enumerate() {
            match (a, *p) {
                (_, Put::Keep) => {}
                (Arg::Val(e), Put::Now(at)) => e.put_cx(cx, at)?,
                (Arg::Val(e), Put::Later(_)) => {
                    replace(&mut later[n], e.eval(cx)?);
                    n += 1;
                }
                (Arg::Val(Ex::W(w)), Put::LaterWord(_)) => {
                    words[m] = w(cx)?;
                    m += 1;
                }
                (Arg::Val(e), Put::Drop) => drop_value(e.eval(cx)?),
                (Arg::Fn(f), Put::Now(at)) => {
                    let v = Value::Fn(f.value(cx, false)?);
                    set(cx, at, v);
                }
                (Arg::Fn(f), Put::Later(_)) => {
                    replace(&mut later[n], Value::Fn(f.value(cx, false)?));
                    n += 1;
                }
                (Arg::Fn(f), Put::Drop) => drop(f.value(cx, false)?),
                (Arg::Fn(f), Put::Fn) => {
                    let c = f.value(cx, matches!(f, FnSrc::Static(_)))?;
                    next.left.borrow_mut().fns.push((k, c));
                    made = Taken::Left;
                }
                (Arg::Val(e), Put::Fn) => {
                    let c = fn_of(e.eval(cx)?)?;
                    next.left.borrow_mut().fns.push((k, c));
                    made = Taken::Left;
                }
                (_, Put::LaterWord(_)) => return Err(Error::new("internal error: a number kept that is no word")),
                (Arg::Branch(_), _) => return Err(Error::new("internal error: a branch passed to a function")),
            }
        }
        match (&self.input, input) {
            (Some(e), Put::Now(at)) => e.put_cx(cx, at)?,
            (Some(e), _) => drop_value(e.eval(cx)?),
            (None, Put::Now(at)) => set(cx, at, Value::Nothing),
            (None, _) => {}
        }
        if n + m > 0 {
            let (mut i, mut j) = (0, 0);
            for p in puts {
                match *p {
                    Put::Later(at) => {
                        set(cx, at, std::mem::replace(&mut later[i], Value::Nothing));
                        i += 1;
                    }
                    Put::LaterWord(at) => {
                        match at {
                            At::Word(s) => cx.cells[s as usize].word.set(words[j]),
                            at => set(cx, at, Value::Word(words[j])),
                        }
                        j += 1;
                    }
                    _ => {}
                }
            }
        }
        next.made.set(made);
        super::vars::leaving_for_tail_call();
        Ok(Value::Nothing)
    }
}

fn outside_body() -> Error {
    Error::new("internal error: a self tail call outside its function's body")
}

/// The most values a self tail call writing the frame itself keeps until every argument is
/// evaluated.
const LATER: usize = 4;

/// Where a self tail call writing the frame itself puts an argument or the value it is fed.
#[derive(Clone, Copy)]
enum Put {
    /// A function parameter passed on as it is, a value parameter given itself, no value fed.
    Keep,
    /// Evaluated and dropped, its parameter never read.
    Drop,
    /// Put once evaluated: the value fed, or an own value of the frame that nothing evaluated
    /// after it reads, so a failure after it leaves no cell changed.
    Now(At),
    /// Put once every argument is evaluated.
    Later(At),
    /// `Later` of a number its code gives as a word.
    LaterWord(At),
    /// A function argument given anew, which the loop puts.
    Fn,
}

/// What an operand may read of the frame: nothing, one local, or anything.
#[derive(Clone, Copy, PartialEq)]
enum Touch {
    None,
    Local(LocalId),
    Any,
}

fn deeper_by(env: &Run, name: crate::sym::Sym, k: u8, f: &mut dyn FnMut() -> Result<Value, Error>) -> Result<Value, Error> {
    match k {
        0 => f(),
        k => env.deeper(|| short_name(&name), || deeper_by(env, name, k - 1, f)),
    }
}

/// The value of the arguments `args`: the one, or a tuple of several.
fn pack(cx: &mut Ctx, args: &[E]) -> Result<Value, Error> {
    match args {
        [e] => e(cx),
        es => {
            let mut vs = Vec::with_capacity(es.len());
            for e in es {
                vs.push(e(cx)?);
            }
            Ok(Value::Tuple(Rc::new(vs.into())))
        }
    }
}

/// A call of a built-in that takes no function, chooses no branch and has no constraints.
#[inline]
fn plain_call(f: &NativeFn, vals: &[Ex], last: &Option<Ex>, cx: &mut Ctx) -> Result<Value, Error> {
    let go = |cx: &mut Ctx, vs: &[Value]| {
        let last = match last {
            Some(e) => e.eval(cx)?,
            None => Value::Nothing,
        };
        after(f.call(&Call::of_ir(&NoFns, vs, cx.env), Last::Own(last)))
    };
    fn with<const N: usize>(vals: &[Ex], cx: &mut Ctx, go: impl FnOnce(&mut Ctx, &[Value]) -> Result<Value, Error>) -> Result<Value, Error> {
        let mut vs: [Value; N] = std::array::from_fn(|_| Value::Nothing);
        for (v, e) in vs.iter_mut().zip(vals) {
            *v = e.eval(cx)?;
        }
        let r = go(cx, &vs);
        vs.into_iter().for_each(drop_value);
        r
    }
    match vals.len() {
        0 => go(cx, &[]),
        1 => with::<1>(vals, cx, go),
        2 => with::<2>(vals, cx, go),
        3 => with::<3>(vals, cx, go),
        _ => {
            let mut vs = Vec::with_capacity(vals.len());
            for e in vals {
                vs.push(e.eval(cx)?);
            }
            go(cx, &vs)
        }
    }
}

/// A call of a built-in.
struct BuiltinCode {
    f: NativeFn,
    choose: Option<Arc<crate::host::builtins::Choose>>,
    constrained: bool,
    args: Box<[Arg]>,
    /// Some argument is evaluated: a value, or a function value.
    evaluates: bool,
    last: Option<Ex>,
    dicts: Dicts,
}

impl BuiltinCode {
    #[inline]
    fn run(&self, cx: &mut Ctx) -> Result<Value, Error> {
        match (self.evaluates, self.args.len()) {
            (false, _) => self.go(cx, &[]),
            (true, n @ 1..=4) => {
                let mut vals: [Value; 4] = std::array::from_fn(|_| Value::Nothing);
                self.fill(cx, &mut vals[..n])?;
                self.go(cx, &vals[..n])
            }
            (true, n) => {
                let mut vals = vec![Value::Nothing; n];
                self.fill(cx, &mut vals)?;
                self.go(cx, &vals)
            }
        }
    }

    #[inline]
    fn fill(&self, cx: &mut Ctx, vals: &mut [Value]) -> Result<(), Error> {
        for (k, a) in self.args.iter().enumerate() {
            match a {
                Arg::Val(e) => vals[k] = e.eval(cx)?,
                Arg::Fn(FnSrc::Val(e)) => vals[k] = e(cx)?,
                Arg::Fn(_) | Arg::Branch(_) => {}
            }
        }
        Ok(())
    }

    #[inline]
    fn go(&self, cx: &mut Ctx, vals: &[Value]) -> Result<Value, Error> {
        let last = match &self.last {
            Some(e) => e.eval(cx)?,
            None => Value::Nothing,
        };
        let env = cx.env;
        let state = self.constrained.then(|| Rc::new(WhereDicts(self.dicts.eval(cx.dicts).unwrap_or_else(|| Arc::from([])))));
        let run = || -> Result<Value, Error> {
            let (i, v) = {
                let view = cx.view();
                let args = ArgFns { args: &self.args, cx: &view, vals };
                let call = Call::of_ir(&args, vals, env);
                let Some(choose) = &self.choose else { return self.f.call(&call, Last::Own(last)) };
                let (i, v) = choose(&call, Last::Own(last))?;
                failed().map_or(Ok(()), Err)?;
                if !matches!(self.args[i], Arg::Branch(_)) {
                    return args.run(i, v);
                }
                (i, v)
            };
            match &self.args[i] {
                Arg::Branch(b) => b.run(cx, v),
                _ => unreachable!("a branch"),
            }
        };
        let r = match state {
            None => run(),
            Some(s) => env.with_state(s, run),
        };
        after(r)
    }
}

/// The code of the method `m` of `imp`, where it is a typed host function on words given no
/// dictionary.
fn on_words(imp: &ImplDef, m: usize) -> Option<NativeFn> {
    match &imp.methods[m] {
        crate::types::traits::Method::Extern { sig, imp: Impl::Native(f) } if sig.wheres.is_empty() && f.words().is_some() => Some(f.clone()),
        _ => None,
    }
}

/// The function arguments of a call of a built-in, a function value's in `vals`.
struct ArgFns<'a> {
    args: &'a [Arg],
    cx: &'a View<'a>,
    vals: &'a [Value],
}

impl IrArgs for ArgFns<'_> {
    fn len(&self) -> usize {
        self.args.len()
    }

    #[inline]
    fn run(&self, i: usize, v: Value) -> Result<Value, Error> {
        match &self.args[i] {
            Arg::Fn(FnSrc::Static(c)) => c.call(self.cx, v),
            Arg::Fn(FnSrc::Param(k)) => self.cx.fns[*k as usize].call(self.cx.env, v, None),
            Arg::Fn(FnSrc::Val(_)) => match &self.vals[i] {
                Value::Fn(c) => call_closure(self.cx.env, c, v, None),
                _ => Err(Error::new(format!("internal error: argument {i} is no function"))),
            },
            Arg::Val(_) | Arg::Branch(_) => Err(Error::new(format!("internal error: argument {i} is no function to run here"))),
        }
    }

    #[inline]
    fn test(&self, i: usize, v: &Value) -> Result<bool, Error> {
        match &self.args[i] {
            Arg::Fn(FnSrc::Static(c)) => c.test(self.cx, v),
            _ => crate::host::call::nonzero(self.run(i, v.clone())?),
        }
    }

    fn fun(&self, i: usize) -> crate::host::fun::Fun<'_> {
        let f = match &self.args[i] {
            Arg::Fn(FnSrc::Static(c)) => FnRef::ByRef(c, self.cx),
            Arg::Fn(FnSrc::Param(k)) => self.cx.fns[*k as usize].clone(),
            Arg::Fn(FnSrc::Val(_)) => match &self.vals[i] {
                Value::Fn(c) => FnRef::Val(c.clone()),
                _ => FnRef::Gone,
            },
            Arg::Val(_) | Arg::Branch(_) => FnRef::Gone,
        };
        crate::host::fun::Fun::ir(f, self.cx.env)
    }
}

// The IR read.

/// How many times each local of `b` is read, inside its blocks too.
fn count(b: &Block, uses: &mut [u32]) {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| count(b, uses));
    }
    let add = |a: &Atom, uses: &mut [u32]| {
        if let Atom::Local(l) = a {
            uses[*l as usize] += 1;
        }
    };
    for s in &b.stmts {
        match &s.kind {
            StmtKind::Let(_, r) | StmtKind::Do(r) => {
                rhs_atoms(r, &mut |a| add(a, uses));
                for blk in rhs_blocks(r) {
                    count(blk, uses);
                }
            }
            StmtKind::SetGlobal(_, a) | StmtKind::Unpack(_, a) => add(a, uses),
        }
    }
    add(&b.ret, uses);
}

/// The atoms `r` reads itself, not those of its blocks, in the order it reads them.
fn rhs_atoms(r: &Rhs, f: &mut dyn FnMut(&Atom)) {
    match r {
        Rhs::Atom(a) | Rhs::Freeze(a) | Rhs::Then(a, _) | Rhs::Convert(_, a) => f(a),
        Rhs::Global(_) | Rhs::Scope(_) | Rhs::Define(..) => {}
        Rhs::Call(c) => {
            c.args.iter().for_each(&mut *f);
            f(&c.input);
        }
        Rhs::Builtin(c) => c.args.iter().chain(&c.last).for_each(f),
        Rhs::Tuple(xs) => xs.iter().for_each(f),
        Rhs::Same(a, b) => {
            f(a);
            f(b);
        }
        Rhs::Method(m) => m.args.iter().chain(&m.last).for_each(f),
        Rhs::Case(c) => f(&c.on),
        Rhs::Tag(t) => t.value.iter().for_each(f),
        Rhs::Closure(c) => c.captures.iter().for_each(|(o, _)| f(&Atom::Local(*o))),
        Rhs::Apply(a) => {
            f(&a.f);
            a.args.iter().chain(&a.last).chain(&a.handed).for_each(f);
        }
    }
}

fn rhs_blocks(r: &Rhs) -> impl Iterator<Item = &Block> {
    let (one, arms): (Option<&Block>, &[ir::Arm]) = match r {
        Rhs::Case(c) => (None, &c.arms),
        Rhs::Closure(c) => (Some(&c.body), &[]),
        Rhs::Scope(b) | Rhs::Define(_, b) => (Some(b), &[]),
        _ => (None, &[]),
    };
    one.into_iter().chain(arms.iter().map(|a| &a.body))
}

/// Whether the statement `s` binds the local `l`, inside its blocks too.
fn stmt_binds(s: &ir::Stmt, l: LocalId) -> bool {
    match &s.kind {
        StmtKind::Let(x, r) => *x == l || rhs_binds(r, l),
        StmtKind::Do(r) => rhs_binds(r, l),
        StmtKind::Unpack(ls, _) => ls.contains(&Some(l)),
        StmtKind::SetGlobal(..) => false,
    }
}

fn rhs_binds(r: &Rhs, l: LocalId) -> bool {
    let arms = matches!(r, Rhs::Case(c) if c.arms.iter().any(|a| a.bind == Some(l)));
    arms || rhs_blocks(r).any(|b| b.stmts.iter().any(|s| stmt_binds(s, l)))
}

/// The locals a block or statement reads that it does not bind (`generate`'s `free_locals`),
/// each found once: what is bound counted per local, undone by a log as scopes close.
struct Reads {
    bound: Vec<u32>,
    log: Vec<LocalId>,
    seen: Vec<bool>,
    used: Vec<LocalId>,
}

impl Reads {
    fn new(n: usize) -> Reads {
        Reads { bound: vec![0; n], log: Vec::new(), seen: vec![false; n], used: Vec::new() }
    }

    /// What was read since the last `take`, every local unbound again.
    fn take(&mut self) -> Vec<LocalId> {
        self.back(0);
        for &l in &self.used {
            self.seen[l as usize] = false;
        }
        std::mem::take(&mut self.used)
    }

    fn bind(&mut self, l: LocalId) {
        self.bound[l as usize] += 1;
        self.log.push(l);
    }

    fn back(&mut self, mark: usize) {
        while self.log.len() > mark {
            let l = self.log.pop().expect("a bound local");
            self.bound[l as usize] -= 1;
        }
    }

    fn read(&mut self, a: &Atom) {
        if let Atom::Local(l) = a
            && self.bound[*l as usize] == 0
            && !self.seen[*l as usize]
        {
            self.seen[*l as usize] = true;
            self.used.push(*l);
        }
    }

    fn block(&mut self, b: &Block) {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.block(b));
        }
        for s in &b.stmts {
            self.stmt(s);
        }
        self.read(&b.ret);
    }

    /// The statement `s`, the locals it binds bound after it.
    fn stmt(&mut self, s: &ir::Stmt) {
        match &s.kind {
            StmtKind::Let(_, r) | StmtKind::Do(r) => {
                rhs_atoms(r, &mut |a| self.read(a));
                let mark = self.log.len();
                match r {
                    Rhs::Closure(c) => {
                        c.params.iter().copied().chain(c.handed).chain(c.captures.iter().map(|(_, i)| *i)).for_each(|l| self.bind(l));
                        self.block(&c.body);
                        self.back(mark);
                    }
                    Rhs::Case(c) => {
                        for a in &c.arms {
                            a.bind.into_iter().for_each(|l| self.bind(l));
                            self.block(&a.body);
                            self.back(mark);
                        }
                    }
                    Rhs::Scope(blk) | Rhs::Define(_, blk) => self.block(blk),
                    _ => {}
                }
                if let StmtKind::Let(l, _) = &s.kind {
                    self.bind(*l);
                }
            }
            StmtKind::SetGlobal(_, a) => self.read(a),
            StmtKind::Unpack(ls, a) => {
                self.read(a);
                ls.iter().flatten().for_each(|l| self.bind(*l));
            }
        }
    }
}

/// `stmts`, where they follow each other in their block.
fn contiguous<'s, 'f>(stmts: Option<&'s [&'f ir::Stmt]>) -> Option<&'s [&'f ir::Stmt]> {
    let stmts = stmts?;
    let first: *const ir::Stmt = *stmts.first()?;
    stmts.iter().enumerate().all(|(k, s)| std::ptr::eq(*s, first.wrapping_add(k))).then_some(stmts)
}

/// The locals the statement `s` binds for the statements after it.
fn stmt_defines(s: &ir::Stmt) -> Vec<LocalId> {
    match &s.kind {
        StmtKind::Let(l, _) => vec![*l],
        StmtKind::Unpack(ls, _) => ls.iter().flatten().copied().collect(),
        _ => Vec::new(),
    }
}

/// Whether the block `b` gives the value of a call of the built-in `id`: directly, through a
/// scope, or through the step of a junction it calls; `path` gains each block on the way with the
/// place of the statement that leads on, the call's last, `steps` the junctions' steps, `given`
/// their parameters.
fn find_native<'f>(b: &'f Block, id: usize, given: &mut Vec<LocalId>, steps: &mut Vec<LocalId>, path: &mut Vec<(&'f Block, usize)>) -> bool {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| find_native(b, id, given, steps, path));
    }
    let Atom::Local(r) = b.ret else { return false };
    let Some(j) = b.stmts.iter().rposition(|s| matches!(&s.kind, StmtKind::Let(l, _) if *l == r)) else { return false };
    path.push((b, j));
    let args = match &b.stmts[j].kind {
        StmtKind::Let(_, Rhs::Builtin(c)) if c.callee.id == Some(id) => return true,
        StmtKind::Let(_, Rhs::Scope(inner)) => return find_native(inner, id, given, steps, path),
        StmtKind::Let(_, Rhs::Builtin(c)) => &c.args,
        StmtKind::Let(_, Rhs::Call(c)) => &c.args,
        _ => return false,
    };
    let Some(Atom::Local(s)) = args.first() else { return false };
    let step = b.stmts[..j].iter().find_map(|st| match &st.kind {
        StmtKind::Let(x, Rhs::Closure(c)) if x == s && c.kind == ClosureKind::ByRef => Some(c),
        _ => None,
    });
    let Some(step) = step else { return false };
    steps.push(*s);
    given.extend(step.params.iter().copied());
    find_native(&step.body, id, given, steps, path)
}

/// Marks the locals code run while the frame is borrowed binds: inside the closure of a step,
/// where `inside`, every local bound, the closures' parameters and copies too.
fn mark_cells(b: &Block, inside: bool, branch: &[bool], cells: &mut [bool]) {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| mark_cells(b, inside, branch, cells));
    }
    for s in &b.stmts {
        match &s.kind {
            StmtKind::Let(l, r) => {
                if inside {
                    cells[*l as usize] = true;
                }
                let inside = inside || matches!(r, Rhs::Closure(c) if c.kind == ClosureKind::ByRef && !branch[*l as usize]);
                mark_rhs_cells(r, inside, branch, cells);
            }
            StmtKind::Do(r) => mark_rhs_cells(r, inside || matches!(r, Rhs::Closure(c) if c.kind == ClosureKind::ByRef), branch, cells),
            StmtKind::Unpack(ls, _) => {
                if inside {
                    ls.iter().flatten().for_each(|l| cells[*l as usize] = true);
                }
            }
            StmtKind::SetGlobal(..) => {}
        }
    }
}

/// `mark_cells` of `r`, `inside` for a closure where its body runs while the frame is borrowed.
fn mark_rhs_cells(r: &Rhs, inside: bool, branch: &[bool], cells: &mut [bool]) {
    match r {
        Rhs::Closure(c) => {
            if inside {
                c.params.iter().chain(&c.handed).chain(c.captures.iter().map(|(_, i)| i)).for_each(|l| cells[*l as usize] = true);
            }
            mark_cells(&c.body, inside, branch, cells);
        }
        Rhs::Case(c) => {
            for a in &c.arms {
                if inside && let Some(l) = a.bind {
                    cells[l as usize] = true;
                }
                mark_cells(&a.body, inside, branch, cells);
            }
        }
        r => rhs_blocks(r).for_each(|b| mark_cells(b, inside, branch, cells)),
    }
}

/// Marks the locals that functions pass on by their name (`IdRule::Same`).
fn same_ids(b: &Block, named: &mut [bool]) {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| same_ids(b, named));
    }
    for s in &b.stmts {
        if let StmtKind::Let(_, r) | StmtKind::Do(r) = &s.kind {
            if let Rhs::Closure(c) = r
                && let IdRule::Same(l) = c.id
            {
                named[l as usize] = true;
            }
            rhs_blocks(r).for_each(|b| same_ids(b, named));
        }
    }
}

/// Marks the closures of steps that only built-ins choosing among their branches run, as
/// branches written in the same block: every read of them is such an argument there.
fn branches(b: &Block, uses: &[u32], named: &[bool], out: &mut [bool]) {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| branches(b, uses, named, out));
    }
    let mut tail_uses: FastMap<LocalId, u32> = Default::default();
    for s in &b.stmts {
        if let StmtKind::Let(_, Rhs::Builtin(bc)) | StmtKind::Do(Rhs::Builtin(bc)) = &s.kind
            && let Some(b) = bc.callee.id.map(|id| &BUILTINS[id])
            && matches!(&b.imp, Impl::Native(f) if f.choose().is_some())
        {
            for (k, a) in bc.args.iter().enumerate() {
                if let Atom::Local(l) = a
                    && b.sig.param(k).is_some_and(|p| p.tail)
                {
                    *tail_uses.entry(*l).or_insert(0) += 1;
                }
            }
        }
    }
    for s in &b.stmts {
        if let StmtKind::Let(l, Rhs::Closure(c)) = &s.kind
            && c.kind == ClosureKind::ByRef
            && !named[*l as usize]
            && tail_uses.get(l).is_some_and(|n| *n == uses[*l as usize])
        {
            out[*l as usize] = true;
        }
        if let StmtKind::Let(_, r) | StmtKind::Do(r) = &s.kind {
            rhs_blocks(r).for_each(|b| branches(b, uses, named, out));
        }
    }
}
