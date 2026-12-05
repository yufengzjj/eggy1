//! The IR (`ir::lower`) made into closures: each function lowered and made on its first call,
//! its statements nested closures over a frame of slots, each local of the IR that is stored at a
//! slot of its own. A temporary read once by the next statements that read it is made part of
//! their code instead of stored. The closures of function arguments run in the frame they are
//! written in; function values copy what they read.

use super::builtins::{BUILTINS, Builtin, Impl, NativeFn};
use super::call::{Call, IrArgs};
use super::error::Error;
use super::eval::{Closure, Last, Run, Value, failed, no_word_of, scoped};
use super::hash::FastMap;
use super::ir::{self, Atom, Block, ClosureKind, Conv, DictExpr, FnDef, FnId, Form, IdRule, LocalId, LocalKind, ParamKind, Rhs, StmtKind, Tail, Ty};
use super::defs::Def;
use super::program::Compiled;
use super::traits::{Dict, ImplDef, Trait, WhereDicts};
use std::cell::{RefCell, UnsafeCell};
use std::rc::Rc;
use std::sync::{Arc, Mutex, OnceLock};

type E = Box<dyn Fn(&Ctx) -> Result<Value, Error> + Send + Sync>;
type W = Box<dyn Fn(&Ctx) -> Result<u64, Error> + Send + Sync>;
type S = Box<dyn Fn(&Ctx) -> Result<(), Error> + Send + Sync>;
type R<T> = Result<T, String>;

/// The code made so far for a program (`Arena`).
#[derive(Default)]
pub(crate) struct Made(Arc<Arena>);

/// The code made for a program: its functions, by number; the code of the arguments of the call
/// of a built-in a function without parameters is (`NativeCode::Def`), by its definition and the
/// built-in; and the methods that are `def`s, by implementation and place. Code made for it
/// refers to these by `Owned`, never holding them, so that recursion makes no cycle; a function
/// value holds the arena its code was made for.
#[derive(Default)]
pub(crate) struct Arena {
    fns: Mutex<FastMap<FnId, Arc<FnCode>>>,
    vals: Mutex<FastMap<(usize, usize), Option<Arc<NativeVals>>>>,
    methods: Mutex<FastMap<(usize, usize), Arc<MethodCode>>>,
}

/// The arena code was made for; it lives while that code does.
#[derive(Clone, Copy, PartialEq)]
struct Owner(*const Arena);

// SAFETY: an arena is shared by its `Arc`s across threads; `Owner` only names it.
unsafe impl Send for Owner {}
unsafe impl Sync for Owner {}

impl Owner {
    fn of(p: &Compiled) -> Owner {
        Owner(Arc::as_ptr(&p.made.0))
    }

    /// The arena, held once more.
    fn hold(self) -> Arc<Arena> {
        // SAFETY: the code that names the arena is alive, so the arena is (`Arena`).
        unsafe {
            Arc::increment_strong_count(self.0);
            Arc::from_raw(self.0)
        }
    }
}

/// Code an arena holds, which code made for that arena refers to.
struct Owned<T>(*const T);

// SAFETY: the code it points to is `Send + Sync`, held by an arena while the reference lives.
unsafe impl<T: Send + Sync> Send for Owned<T> {}
unsafe impl<T: Send + Sync> Sync for Owned<T> {}

impl<T> Owned<T> {
    /// `c`, which the arena of the code that keeps this reference holds.
    fn of(c: &Arc<T>) -> Owned<T> {
        Owned(Arc::as_ptr(c))
    }

    #[inline]
    fn get(&self) -> &T {
        // SAFETY: the arena that holds it outlives the code that refers to it.
        unsafe { &*self.0 }
    }
}

/// Code borrowed from an arena, or held where it was made for another program's arena.
enum Got<'a, T> {
    Ref(&'a T),
    Own(Arc<T>),
}

impl<T> std::ops::Deref for Got<'_, T> {
    type Target = T;

    fn deref(&self) -> &T {
        match self {
            Got::Ref(c) => c,
            Got::Own(c) => c,
        }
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

/// The code of the function `f` of `p` (`None` its top level), lowered and made where it is not
/// yet.
fn function(p: &Compiled, f: Option<FnId>) -> Result<Arc<FnCode>, Error> {
    if let Some(f) = f
        && let Some(c) = p.made.0.fns.lock().unwrap_or_else(|e| e.into_inner()).get(&f)
    {
        return Ok(c.clone());
    }
    let code = Arc::new(p.with_lowered(f, |fd, st| Cc::new(fd, st, Owner::of(p)).function())?.map_err(Error::new)?);
    Ok(match f {
        Some(f) => p.made.0.fns.lock().unwrap_or_else(|e| e.into_inner()).entry(f).or_insert(code).clone(),
        None => code,
    })
}

/// Runs the top level of `p` (`run::execute_then`).
pub(crate) fn run_program<T>(p: &Compiled, max_depth: u32, f: impl FnOnce() -> T) -> Result<(super::run::Ran, T), Error> {
    super::registry::start();
    super::eval::clear_failed();
    scoped(|| {
        let main = function(p, None)?;
        let env = Run::new(p, max_depth);
        let v = with_slots(main.size, |slots| main.body.run(&Ctx { env: &env, slots, fns: &[], dicts: None, next: None }))?;
        failed().map_or(Ok(()), Err)?;
        let value = main.gives.then_some(v);
        let written = super::run::written(&env, value.as_ref(), p.shows.clone())?;
        Ok((super::run::Ran { value, written }, f()))
    })
}

/// The method `m` of the implementation `imp`, a `def`, on the values `vals` (function values
/// for its function parameters) and `last`, `subs` the dictionaries of the implementation's
/// context: a call one level deeper.
pub(crate) fn run_method(env: &Run, imp: &Arc<ImplDef>, m: usize, subs: &Arc<[Dict]>, vals: &[Value], last: Value) -> Result<Value, Error> {
    call_method(env, &*method_code(env.passes, imp, m)?, subs, vals, last)
}

/// `run_method` of the code `mc`.
fn call_method(env: &Run, mc: &MethodCode, subs: &Arc<[Dict]>, vals: &[Value], last: Value) -> Result<Value, Error> {
    let found;
    let code: &FnCode = match mc.target.known() {
        Some(c) => c,
        None => {
            found = mc.target.find(env)?;
            &found
        }
    };
    let dicts = mc.dicts.eval(Some(subs));
    with_slots(code.size, |slots| {
        let mut fns = Vec::new();
        for (k, p) in code.params.iter().enumerate() {
            let v = || vals.get(k).cloned().unwrap_or_else(|| last.clone());
            match p {
                ParamAt::Value(Some(s)) => slots[*s as usize].set(v()),
                ParamAt::Value(None) => {}
                ParamAt::Fn(_) => fns.push(FnRef::Val(fn_of(v())?)),
            }
        }
        if let Some(s) = code.input {
            slots[s as usize].set(last);
        }
        after(env.deeper(|| code.name.clone(), || code.run(env, slots, fns, dicts)))
    })
}

/// The code of the method `m` of `imp`, a `def`: the function and the dictionaries a call
/// passes it, made once for the program.
struct MethodCode {
    target: Target,
    dicts: Dicts,
}

fn method_code(p: &Compiled, imp: &Arc<ImplDef>, m: usize) -> Result<Arc<MethodCode>, Error> {
    let key = (Arc::as_ptr(imp) as usize, m);
    if let Some(c) = p.made.0.methods.lock().unwrap_or_else(|e| e.into_inner()).get(&key) {
        return Ok(c.clone());
    }
    let made = p.with_method(imp, m, |f, ds, st| -> R<MethodCode> { Ok(MethodCode { target: Target::new(st, Owner::of(p), f), dicts: dicts_code(st, ds)? }) })?;
    let c = Arc::new(made.map_err(Error::new)?);
    Ok(p.made.0.methods.lock().unwrap_or_else(|e| e.into_inner()).entry(key).or_insert(c).clone())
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

    fn fun(&self, i: usize) -> super::fun::Fun<'_> {
        let f = match &self.vals[i] {
            Value::Fn(c) => FnRef::Val(c.clone()),
            _ => FnRef::Gone,
        };
        super::fun::Fun::ir(f, self.env)
    }
}

/// The function `d` of `p` without parameters, as a function argument naming it is
/// (`Compiled::function`).
pub(crate) fn function_of<'p>(p: &'p Compiled, d: &Arc<Def>) -> Result<super::fun::Fun<'p>, Error> {
    let code = p.with_value_of(d, |fd, st| Cc::new(fd, st, Owner::of(p)).function())?.map_err(Error::new)?;
    let env = Run::new(p, super::run::DEFAULT_MAX_DEPTH);
    let v = with_slots(code.size, |slots| code.body.run(&Ctx { env: &env, slots, fns: &[], dicts: None, next: None }))?;
    Ok(super::fun::Fun::ir_own(FnRef::Val(fn_of(v)?), p))
}

/// Runs the top-level steps of `p` from `from` on, after steps that left in their sequences
/// what `before` says, with the values `values` (`ir::Lowering::items`): what they leave, and
/// its values, sequence by sequence.
pub(crate) fn run_items(p: &Compiled, from: usize, before: &[ir::Left], values: &[Vec<Value>]) -> Result<(Vec<ir::Left>, Vec<Vec<Value>>), Error> {
    let (code, left) = p.with_items(from, before, |fd, st| Cc::new(fd, st, Owner::of(p)).function())?;
    let code = code.map_err(Error::new)?;
    let env = Run::new(p, super::run::DEFAULT_MAX_DEPTH);
    let v = with_slots(code.size, |slots| {
        for (p, v) in code.params.iter().zip(values.iter().flatten()) {
            if let ParamAt::Value(Some(s)) = p {
                slots[*s as usize].set(v.clone());
            }
        }
        code.body.run(&Ctx { env: &env, slots, fns: &[], dicts: None, next: None })
    })?;
    failed().map_or(Ok(()), Err)?;
    let Value::Tuple(vs) = v else { return Err(Error::new("internal error: the steps of a session give no tuple")) };
    let mut vs = vs.iter().cloned();
    let values = left.iter().map(|l| vs.by_ref().take(usize::from(l.value.is_some()) + l.vars.len()).collect()).collect();
    Ok((left, values))
}

// Frames.

/// A place of a frame. Code reads a value out by a copy and puts one in whole, holding no
/// reference into it across other code.
pub(crate) struct Slot(UnsafeCell<Value>);

impl Slot {
    fn new() -> Slot {
        Slot(UnsafeCell::new(Value::Nothing))
    }

    fn of(v: Value) -> Slot {
        Slot(UnsafeCell::new(v))
    }

    // SAFETY (all five): a frame is used by one thread, and no reference into a slot outlives
    // the method that makes it; cloning or dropping a value runs no code of the program.
    #[inline]
    fn get(&self) -> Value {
        unsafe { (*self.0.get()).clone() }
    }

    #[inline]
    fn take(&self) -> Value {
        unsafe { std::mem::replace(&mut *self.0.get(), Value::Nothing) }
    }

    #[inline]
    fn set(&self, v: Value) {
        drop(unsafe { std::mem::replace(&mut *self.0.get(), v) });
    }

    #[inline]
    fn clear(&self) {
        let v = unsafe { &mut *self.0.get() };
        if !matches!(v, Value::Nothing) {
            drop(std::mem::replace(v, Value::Nothing));
        }
    }

    #[inline]
    fn set_word(&self, n: u64) {
        unsafe { *self.0.get() = Value::Word(n) };
    }

    #[inline]
    fn word(&self) -> Option<u64> {
        match unsafe { &*self.0.get() } {
            Value::Word(n) => Some(*n),
            _ => None,
        }
    }
}

/// `f` on a frame of at least `n` slots, on the stack where it is small.
#[inline(always)]
fn with_slots<T>(n: usize, f: impl FnOnce(&[Slot]) -> T) -> T {
    fn new<const N: usize>() -> [Slot; N] {
        std::array::from_fn(|_| Slot::new())
    }
    match n {
        0 => f(&[]),
        1..=2 => f(&new::<2>()),
        3..=4 => f(&new::<4>()),
        5..=8 => f(&new::<8>()),
        9..=16 => f(&new::<16>()),
        _ => with_kept_frame(n, f),
    }
}

thread_local! {
    /// The frames of more than 16 slots made so far and no longer in use, cleared.
    static FRAMES: RefCell<Vec<Vec<Slot>>> = const { RefCell::new(Vec::new()) };
}

/// `with_slots` on a frame of the thread's that is free, made where none is.
#[inline(never)]
fn with_kept_frame<T>(n: usize, f: impl FnOnce(&[Slot]) -> T) -> T {
    let mut frame = FRAMES.with(|p| p.borrow_mut().pop()).unwrap_or_default();
    if frame.len() < n {
        frame.resize_with(n, Slot::new);
    }
    let r = f(&frame[..n]);
    frame[..n].iter().for_each(Slot::clear);
    FRAMES.with(|p| p.borrow_mut().push(frame));
    r
}

/// What code runs in: the run, the frame, the function arguments and dictionaries of the call
/// whose frame it is, and where that call loops, the call of itself its body made.
pub(crate) struct Ctx<'a> {
    env: &'a Run<'a>,
    slots: &'a [Slot],
    fns: &'a [FnRef<'a>],
    dicts: Option<&'a Arc<[Dict]>>,
    next: Option<&'a RefCell<Option<Next>>>,
}

impl<'a> Ctx<'a> {
    /// The same frame in the run `env`.
    fn in_run<'b>(&'b self, env: &'b Run<'b>) -> Ctx<'b> {
        Ctx { env, slots: self.slots, fns: self.fns, dicts: self.dicts, next: None }
    }
}

/// How a function argument or value finds the number `Fun::id` gives (`ir::IdRule`): `Fixed`
/// holds it before `fun::Ids::of`; `Param` and `Slot` take a function argument's or the function
/// value's a slot holds.
#[derive(Clone, Copy, Debug)]
pub(crate) enum IdCode {
    None,
    Fixed(u64),
    Param(u32),
    Slot(u32),
}

impl IdCode {
    fn eval(self, cx: &Ctx) -> Option<u64> {
        match self {
            IdCode::None => None,
            IdCode::Fixed(n) => Some(cx.env.passes.ids.of(n)),
            IdCode::Param(k) => cx.fns[k as usize].id(),
            IdCode::Slot(s) => match cx.slots[s as usize].get() {
                Value::Fn(c) => c.id(),
                _ => None,
            },
        }
    }
}

/// A self tail call made: the values of the parameters (none for a function parameter), the
/// function arguments it gives anew, and the value it is fed.
struct Next {
    vals: Vec<Option<Value>>,
    fns: Vec<Option<Closure>>,
    input: Value,
}

/// A function argument: the closure of a step written in a frame, run there, or a function value.
#[derive(Clone)]
pub(crate) enum FnRef<'a> {
    ByRef(&'a Arc<ByRef>, &'a Ctx<'a>),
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
                Some(Through::Slot(s)) => match cx.slots[*s as usize].get() {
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

/// A function value the code of the IR makes; a closure holds the arena of its code.
pub(crate) enum FnValue {
    /// A closure of its own frame, holding copies of what it reads.
    Copy { code: Arc<CopyCode>, captured: Box<[Value]>, dicts: Option<Arc<[Dict]>>, id: Option<u64>, _arena: Arc<Arena> },
    /// The closure of a step, with copies of the slots and function arguments of its frame it
    /// reads (`FnRef::freeze`).
    Frozen { code: Arc<ByRef>, frame: Rc<[Slot]>, fns: Box<[Option<Closure>]>, dicts: Option<Arc<[Dict]>>, shared: bool, id: Option<u64>, _arena: Arc<Arena> },
    /// A function value given its first arguments and its last.
    Partial { f: Closure, given: Box<[Option<Value>]> },
    /// A function value whose result the conversion makes.
    Then { f: Closure, conv: Arc<ConvCode>, dicts: Option<Arc<[Dict]>> },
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
            FnValue::Copy { code, captured, dicts, .. } => with_slots(code.size, |slots| {
                for (s, v) in code.captures.iter().zip(captured.iter()) {
                    if let Some(s) = s {
                        slots[*s as usize].set(v.clone());
                    }
                }
                if let Some(s) = code.handed {
                    slots[s as usize].set(handed.unwrap_or_else(|| last_of(code.params.len(), &v)));
                }
                bind(&code.params, slots, v);
                run_out(&code.body, &code.out, &Ctx { env, slots, fns: &[], dicts: dicts.as_ref(), next: None })
            }),
            FnValue::Frozen { code, frame, fns, dicts, shared, .. } => {
                let fns: Vec<FnRef> = fns.iter().map(|c| c.clone().map_or(FnRef::Gone, FnRef::Val)).collect();
                let run = |slots: &[Slot]| code.call(&Ctx { env, slots, fns: &fns, dicts: dicts.as_ref(), next: None }, v);
                match shared {
                    true => run(frame),
                    false => run(&frame.iter().map(|s| Slot::of(s.get())).collect::<Vec<_>>()),
                }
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
                let all: Rc<[Value]> = given.iter().map(|g| g.clone().or_else(|| more.next()).unwrap_or(Value::Nothing)).collect();
                call_closure(env, f, Value::Tuple(all), None)
            }
            FnValue::Then { f, conv, dicts } => {
                let r = call_closure(env, f, v, handed)?;
                conv.apply(&Ctx { env, slots: &[], fns: &[], dicts: dicts.as_ref(), next: None }, r)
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
#[inline]
fn bind(ps: &[Option<u32>], slots: &[Slot], v: Value) {
    match ps {
        [] => {}
        [p] => {
            if let Some(s) = p {
                slots[*s as usize].set(v);
            }
        }
        ps => {
            if let Value::Tuple(vs) = v {
                for (p, x) in ps.iter().zip(vs.iter()) {
                    if let Some(s) = p {
                        slots[*s as usize].set(x.clone());
                    }
                }
            }
        }
    }
}

/// What `body` gives, made by `out` where it has one.
#[inline(always)]
fn run_out(body: &BlockCode, out: &Option<Arc<ConvCode>>, cx: &Ctx) -> Result<Value, Error> {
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
    fn run(&self, cx: &Ctx) -> Result<Value, Error> {
        for s in self.stmts.iter() {
            s(cx)?;
        }
        self.ret.eval(cx)
    }
}

/// A function: its frame's size, where its parameters go (a slot, none where unread, or a
/// function argument's place), its body.
pub(crate) struct FnCode {
    name: String,
    size: usize,
    params: Box<[ParamAt]>,
    input: Option<u32>,
    scope: bool,
    loops: bool,
    /// For the top level: it has a value.
    gives: bool,
    body: BlockCode,
}

enum ParamAt {
    Value(Option<u32>),
    Fn(u32),
}

impl FnCode {
    /// The call on the frame `slots` its arguments are bound in, its function arguments `fns`.
    fn run<'a>(&self, env: &'a Run<'a>, slots: &'a [Slot], mut fns: Vec<FnRef<'a>>, dicts: Option<Arc<[Dict]>>) -> Result<Value, Error> {
        let mut go = || -> Result<Value, Error> {
            if !self.loops {
                return self.body.run(&Ctx { env, slots, fns: &fns, dicts: dicts.as_ref(), next: None });
            }
            let next = RefCell::new(None);
            loop {
                let r = self.body.run(&Ctx { env, slots, fns: &fns, dicts: dicts.as_ref(), next: Some(&next) });
                super::vars::left_for_tail_call();
                let n = next.borrow_mut().take();
                let (Ok(_), Some(n)) = (&r, n) else { return r };
                for (k, p) in self.params.iter().enumerate() {
                    match p {
                        ParamAt::Value(s) => {
                            if let (Some(s), Some(v)) = (s, n.vals[k].clone()) {
                                slots[*s as usize].set(v);
                            }
                        }
                        ParamAt::Fn(j) => {
                            if let Some(c) = n.fns[k].clone() {
                                fns[*j as usize] = FnRef::Val(c);
                            }
                        }
                    }
                }
                if let Some(s) = self.input {
                    slots[s as usize].set(n.input);
                }
            }
        };
        match self.scope {
            true => scoped(go),
            false => go(),
        }
    }
}

/// The closure of a step run in the frame it is written in.
pub(crate) struct ByRef {
    params: Box<[Option<u32>]>,
    body: BlockCode,
    out: Option<Arc<ConvCode>>,
    name: ir::Text,
    value_name: ir::Text,
    /// The slots and function arguments of its frame it reads, which its function value copies.
    free: Box<[u32]>,
    free_fns: Box<[u32]>,
    /// How it finds the number `Fun::id` gives, as the code made before it left it.
    id: IdCode,
    /// The function it passes on (`FnRef::resolved`).
    through: Option<Through>,
    /// Its body as a call of a built-in (`ir::Native`).
    native: Option<Arc<NativeAt>>,
    owner: Owner,
}

/// The call of a built-in a closure is (`ir::Native`) as a host makes it itself
/// (`fun::NativeCall`).
pub(crate) struct NativeAt {
    builtin: &'static Builtin,
    junction: Option<Arc<super::defs::Def>>,
    code: NativeCode,
}

/// Where the arguments of that call are evaluated: in the closure's frame, or in a frame of its
/// own where the closure calls a function without parameters, made when first asked for.
enum NativeCode {
    Here(NativeVals),
    Def(Target, OnceLock<Option<Owned<NativeVals>>>),
}

/// The code that evaluates the arguments of the call: its frame's size where it has one of its
/// own, the statements before the call, the value arguments by place, `m` of them, and the
/// function arguments; `kept`: where the statements are groups of `Stmt::keep` and the value
/// arguments their values or literals, the number the run keeps the values by while no global
/// variable changes (`kept_key`).
pub(crate) struct NativeVals {
    size: usize,
    stmts: BlockCode,
    m: usize,
    vals: Box<[(usize, Ex)]>,
    fns: Box<[FnSrc]>,
    kept: Option<u64>,
}

impl NativeAt {
    /// The code of its arguments, made where it is not yet; none where it cannot be.
    fn vals(&self, p: &Compiled) -> Option<Got<'_, NativeVals>> {
        match &self.code {
            NativeCode::Here(v) => Some(Got::Ref(v)),
            NativeCode::Def(t, v) => match v.get() {
                Some(c) => c.as_ref().map(|c| Got::Ref(c.get())),
                None => {
                    let c = def_vals(p, &t.def, self.builtin.id);
                    match Owner::of(p) == t.owner {
                        true => v.get_or_init(|| c.as_ref().map(Owned::of)).as_ref().map(|c| Got::Ref(c.get())),
                        false => c.map(Got::Own),
                    }
                }
            },
        }
    }
}

/// The code of the arguments of the call of the built-in `id` the body of the function `d`
/// without parameters is, in a frame of its own, made once for the program.
fn def_vals(p: &Compiled, d: &Arc<Def>, id: usize) -> Option<Arc<NativeVals>> {
    let key = (Arc::as_ptr(d) as usize, id);
    if let Some(v) = p.made.0.vals.lock().unwrap_or_else(|e| e.into_inner()).get(&key) {
        return v.clone();
    }
    let v = made_def_vals(p, d, id).ok().flatten().map(Arc::new);
    p.made.0.vals.lock().unwrap_or_else(|e| e.into_inner()).entry(key).or_insert(v).clone()
}

fn made_def_vals(p: &Compiled, d: &Arc<Def>, id: usize) -> Result<Option<NativeVals>, Error> {
    let f = p.lower_def(d)?;
    let r = p.with_lowered(Some(f), |fd, st| -> R<Option<NativeVals>> {
        if !fd.params.is_empty() || !fd.dicts.is_empty() {
            return Ok(None);
        }
        let mut cc = Cc::new(fd, st, Owner::of(p));
        cc.sizes.push(0);
        let v = cc.native_vals(&fd.body, id, fd.input.into_iter().collect())?;
        let size = cc.sizes.pop().expect("a frame") as usize;
        Ok(v.map(|v| NativeVals { size, ..v }))
    })?;
    r.map_err(Error::new)
}

impl NativeVals {
    /// `f` on the values of the arguments and the function arguments, evaluated in `cx`, the
    /// values those the run keeps where it keeps them.
    fn run(&self, cx: &Ctx, f: &mut dyn FnMut(&[Value], &[super::fun::Fun<'_>])) -> Result<(), Error> {
        let shared = &cx.env.cx.shared;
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
                    shared.keep_value(k, at, &Value::Tuple(Rc::from(&*vals)));
                }
                vals
            }
        };
        match &self.fns[..] {
            [] => f(vals, &[]),
            [s] => f(vals, &[super::fun::Fun::ir(s.get(cx)?, cx.env)]),
            fns => {
                let mut funs = Vec::with_capacity(fns.len());
                for s in fns {
                    funs.push(super::fun::Fun::ir(s.get(cx)?, cx.env));
                }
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
    native: std::cell::OnceCell<Option<(&'static Builtin, Option<Arc<super::defs::Def>>)>>,
    frame: RefCell<Option<Vec<Slot>>>,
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
    pub(crate) fn native(&self, p: &Compiled) -> Option<(&'static Builtin, Option<&super::defs::Def>)> {
        let n = self.native.get_or_init(|| {
            let n = self.native_at()?;
            n.vals(p)?;
            Some((n.builtin, n.junction.clone()))
        });
        n.as_ref().map(|(b, j)| (*b, j.as_deref()))
    }

    fn native_at(&self) -> Option<&NativeAt> {
        match &self.r {
            FnRef::ByRef(c, _) => c.native.as_deref(),
            FnRef::Val(c) => match &*c.0 {
                FnValue::Frozen { code, .. } => code.native.as_deref(),
                FnValue::Copy { code, .. } => code.native.as_deref(),
                _ => None,
            },
            FnRef::Gone => None,
        }
    }

    /// `f` on the values of the arguments of the call it is (`native`), evaluated in the run
    /// `env` where it is written.
    pub(crate) fn with_native(&self, env: &Run, f: &mut dyn FnMut(&[Value], &[super::fun::Fun<'_>])) -> Result<(), Error> {
        let n = self.native_at().expect("a native call");
        let v = n.vals(env.passes).expect("the code of a native call");
        if let NativeCode::Def(..) = &n.code {
            let mut frame = self.frame.take().unwrap_or_default();
            if frame.len() < v.size {
                frame.resize_with(v.size, Slot::new);
            }
            let r = v.run(&Ctx { env, slots: &frame, fns: &[], dicts: None, next: None }, f);
            *self.frame.borrow_mut() = Some(frame);
            return r;
        }
        match &self.r {
            FnRef::ByRef(_, cx) => v.run(&cx.in_run(env), f),
            FnRef::Val(c) => match &*c.0 {
                FnValue::Frozen { frame, fns, dicts, shared, .. } => {
                    let fns: Vec<FnRef> = fns.iter().map(|c| c.clone().map_or(FnRef::Gone, FnRef::Val)).collect();
                    let run = |slots: &[Slot], f: &mut dyn FnMut(&[Value], &[super::fun::Fun<'_>])| {
                        v.run(&Ctx { env, slots, fns: &fns, dicts: dicts.as_ref(), next: None }, f)
                    };
                    match shared {
                        true => run(frame, f),
                        false => run(&frame.iter().map(|s| Slot::of(s.get())).collect::<Vec<_>>(), f),
                    }
                }
                FnValue::Copy { code, captured, dicts, .. } => with_slots(code.size, |slots| {
                    for (s, x) in code.captures.iter().zip(captured.iter()) {
                        if let Some(s) = s {
                            slots[*s as usize].set(x.clone());
                        }
                    }
                    v.run(&Ctx { env, slots, fns: &[], dicts: dicts.as_ref(), next: None }, f)
                }),
                _ => unreachable!("a native call"),
            },
            FnRef::Gone => unreachable!("a native call"),
        }
    }
}

/// Where the function a closure passes on is: a function argument, the closure of a step of
/// the frame, or the function value a slot holds.
enum Through {
    Param(u32),
    Static(Arc<ByRef>),
    Slot(u32),
}

impl ByRef {
    #[inline]
    fn call(&self, cx: &Ctx, v: Value) -> Result<Value, Error> {
        bind(&self.params, cx.slots, v);
        run_out(&self.body, &self.out, cx)
    }

    fn freeze(self: &Arc<ByRef>, cx: &Ctx, shared: bool) -> Closure {
        let id = self.id.eval(cx);
        let frame: Rc<[Slot]> = (0..cx.slots.len()).map(|_| Slot::new()).collect();
        for &s in self.free.iter() {
            frame[s as usize].set(cx.slots[s as usize].get());
        }
        let mut fns: Vec<Option<Closure>> = vec![None; cx.fns.len()];
        for &k in self.free_fns.iter() {
            fns[k as usize] = Some(cx.fns[k as usize].freeze(false));
        }
        closure_of(FnValue::Frozen { code: self.clone(), frame, fns: fns.into(), dicts: cx.dicts.cloned(), shared, id, _arena: self.owner.hold() })
    }
}

/// The closure of a function value: its frame's size, where its parameters, the value it is
/// handed and its copies go, its body and the conversion of its result.
pub(crate) struct CopyCode {
    size: usize,
    params: Box<[Option<u32>]>,
    handed: Option<u32>,
    captures: Box<[Option<u32>]>,
    body: BlockCode,
    out: Option<Arc<ConvCode>>,
    name: ir::Text,
    id: IdCode,
    native: Option<Arc<NativeAt>>,
    owner: Owner,
}

/// A conversion of a value.
pub(crate) enum ConvCode {
    Fn(Target, Dicts),
    Tag(u32),
    Native(NativeFn, bool, Dicts),
}

impl ConvCode {
    fn apply(&self, cx: &Ctx, v: Value) -> Result<Value, Error> {
        match self {
            ConvCode::Fn(t, ds) => {
                let found;
                let code: &FnCode = match t.known() {
                    Some(c) => c,
                    None => {
                        found = t.find(cx.env)?;
                        &found
                    }
                };
                let dicts = ds.eval(cx.dicts);
                with_slots(code.size, |slots| {
                    for p in code.params.iter() {
                        if let ParamAt::Value(Some(s)) = p {
                            slots[*s as usize].set(v.clone());
                        }
                    }
                    if let Some(s) = code.input {
                        slots[s as usize].set(v);
                    }
                    cx.env.deeper(|| code.name.clone(), || code.run(cx.env, slots, Vec::new(), dicts))
                })
            }
            ConvCode::Tag(t) => Ok(Value::Sum(*t, Some(Rc::new(v)))),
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

/// The function a call runs: the definition it was lowered with, the place in `Compiled::defs`
/// a later definition of the same name takes over where it is late bound (`Def::late`), and its
/// code, made on its first call.
pub(crate) struct Target {
    def: Arc<Def>,
    late: Option<usize>,
    owner: Owner,
    /// Its code (`Owned`) once found where it runs in the program it was made for; null before.
    code: std::sync::atomic::AtomicPtr<FnCode>,
}

impl Target {
    fn new(st: &ir::State, owner: Owner, f: FnId) -> Target {
        let def = st.def_of(f).clone();
        let late = def.slot.filter(|_| def.late());
        Target { def, late, owner, code: std::sync::atomic::AtomicPtr::new(std::ptr::null_mut()) }
    }

    /// Its code, where it was found before and no session put a definition in an earlier one's
    /// place.
    #[inline]
    fn known(&self) -> Option<&FnCode> {
        let c = self.code.load(std::sync::atomic::Ordering::Acquire);
        match c.is_null() || REDEFINED.load(std::sync::atomic::Ordering::Relaxed) {
            true => None,
            // SAFETY: `c` is held by the arena of the code this target is part of (`Owned`).
            false => Some(unsafe { &*c }),
        }
    }

    /// Its code: that of the definition that took the place of its own where one did, found and
    /// kept where it runs in the program it was made for.
    #[cold]
    fn find(&self, env: &Run) -> Result<Got<'_, FnCode>, Error> {
        if let Some(d) = self.late.and_then(|i| env.passes.defs.get(i))
            && !Arc::ptr_eq(d, &self.def)
            && d.name == self.def.name
            && d.module == self.def.module
        {
            return code_of(env.passes, d).map(Got::Own);
        }
        let c = self.code.load(std::sync::atomic::Ordering::Acquire);
        if !c.is_null() {
            // SAFETY: as in `known`.
            return Ok(Got::Ref(unsafe { &*c }));
        }
        let made = code_of(env.passes, &self.def)?;
        if Owner::of(env.passes) != self.owner {
            return Ok(Got::Own(made));
        }
        self.code.store(Arc::as_ptr(&made).cast_mut(), std::sync::atomic::Ordering::Release);
        // SAFETY: the arena holds `made` (`function`) and outlives this target.
        Ok(Got::Ref(unsafe { &*Arc::as_ptr(&made) }))
    }
}

/// Whether a session put a definition in the place of one whose code may have been made: until
/// then every `Target` runs the definition it was lowered with.
static REDEFINED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Notes that a session put a definition in the place of an earlier one.
pub(crate) fn redefined() {
    REDEFINED.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// The code of the function a call of `d` runs, lowered and made where it is not yet.
fn code_of(p: &Compiled, d: &Arc<Def>) -> Result<Arc<FnCode>, Error> {
    let f = p.lower_def(d)?;
    function(p, Some(f))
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

    fn fun(&self, _: usize) -> super::fun::Fun<'_> {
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
    #[inline]
    fn get<'a>(&'a self, cx: &'a Ctx<'a>) -> Result<FnRef<'a>, Error> {
        Ok(match self {
            FnSrc::Static(c) => FnRef::ByRef(c, cx),
            FnSrc::Param(k) => cx.fns[*k as usize].clone(),
            FnSrc::Val(e) => FnRef::Val(fn_of(e(cx)?)?),
        })
    }

    /// Its function value.
    fn value(&self, cx: &Ctx, shared: bool) -> Result<Closure, Error> {
        match self {
            FnSrc::Static(c) => Ok(c.freeze(cx, shared)),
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
}

/// What a statement makes of a value: one code read as a value or as a word.
enum Ex {
    V(E),
    W(W),
}

impl Ex {
    #[inline]
    fn eval(&self, cx: &Ctx) -> Result<Value, Error> {
        match self {
            Ex::V(e) => e(cx),
            Ex::W(w) => w(cx).map(Value::Word),
        }
    }

    /// Puts what it gives at `slot`.
    #[inline]
    fn put(&self, cx: &Ctx, slot: &Slot) -> Result<(), Error> {
        match self {
            Ex::V(e) => slot.set(e(cx)?),
            Ex::W(w) => slot.set_word(w(cx)?),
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
            Ex::V(e) => Box::new(move |cx| match e(cx)? {
                Value::Word(n) => Ok(n),
                v => Err(no_word_of("an operand", &v)),
            }),
        }
    }
}

/// The statement that stores what `ex` gives at slot `s`.
fn store(s: u32, ex: Ex) -> S {
    match ex {
        Ex::W(w) => Box::new(move |cx| {
            let n = w(cx)?;
            cx.slots[s as usize].set_word(n);
            Ok(())
        }),
        Ex::V(e) => Box::new(move |cx| {
            let v = e(cx)?;
            cx.slots[s as usize].set(v);
            Ok(())
        }),
    }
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
    /// The slot of each local in the frame of the code it belongs to.
    slot: Vec<Option<u32>>,
    /// The sizes of the frames being made, innermost last.
    sizes: Vec<u32>,
    /// The place among the function arguments of each function parameter.
    fnp: Vec<Option<u32>>,
    statics: Vec<Option<Arc<ByRef>>>,
    /// The function values applied where they are made, their bodies run in place.
    inline: Vec<Option<&'f ir::Closure>>,
    /// Whether the code of the run made so far has bound a local variable (`IdRule::IfBare`).
    bound: bool,
    owner: Owner,
}

impl<'f> Cc<'f> {
    fn new(f: &'f FnDef, st: &'f ir::State, owner: Owner) -> Cc<'f> {
        let n = f.locals.len();
        let mut uses = vec![0; n];
        count(&f.body, &mut uses);
        Cc { f, st, uses, slot: vec![None; n], sizes: Vec::new(), fnp: vec![None; n], statics: vec![None; n], inline: vec![None; n], bound: false, owner }
    }

    fn function(mut self) -> R<FnCode> {
        let f = self.f;
        self.sizes.push(0);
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
        let size = self.sizes.pop().expect("a frame") as usize;
        Ok(FnCode { name: short_name(&f.name), size, params: params.into(), input, scope: f.scope, loops: f.loops, gives: f.body.ret != Atom::Nothing, body })
    }

    fn slot(&mut self, l: LocalId) -> u32 {
        if let Some(s) = self.slot[l as usize] {
            return s;
        }
        let size = self.sizes.last_mut().expect("a frame");
        let s = *size;
        *size += 1;
        self.slot[l as usize] = Some(s);
        s
    }

    fn slot_if_read(&mut self, l: LocalId) -> Option<u32> {
        (self.uses[l as usize] > 0).then(|| self.slot(l))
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
        let stmts: Vec<&'f ir::Stmt> = b.stmts.iter().collect();
        self.seq(&stmts, &b.ret, false)
    }

    /// The code of `stmts`, then the value of `ret`; `kept`: they are the group of `Stmt::keep`
    /// the first one starts.
    fn seq(&mut self, stmts: &[&'f ir::Stmt], ret: &Atom, kept: bool) -> R<BlockCode> {
        self.find_inline(stmts);
        let mut direct = Vec::new();
        for st in stmts {
            direct.extend(self.operands(st).into_iter().flatten());
        }
        if let Atom::Local(l) = ret {
            direct.push(*l);
        }
        direct.sort_unstable();
        let mut out: Vec<S> = Vec::new();
        let mut pending: Vec<(LocalId, Ex)> = Vec::new();
        let mut here: Vec<LocalId> = Vec::new();
        let mut i = 0;
        while i < stmts.len() {
            let st = stmts[i];
            if let Some(n) = st.keep.filter(|_| !(kept && i == 0))
                && let Some((l, code)) = self.kept_group(&stmts[i..], n as usize)?
            {
                self.store(&mut pending, &mut out);
                out.push(code);
                here.push(l);
                i += n as usize;
                continue;
            }
            i += 1;
            match &st.kind {
                StmtKind::Let(l, Rhs::Closure(c)) if c.kind == ClosureKind::ByRef => {
                    let code = self.by_ref(c)?;
                    self.statics[*l as usize] = Some(Arc::new(code));
                    continue;
                }
                StmtKind::Let(l, Rhs::Closure(_)) if self.inline[*l as usize].is_some() => continue,
                _ => {}
            }
            let ops = self.operands(st);
            let k = self.consumable(&pending, &ops);
            let mut fused = pending.split_off(pending.len() - k);
            let deferred = match &st.kind {
                StmtKind::Let(l, _) => self.local(*l).kind == LocalKind::Temp && self.uses[*l as usize] == 1 && direct.binary_search(l).is_ok() && !self.is_static(*l),
                _ => false,
            };
            let code: Option<S> = match &st.kind {
                StmtKind::Let(l, r) if deferred => {
                    let ex = self.rhs(r, &mut fused, &here)?;
                    pending.push((*l, ex));
                    None
                }
                StmtKind::Let(l, r) => {
                    let ex = self.rhs(r, &mut fused, &here)?;
                    self.binds(*l);
                    Some(match self.slot_if_read(*l) {
                        Some(s) => store(s, ex),
                        None => {
                            let e = ex.e();
                            Box::new(move |cx| e(cx).map(drop))
                        }
                    })
                }
                StmtKind::Do(r) => {
                    let e = self.rhs(r, &mut fused, &here)?.e();
                    Some(Box::new(move |cx| e(cx).map(drop)))
                }
                StmtKind::SetGlobal(g, a) => {
                    let e = self.operand(a, &mut fused, &here)?.e();
                    let i = self.st.global_var(*g);
                    Some(Box::new(move |cx| {
                        let v = e(cx)?;
                        super::vars::bind(i, v);
                        Ok(())
                    }))
                }
                StmtKind::Unpack(ls, a) => {
                    let e = self.operand(a, &mut fused, &here)?.e();
                    ls.iter().flatten().for_each(|l| self.binds(*l));
                    let at: Vec<Option<u32>> = ls.iter().map(|l| l.and_then(|l| self.slot_if_read(l))).collect();
                    Some(Box::new(move |cx| {
                        let Value::Tuple(vs) = e(cx)? else { return Err(Error::new("internal error: a tuple taken apart is no tuple")) };
                        for (s, v) in at.iter().zip(vs.iter()) {
                            if let Some(s) = s {
                                cx.slots[*s as usize].set(v.clone());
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
                self.store(&mut pending, &mut out);
                out.push(code);
            }
            if let StmtKind::Let(l, _) = &st.kind {
                here.push(*l);
            }
        }
        let ops = vec![match ret {
            Atom::Local(l) => Some(*l),
            _ => None,
        }];
        let k = self.consumable(&pending, &ops);
        let mut fused = pending.split_off(pending.len() - k);
        self.store(&mut pending, &mut out);
        let ret = self.operand(ret, &mut fused, &here)?;
        Ok(BlockCode { stmts: out.into(), ret })
    }

    /// The statement that puts in its slot the value the group of `Stmt::keep` that starts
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
        let s = self.slot(l);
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
                cx.slots[s as usize].set(v);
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
    fn store(&mut self, pending: &mut Vec<(LocalId, Ex)>, out: &mut Vec<S>) {
        for (l, ex) in pending.drain(..) {
            let s = self.slot(l);
            out.push(store(s, ex));
        }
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
        self.statics[l as usize].is_some() || self.fnp[l as usize].is_some() || self.inline[l as usize].is_some()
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

    /// The code of `a` read by a statement: the value waiting for it in `fused`, else its slot's,
    /// taken where `here` binds it and nothing else reads it.
    fn operand(&mut self, a: &Atom, fused: &mut Vec<(LocalId, Ex)>, here: &[LocalId]) -> R<Ex> {
        let l = match a {
            Atom::Num(n) => {
                let n = *n;
                return Ok(Ex::W(Box::new(move |_| Ok(n))));
            }
            Atom::Text(t) => {
                let t = t.clone();
                return Ok(Ex::V(Box::new(move |_| Ok(Value::Str(t.clone())))));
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
        let s = self.slot(l);
        let take = self.uses[l as usize] == 1 && here.contains(&l) && self.local(l).kind == LocalKind::Temp;
        Ok(match (take, self.local(l).ty.is_num()) {
            (_, true) => Ex::W(Box::new(move |cx| cx.slots[s as usize].word().ok_or_else(|| Error::new("internal error: a number read is no word")))),
            (true, false) => Ex::V(Box::new(move |cx| Ok(cx.slots[s as usize].take()))),
            (false, false) => Ex::V(Box::new(move |cx| Ok(cx.slots[s as usize].get()))),
        })
    }

    fn fn_src(&mut self, a: &Atom, fused: &mut Vec<(LocalId, Ex)>, here: &[LocalId]) -> R<FnSrc> {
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

    fn word(&mut self, a: &Atom, fused: &mut Vec<(LocalId, Ex)>, here: &[LocalId]) -> R<W> {
        Ok(self.operand(a, fused, here)?.w())
    }

    fn rhs(&mut self, r: &'f Rhs, fused: &mut Vec<(LocalId, Ex)>, here: &[LocalId]) -> R<Ex> {
        Ok(match r {
            Rhs::Atom(a) => self.operand(a, fused, here)?,
            Rhs::Global(g) => {
                let i = self.st.global_var(*g);
                Ex::V(Box::new(move |_| Ok(super::vars::value(i))))
            }
            Rhs::Call(c) => self.call(c, fused, here)?,
            Rhs::Builtin(b) => self.builtin(b, fused, here)?,
            Rhs::Op(o, xs) => self.op(o, xs, fused, here)?,
            Rhs::Logic(o, bs) => {
                let bs: Vec<BlockCode> = bs.iter().map(|b| self.block(b)).collect::<R<_>>()?;
                let and = *o == "&&";
                Ex::W(Box::new(move |cx| {
                    for b in &bs {
                        let held = match b.run(cx)? {
                            Value::Word(n) => n != 0,
                            v => return Err(no_word_of(if and { "an operand of &&" } else { "an operand of ||" }, &v)),
                        };
                        if held != and {
                            return Ok(u64::from(held));
                        }
                    }
                    Ok(u64::from(and))
                }))
            }
            Rhs::Same(a, b) => {
                let (a, b) = (self.operand(a, fused, here)?.e(), self.operand(b, fused, here)?.e());
                Ex::W(Box::new(move |cx| Ok(u64::from(a(cx)?.same(&b(cx)?)))))
            }
            Rhs::Method(m) => self.method(m, fused, here)?,
            Rhs::Case(c) => self.case(c, fused, here)?,
            Rhs::Tag(t) => {
                let id = t.id;
                match &t.value {
                    None => Ex::V(Box::new(move |_| Ok(Value::Sum(id, None)))),
                    Some(a) => {
                        let e = self.operand(a, fused, here)?.e();
                        Ex::V(Box::new(move |cx| Ok(Value::Sum(id, Some(Rc::new(e(cx)?))))))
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
                    Ok(Value::Tuple(vs.into()))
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
                    Ok(Value::Fn(closure_of(FnValue::Then { f, conv: conv.clone(), dicts: cx.dicts.cloned() })))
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

    fn op(&mut self, o: &str, xs: &[Atom], fused: &mut Vec<(LocalId, Ex)>, here: &[LocalId]) -> R<Ex> {
        use super::std::Operator;
        let ws: Vec<W> = xs.iter().map(|a| self.word(a, fused, here)).collect::<R<_>>()?;
        let mut ws = ws.into_iter();
        let x = ws.next().ok_or("an operator without operands")?;
        if o == "!" {
            return Ok(Ex::W(Box::new(move |cx| Ok(u64::from(x(cx)? == 0)))));
        }
        let y = ws.next().ok_or("an operator without its second operand")?;
        let op = match o {
            "+" => Operator::Add,
            "-" => Operator::Sub,
            "*" => Operator::Mul,
            "/" => Operator::Div,
            "<" => Operator::Less,
            "==" => Operator::Equal,
            o => return Err(format!("the operator {o}")),
        };
        Ok(Ex::W(match op {
            Operator::Add => Box::new(move |cx| Ok(super::rt::num::add(x(cx)?, y(cx)?))),
            Operator::Sub => Box::new(move |cx| Ok(super::rt::num::sub(x(cx)?, y(cx)?))),
            Operator::Less => Box::new(move |cx| Ok(u64::from(super::rt::num::less_num(x(cx)?, y(cx)?)))),
            op => Box::new(move |cx| Ok(op.words(x(cx)?, y(cx)?))),
        }))
    }

    // Calls.

    fn arg(&mut self, a: &Atom, function: bool, fused: &mut Vec<(LocalId, Ex)>, here: &[LocalId]) -> R<Arg> {
        Ok(match function {
            true => Arg::Fn(self.fn_src(a, fused, here)?),
            false => Arg::Val(self.operand(a, fused, here)?),
        })
    }

    fn call(&mut self, c: &'f ir::Call, fused: &mut Vec<(LocalId, Ex)>, here: &[LocalId]) -> R<Ex> {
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
        let code = CallCode { target: Target::new(self.st, self.owner, c.f), args: args.into(), input, dicts, depth: c.depth };
        Ok(Ex::V(match c.tail {
            Tail::No => Box::new(move |cx| code.run(cx)),
            Tail::Loop { through } => {
                let params: Vec<Option<bool>> = self.f.params.iter().zip(&c.args).map(|(p, a)| match p.kind {
                    ParamKind::Value => None,
                    ParamKind::Fn => Some(through || *a == Atom::Local(p.local)),
                }).collect();
                Box::new(move |cx| code.tail(cx, &params))
            }
        }))
    }

    fn builtin(&mut self, bc: &'f ir::BuiltinCall, fused: &mut Vec<(LocalId, Ex)>, here: &[LocalId]) -> R<Ex> {
        let id = bc.callee.id.ok_or_else(|| format!("the built-in {} made while the program was read", bc.callee.name))?;
        let b: &'static Builtin = &BUILTINS[id];
        let mut args = Vec::new();
        for (k, a) in bc.args.iter().enumerate() {
            let function = b.sig.param(k).is_some_and(|p| matches!(p.ty, Ty::Fn(..)));
            args.push(self.arg(a, function, fused, here)?);
        }
        let last = match &bc.last {
            Some(a) => Some(self.operand(a, fused, here)?),
            None => None,
        };
        let dicts = self.dicts(&bc.dicts)?;
        let f = match &b.imp {
            Impl::Native(f) | Impl::Unstructural(f) => f.clone(),
            Impl::Declared => {
                let msg = format!("{} is declared without code, which a program read to be lowered does not run", b.name);
                return Ok(Ex::V(Box::new(move |_| Err(Error::new(msg.clone())))));
            }
            _ => return Err(format!("the built-in {} runs in place", bc.callee.name)),
        };
        let evaluates = args.iter().any(|a| matches!(a, Arg::Val(_) | Arg::Fn(FnSrc::Val(_))));
        let code = BuiltinCode { choose: f.choose().cloned(), f, constrained: b.constrained, args: args.into(), evaluates, last, dicts };
        Ok(Ex::V(Box::new(move |cx| code.run(cx))))
    }

    fn method(&mut self, m: &'f ir::MethodCall, fused: &mut Vec<(LocalId, Ex)>, here: &[LocalId]) -> R<Ex> {
        let dict = self.dict(&m.dict)?;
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
        let call = match (!dict.reads_run()).then(|| dict.eval(None)) {
            Some(d) => MethodAt::of(d, index, self.owner),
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

    fn case(&mut self, c: &'f ir::Case, fused: &mut Vec<(LocalId, Ex)>, here: &[LocalId]) -> R<Ex> {
        let on = self.operand(&c.on, fused, here)?.e();
        let mut arms: Vec<(Option<u32>, Form, Option<u32>, BlockCode)> = Vec::new();
        let before = self.bound;
        let mut after = before;
        for a in &c.arms {
            self.bound = before;
            let bind = a.bind.and_then(|l| self.slot_if_read(l));
            let body = self.block(&a.body)?;
            after |= self.bound;
            arms.push((a.tag.as_ref().map(|t| t.1), a.form, bind, body));
        }
        self.bound = after;
        Ok(Ex::V(Box::new(move |cx| {
            let v = on(cx)?;
            let Value::Sum(t, _) = &v else { return Err(Error::new("internal error: case takes apart a value of no sum")) };
            let t = *t;
            let k = arms.iter().position(|a| a.0 == Some(t)).or_else(|| arms.iter().position(|a| a.0.is_none()));
            let Some((_, form, bind, body)) = k.map(|k| &arms[k]) else { return Err(Error::new("internal error: a case without the branch")) };
            if let Some(s) = bind {
                match (form, v) {
                    (Form::Carried, Value::Sum(_, Some(c))) => cx.slots[*s as usize].set(Rc::try_unwrap(c).unwrap_or_else(|c| (*c).clone())),
                    (Form::Whole, v) => cx.slots[*s as usize].set(v),
                    _ => {}
                }
            }
            body.run(cx)
        })))
    }

    fn apply(&mut self, a: &'f ir::Apply, fused: &mut Vec<(LocalId, Ex)>, here: &[LocalId]) -> R<Ex> {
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
                        let fr = f.get(cx)?;
                        let x = pack(cx, &args)?;
                        let h = match &handed {
                            Some(e) => Some(e(cx)?),
                            None => None,
                        };
                        cx.env.deeper(|| fr.name(), || fr.call(cx.env, x, h))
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
            Some(w) => Box::new(move |cx| cx.env.deeper(|| w.to_string(), || inner(cx))),
        }))
    }

    /// The function value `c`, made where `a` applies it, run in place: one call deeper, its
    /// parameters and copies bound in this frame.
    fn applied(&mut self, a: &'f ir::Apply, c: &'f ir::Closure, fused: &mut Vec<(LocalId, Ex)>, here: &[LocalId]) -> R<E> {
        let params: Vec<Option<u32>> = c.params.iter().map(|p| self.slot_if_read(*p)).collect();
        let mut vals = Vec::new();
        for (k, x) in a.args.iter().chain(&a.last).enumerate() {
            vals.push((self.operand(x, fused, here)?, params.get(k).copied().flatten()));
        }
        let handed = match (c.handed, &a.handed) {
            (Some(_), Some(h)) => Some(self.operand(h, fused, here)?),
            _ => None,
        };
        let hslot = c.handed.and_then(|h| self.slot_if_read(h));
        let last = (hslot.is_some() && handed.is_none()).then(|| params.len().checked_sub(1)).flatten();
        let mut caps = Vec::new();
        for (o, i) in &c.captures {
            let e = self.capture(*o, fused, here)?;
            caps.push((e, self.slot_if_read(*i)));
        }
        let body = self.block(&c.body)?;
        let out = self.conv_opt(&c.out)?;
        let name = c.name.clone();
        Ok(Box::new(move |cx| {
            let mut kept = None;
            for (k, (e, s)) in vals.iter().enumerate() {
                match (s, last == Some(k)) {
                    (Some(s), false) => e.put(cx, &cx.slots[*s as usize])?,
                    (s, _) => {
                        let v = e.eval(cx)?;
                        if last == Some(k) {
                            kept = Some(v.clone());
                        }
                        if let Some(s) = s {
                            cx.slots[*s as usize].set(v);
                        }
                    }
                }
            }
            if let Some(hs) = hslot {
                let h = match &handed {
                    Some(e) => e.eval(cx)?,
                    None => kept.unwrap_or(Value::Nothing),
                };
                cx.slots[hs as usize].set(h);
            }
            for (e, s) in &caps {
                let v = e(cx)?;
                if let Some(s) = s {
                    cx.slots[*s as usize].set(v);
                }
            }
            cx.env.deeper(|| name.to_string(), || run_out(&body, &out, cx))
        }))
    }

    /// The copy a function value takes of the local `o`: a function's value, frozen.
    fn capture(&mut self, o: LocalId, fused: &mut Vec<(LocalId, Ex)>, here: &[LocalId]) -> R<E> {
        let a = Atom::Local(o);
        match self.is_fn(o) {
            true => {
                let src = self.fn_src(&a, fused, here)?;
                Ok(Box::new(move |cx| src.value(cx, false).map(Value::Fn)))
            }
            false => Ok(self.operand(&a, fused, here)?.e()),
        }
    }

    fn copy_value(&mut self, c: &'f ir::Closure, fused: &mut Vec<(LocalId, Ex)>, here: &[LocalId]) -> R<Ex> {
        let mut caps = Vec::new();
        for (o, _) in &c.captures {
            caps.push(self.capture(*o, fused, here)?);
        }
        self.sizes.push(0);
        let saved = std::mem::replace(&mut self.bound, !c.captures.is_empty());
        let code = self.copy_code(c);
        self.bound = saved;
        let size = self.sizes.pop().expect("a frame") as usize;
        let code = Arc::new(CopyCode { size, ..code? });
        Ok(Ex::V(Box::new(move |cx| {
            let mut captured = Vec::with_capacity(caps.len());
            for e in &caps {
                captured.push(e(cx)?);
            }
            let id = code.id.eval(cx);
            Ok(Value::Fn(closure_of(FnValue::Copy { code: code.clone(), captured: captured.into(), dicts: cx.dicts.cloned(), id, _arena: code.owner.hold() })))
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
        Ok(CopyCode { size: 0, params, handed, captures, body, out, name: c.name.clone(), id, native, owner: self.owner })
    }

    fn by_ref(&mut self, c: &'f ir::Closure) -> R<ByRef> {
        let params = c.params.iter().map(|p| self.slot_if_read(*p)).collect();
        let id = self.id_code(c.id);
        let mut used = Vec::new();
        free_in(&c.body, &mut c.params.clone(), &mut used);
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
        Ok(ByRef { params, body, out, name: c.name.clone(), value_name: c.value_name.clone(), free: free.into(), free_fns: free_fns.into(), id, through, native, owner: self.owner })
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
            let code = NativeCode::Def(Target::new(self.st, self.owner, call.f), OnceLock::new());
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
            let mut reads = Vec::new();
            stmt_reads(st, &mut reads);
            if reads.iter().any(|l| given.contains(l)) {
                given.extend(stmt_defines(st));
            } else if !matches!(&st.kind, StmtKind::Let(l, _) if self.statics[*l as usize].is_some()) {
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
                Some(p) if p.ty.is_step() => fns.push(self.fn_src(a, &mut Vec::new(), &[])?),
                _ if k < m && builtin.is_value(k) => vals.push((k, self.operand(a, &mut Vec::new(), &[])?)),
                _ => {}
            }
        }
        let kept = pure.then(super::eval::kept_key);
        Ok(Some(NativeVals { size: 0, stmts, m, vals: vals.into(), fns: fns.into(), kept }))
    }

    fn conv_opt(&mut self, c: &Option<Conv>) -> R<Option<Arc<ConvCode>>> {
        Ok(match c {
            Some(c) => Some(Arc::new(self.conv(c)?)),
            None => None,
        })
    }

    fn conv(&mut self, c: &Conv) -> R<ConvCode> {
        Ok(match c {
            Conv::Fn { f, dicts, .. } => ConvCode::Fn(Target::new(self.st, self.owner, *f), self.dicts(dicts)?),
            Conv::Builtin { callee, dicts, .. } => match callee.id.map(|id| &BUILTINS[id]) {
                Some(b) => match &b.imp {
                    Impl::Native(f) | Impl::Unstructural(f) => ConvCode::Native(f.clone(), b.constrained, self.dicts(dicts)?),
                    _ => return Err(format!("the conversion {} runs in place", callee.name)),
                },
                None => ConvCode::Tag(super::sums::tag_id(callee.name.rsplit('.').next().unwrap_or(&callee.name))),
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
            let t = st.trait_named(tr).ok_or_else(|| format!("the trait {tr}"))?.clone();
            DictCode::Make(t, None, subs.iter().map(|s| dict_code(st, s)).collect::<R<_>>()?)
        }
    })
}

fn dicts_code(st: &ir::State, ds: &[DictExpr]) -> R<Dicts> {
    Ok(Dicts::new(ds.iter().map(|d| dict_code(st, d)).collect::<R<_>>()?))
}

/// What a call of a method runs: its implementation's `def`, the dictionaries of the
/// implementation's context and its code once found; its `extern`'s native code and the
/// dictionaries its constraints are; else the method of the dictionary the run makes.
enum MethodAt {
    Def(Arc<ImplDef>, Arc<[Dict]>, Owner, OnceLock<Owned<MethodCode>>),
    Native(NativeFn, Arc<[Dict]>),
    Fixed(Dict),
    Dict(DictCode),
}

impl MethodAt {
    fn of(d: Dict, m: usize, owner: Owner) -> MethodAt {
        let (_, imp, subs) = d.parts();
        let Some(imp) = imp else { return MethodAt::Fixed(d) };
        match &imp.methods[m] {
            super::traits::Method::Def { .. } => MethodAt::Def(imp.clone(), subs.into(), owner, OnceLock::new()),
            super::traits::Method::Extern { sig, imp: Impl::Native(f) | Impl::Unstructural(f) } => {
                let ctx = imp.context();
                let mine = sig.wheres.iter().map(|w| subs[ctx.iter().position(|c| c == w).expect("a constraint of the context")].clone()).collect();
                MethodAt::Native(f.clone(), mine)
            }
            _ => MethodAt::Fixed(d),
        }
    }

    fn run(&self, cx: &Ctx, m: usize, vals: &[Value], last: Value) -> Result<Value, Error> {
        match self {
            MethodAt::Def(imp, subs, owner, code) => match code.get() {
                Some(c) => call_method(cx.env, c.get(), subs, vals, last),
                None => {
                    let c = method_code(cx.env.passes, imp, m)?;
                    if Owner::of(cx.env.passes) == *owner {
                        code.get_or_init(|| Owned::of(&c));
                    }
                    call_method(cx.env, &c, subs, vals, last)
                }
            },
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
    fn run(&self, cx: &Ctx) -> Result<Value, Error> {
        let found;
        let code: &FnCode = match self.target.known() {
            Some(c) => c,
            None => {
                found = self.target.find(cx.env)?;
                &found
            }
        };
        let dicts = self.dicts.eval(cx.dicts);
        with_slots(code.size, |slots| {
            let mut fns = Vec::new();
            for (a, p) in self.args.iter().zip(code.params.iter()) {
                match (a, p) {
                    (Arg::Val(e), ParamAt::Value(Some(s))) => e.put(cx, &slots[*s as usize])?,
                    (Arg::Val(e), ParamAt::Value(None)) => drop(e.eval(cx)?),
                    (Arg::Fn(f), ParamAt::Fn(_)) => fns.push(f.get(cx)?),
                    (Arg::Val(e), ParamAt::Fn(_)) => fns.push(FnRef::Val(fn_of(e.eval(cx)?)?)),
                    (Arg::Fn(f), ParamAt::Value(s)) => {
                        let v = Value::Fn(f.value(cx, false)?);
                        if let Some(s) = s {
                            slots[*s as usize].set(v);
                        }
                    }
                }
            }
            match (&self.input, code.input) {
                (Some(e), Some(s)) => e.put(cx, &slots[s as usize])?,
                (Some(e), None) => drop(e.eval(cx)?),
                (None, _) => {}
            }
            match self.depth {
                0 => code.run(cx.env, slots, fns, dicts),
                1 => cx.env.deeper(|| code.name.clone(), || code.run(cx.env, slots, fns, dicts)),
                k => {
                    let mut once = Some(move || code.run(cx.env, slots, fns, dicts));
                    deeper_by(cx.env, &code.name, k, &mut || once.take().expect("one call")())
                }
            }
        })
    }

    /// The call of the function whose body runs, made in tail position: kept for that body's
    /// next round. `params` says which parameters are function parameters, and of those which
    /// it passes on as they are.
    fn tail(&self, cx: &Ctx, params: &[Option<bool>]) -> Result<Value, Error> {
        let mut vals = Vec::with_capacity(self.args.len());
        let mut fns = Vec::with_capacity(self.args.len());
        for (a, p) in self.args.iter().zip(params) {
            match (a, p) {
                (Arg::Val(e), None) => {
                    vals.push(Some(e.eval(cx)?));
                    fns.push(None);
                }
                (Arg::Fn(f), None) => {
                    vals.push(Some(Value::Fn(f.value(cx, false)?)));
                    fns.push(None);
                }
                (_, Some(true)) => {
                    vals.push(None);
                    fns.push(None);
                }
                (Arg::Fn(f), Some(false)) => {
                    vals.push(None);
                    fns.push(Some(f.value(cx, matches!(f, FnSrc::Static(_)))?));
                }
                (Arg::Val(e), Some(false)) => {
                    vals.push(None);
                    fns.push(Some(fn_of(e.eval(cx)?)?));
                }
            }
        }
        let input = match &self.input {
            Some(e) => e.eval(cx)?,
            None => Value::Nothing,
        };
        let next = cx.next.ok_or_else(|| Error::new("internal error: a self tail call outside its function's body"))?;
        *next.borrow_mut() = Some(Next { vals, fns, input });
        super::vars::leaving_for_tail_call();
        Ok(Value::Nothing)
    }
}

fn deeper_by(env: &Run, name: &str, k: u8, f: &mut dyn FnMut() -> Result<Value, Error>) -> Result<Value, Error> {
    match k {
        0 => f(),
        k => env.deeper(|| name.to_string(), || deeper_by(env, name, k - 1, f)),
    }
}

/// The value of the arguments `args`: the one, or a tuple of several.
fn pack(cx: &Ctx, args: &[E]) -> Result<Value, Error> {
    match args {
        [e] => e(cx),
        es => {
            let mut vs = Vec::with_capacity(es.len());
            for e in es {
                vs.push(e(cx)?);
            }
            Ok(Value::Tuple(vs.into()))
        }
    }
}

/// A call of a built-in.
struct BuiltinCode {
    f: NativeFn,
    choose: Option<Arc<super::builtins::Choose>>,
    constrained: bool,
    args: Box<[Arg]>,
    /// Some argument is evaluated: a value, or a function value.
    evaluates: bool,
    last: Option<Ex>,
    dicts: Dicts,
}

impl BuiltinCode {
    #[inline]
    fn run(&self, cx: &Ctx) -> Result<Value, Error> {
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
    fn fill(&self, cx: &Ctx, vals: &mut [Value]) -> Result<(), Error> {
        for (k, a) in self.args.iter().enumerate() {
            match a {
                Arg::Val(e) => vals[k] = e.eval(cx)?,
                Arg::Fn(FnSrc::Val(e)) => vals[k] = e(cx)?,
                Arg::Fn(_) => {}
            }
        }
        Ok(())
    }

    #[inline]
    fn go(&self, cx: &Ctx, vals: &[Value]) -> Result<Value, Error> {
        let last = match &self.last {
            Some(e) => e.eval(cx)?,
            None => Value::Nothing,
        };
        let args = ArgFns { args: &self.args, cx, vals };
        let call = Call::of_ir(&args, vals, cx.env);
        let run = || -> Result<Value, Error> {
            match &self.choose {
                Some(choose) => {
                    let (i, v) = choose(&call, Last::Own(last))?;
                    failed().map_or(Ok(()), Err)?;
                    args.run(i, v)
                }
                None => self.f.call(&call, Last::Own(last)),
            }
        };
        let r = match self.constrained {
            false => run(),
            true => cx.env.with_state(Rc::new(WhereDicts(self.dicts.eval(cx.dicts).unwrap_or_else(|| Arc::from([])))), run),
        };
        after(r)
    }
}

/// The function arguments of a call of a built-in, a function value's in `vals`.
struct ArgFns<'a> {
    args: &'a [Arg],
    cx: &'a Ctx<'a>,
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
            Arg::Val(_) => Err(Error::new(format!("internal error: argument {i} is no function"))),
        }
    }

    fn fun(&self, i: usize) -> super::fun::Fun<'_> {
        let f = match &self.args[i] {
            Arg::Fn(FnSrc::Static(c)) => FnRef::ByRef(c, self.cx),
            Arg::Fn(FnSrc::Param(k)) => self.cx.fns[*k as usize].clone(),
            Arg::Fn(FnSrc::Val(_)) => match &self.vals[i] {
                Value::Fn(c) => FnRef::Val(c.clone()),
                _ => FnRef::Gone,
            },
            Arg::Val(_) => FnRef::Gone,
        };
        super::fun::Fun::ir(f, self.cx.env)
    }
}

// The IR read.

/// How many times each local of `b` is read, inside its blocks too.
fn count(b: &Block, uses: &mut [u32]) {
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
        Rhs::Global(_) | Rhs::Logic(..) | Rhs::Scope(_) | Rhs::Define(..) => {}
        Rhs::Call(c) => {
            c.args.iter().for_each(&mut *f);
            f(&c.input);
        }
        Rhs::Builtin(c) => c.args.iter().chain(&c.last).for_each(f),
        Rhs::Op(_, xs) | Rhs::Tuple(xs) => xs.iter().for_each(f),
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

fn rhs_blocks(r: &Rhs) -> Vec<&Block> {
    match r {
        Rhs::Logic(_, bs) => bs.iter().collect(),
        Rhs::Case(c) => c.arms.iter().map(|a| &a.body).collect(),
        Rhs::Closure(c) => vec![&c.body],
        Rhs::Scope(b) | Rhs::Define(_, b) => vec![b],
        _ => Vec::new(),
    }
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
    arms || rhs_blocks(r).into_iter().any(|b| b.stmts.iter().any(|s| stmt_binds(s, l)))
}

/// The locals `b` reads that it does not bind, `bound` bound (`generate`'s `free_locals`).
fn free_in(b: &Block, bound: &mut Vec<LocalId>, used: &mut Vec<LocalId>) {
    for s in &b.stmts {
        stmt_free(s, bound, used);
    }
    read_free(&b.ret, bound, used);
}

fn read_free(a: &Atom, bound: &[LocalId], used: &mut Vec<LocalId>) {
    if let Atom::Local(l) = a
        && !bound.contains(l)
        && !used.contains(l)
    {
        used.push(*l);
    }
}

/// `free_in` for the statement `s`, the locals it binds added to `bound`.
fn stmt_free(s: &ir::Stmt, bound: &mut Vec<LocalId>, used: &mut Vec<LocalId>) {
    match &s.kind {
        StmtKind::Let(_, r) | StmtKind::Do(r) => {
            rhs_atoms(r, &mut |a| read_free(a, bound, used));
            match r {
                Rhs::Closure(c) => {
                    let mut inner = bound.clone();
                    inner.extend(c.params.iter().copied().chain(c.handed).chain(c.captures.iter().map(|(_, i)| *i)));
                    free_in(&c.body, &mut inner, used);
                }
                Rhs::Case(c) => {
                    for a in &c.arms {
                        let mut inner = bound.clone();
                        inner.extend(a.bind);
                        free_in(&a.body, &mut inner, used);
                    }
                }
                Rhs::Logic(_, bs) => {
                    for blk in bs {
                        free_in(blk, &mut bound.clone(), used);
                    }
                }
                Rhs::Scope(blk) | Rhs::Define(_, blk) => free_in(blk, bound, used),
                _ => {}
            }
            if let StmtKind::Let(l, _) = &s.kind {
                bound.push(*l);
            }
        }
        StmtKind::SetGlobal(_, a) => read_free(a, bound, used),
        StmtKind::Unpack(ls, a) => {
            read_free(a, bound, used);
            bound.extend(ls.iter().flatten().copied());
        }
    }
}

/// `stmts`, where they follow each other in their block.
fn contiguous<'s, 'f>(stmts: Option<&'s [&'f ir::Stmt]>) -> Option<&'s [&'f ir::Stmt]> {
    let stmts = stmts?;
    let first: *const ir::Stmt = *stmts.first()?;
    stmts.iter().enumerate().all(|(k, s)| std::ptr::eq(*s, first.wrapping_add(k))).then_some(stmts)
}

/// The locals the statement `s` reads, inside its blocks too.
fn stmt_reads(s: &ir::Stmt, used: &mut Vec<LocalId>) {
    stmt_free(s, &mut Vec::new(), used);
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
