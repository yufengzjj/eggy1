//! What the code made from the IR (`exec`) runs on: the values a term gives (a list, an ordered
//! sequence of values of one type; a value of a foreign type; a tuple; a value of a sum; a
//! function value), and the run it is in (`Run`: the program, the libraries' states, the nesting
//! of calls, the values of pure arguments kept).

use crate::sema::ast::{Args, Fun, Head, Holds, Pipe, Slot};
use crate::host::builtins::{Builtin, Impl};
use crate::error::Error;
use crate::sema::program::Compiled;
use crate::types::Ty;
use crate::host::value::Obj;
use std::any::{Any, TypeId};
use std::cell::{Cell, RefCell};
use crate::sym::{Name, Sym};
use std::rc::Rc;
use std::thread::LocalKey;

pub(crate) type Steps = Result<Value, Error>;

/// A run of code of the program `passes`.
pub struct Run<'a> {
    pub(crate) passes: &'a Compiled,
    pub(crate) cx: Cx<'a>,
}

/// What host code sees of the run a call is in: the libraries' states, and the nesting of
/// calls and its limit.
pub struct Cx<'a> {
    /// The libraries' states (`with_state`), innermost last; shared by the runs it starts.
    states: Held<'a, RefCell<States>>,
    pub(crate) shared: Held<'a, Shared>,
    /// The program of an in-process run, whose dictionaries a host function runs (`RunDict`).
    passes: Option<&'a Compiled>,
    /// The call of the typed host function given it in process, whose function arguments
    /// `RunStep` and `RunCond` run.
    call: Option<&'a crate::host::call::Call<'a>>,
}

impl Cx<'static> {
    /// The context of a run of code compiled to Rust, no deeper than `max_depth` calls.
    pub fn new(max_depth: u32) -> Cx<'static> {
        let shared = Shared { depth: Cell::new(0), max_depth, values: Default::default(), compiled: true, literals: Rc::from([]) };
        Cx { states: Default::default(), shared: Held::Own(Rc::new(shared)), passes: None, call: None }
    }
}

impl<'a> Cx<'a> {
    /// The context a typed host function is given for the call `c`.
    #[inline]
    pub(crate) fn of_call(c: &'a crate::host::call::Call<'a>) -> Cx<'a> {
        let cx = c.cx();
        Cx { states: Held::Of(&*cx.states), shared: Held::Of(&*cx.shared), passes: cx.passes, call: Some(c) }
    }

    /// The call `of_call` gave it.
    #[inline]
    pub(crate) fn call(&self) -> &'a crate::host::call::Call<'a> {
        self.call.expect("the context of a host function's call")
    }

    /// `f` with `v` as the innermost state of its type, for this run and the runs it starts.
    pub fn with_state<T: Any, R>(&self, v: Rc<T>, f: impl FnOnce() -> R) -> R {
        struct Pop<'s>(&'s RefCell<States>);
        impl Drop for Pop<'_> {
            fn drop(&mut self) {
                self.0.borrow_mut().pop();
            }
        }
        self.states.borrow_mut().push((TypeId::of::<T>(), v));
        let _pop = Pop(&self.states);
        f()
    }

    /// The innermost state of type `T` (`with_state`).
    #[inline]
    pub fn state<T: Any>(&self) -> Option<Rc<T>> {
        let states = self.states.borrow();
        let (_, v) = states.iter().rev().find(|(t, _)| *t == TypeId::of::<T>())?;
        v.clone().downcast().ok()
    }

    /// `f` as a scope: the assignments it makes end with it.
    pub fn scoped<R>(&self, f: impl FnOnce() -> R) -> R {
        match self.shared.compiled {
            true => {
                let _scope = crate::rt::scope::Scope::open();
                f()
            }
            false => scoped(f),
        }
    }

    /// The error a nested run of the run under way recorded and could not return.
    pub fn failed(&self) -> Option<Error> {
        failed()
    }

    /// `text` written to the run's output channel.
    pub fn output(&self, text: &str) {
        match OUTPUT.with(|p| p.borrow().clone()) {
            Some(o) => o(text),
            None => eprint!("{text}"),
        }
    }
}

/// A value a run owns, or borrows from the run that started it.
pub(crate) enum Held<'a, T> {
    Own(Rc<T>),
    Of(&'a T),
}

impl<T> Held<'_, T> {
    /// It borrowed, for a run this one starts.
    #[inline]
    pub(crate) fn lend(&self) -> Held<'_, T> {
        Held::Of(self)
    }
}

impl<T> Clone for Held<'_, T> {
    #[inline]
    fn clone(&self) -> Self {
        match self {
            Held::Own(r) => Held::Own(r.clone()),
            Held::Of(r) => Held::Of(r),
        }
    }
}

impl<T> std::ops::Deref for Held<'_, T> {
    type Target = T;

    #[inline]
    fn deref(&self) -> &T {
        match self {
            Held::Own(r) => r,
            Held::Of(r) => r,
        }
    }
}

impl<T: Default> Default for Held<'_, T> {
    fn default() -> Self {
        Held::Own(Rc::default())
    }
}

/// What a run shares with every run it starts, a function argument's (`fun::Fun`) too: the
/// nesting of calls and its limit, the values of the pure arguments of its calls, and of the
/// program's literals.
pub(crate) struct Shared {
    depth: Cell<u32>,
    max_depth: u32,
    /// The values of the pure arguments the code of the IR keeps (`ir::Stmt::keep`), by the
    /// number of the group of statements (`kept_key`), with the `vars::version` they were
    /// evaluated at; past `KEPT_CALLS` it starts again.
    values: RefCell<crate::hash::FastMap<u64, (u64, Value)>>,
    /// It is the run of code compiled to Rust, whose global variables `rt::scope` keeps.
    compiled: bool,
    /// The program's literals, converted when it started (`exec::literals`), by number.
    literals: Rc<[Value]>,
}

impl Shared {
    pub(crate) fn new(max_depth: u32, literals: Rc<[Value]>) -> Rc<Shared> {
        Rc::new(Shared { depth: Cell::new(0), max_depth, values: Default::default(), compiled: false, literals })
    }

    /// The literal of number `i`.
    #[inline]
    pub(crate) fn literal(&self, i: usize) -> Result<Value, Error> {
        self.literals.get(i).cloned().ok_or_else(|| Error::new(format!("internal error: literal {i} is not converted")))
    }

    /// The value kept for the group of statements numbered `key`, if evaluated at the values the
    /// global variables have now.
    #[inline]
    pub(crate) fn kept_value(&self, key: u64) -> Option<Value> {
        match self.values.borrow().get(&key) {
            Some((at, v)) if *at == super::vars::version() => Some(v.clone()),
            _ => None,
        }
    }

    /// Keeps `v` for the group numbered `key`, evaluated at the version `at`.
    pub(crate) fn keep_value(&self, key: u64, at: u64, v: &Value) {
        let mut values = self.values.borrow_mut();
        if values.len() >= KEPT_CALLS && !values.contains_key(&key) {
            values.clear();
        }
        values.insert(key, (at, v.clone()));
    }

    /// `f` one call deeper, the call one of `name`; past `max_depth` the error that ends the run.
    #[inline]
    pub(crate) fn deeper<R>(&self, name: impl FnOnce() -> String, f: impl FnOnce() -> Result<R, Error>) -> Result<R, Error> {
        struct Up<'s>(&'s Cell<u32>);
        impl Drop for Up<'_> {
            fn drop(&mut self) {
                self.0.set(self.0.get() - 1);
            }
        }
        let depth = self.depth.get();
        if depth >= self.max_depth {
            let msg = format!("recursion deeper than {} calls in {}, the run's limit", self.max_depth, name());
            return Err(Error::new(msg));
        }
        self.depth.set(depth + 1);
        let _up = Up(&self.depth);
        nested(f)
    }
}

/// What a term of the language gives: a value of a foreign type by its carrier (a machine
/// word, a text, a sequence of values, an object of the host), a function value, a tuple of
/// those or a value of a sum, which a value of `X?` is (`Value::none`, `Value::some`).
#[derive(Default)]
pub enum Value {
    Word(u64),
    Float(f64),
    Str(Rc<std::sync::Arc<str>>),
    Seq(Rc<Inner<Vec<Value>>>),
    Obj(Obj),
    Fn(Closure),
    Tuple(Rc<Inner<Vec<Value>>>),
    /// A value of a sum: its tag and the value it carries.
    Sum(Sym, Option<Rc<Inner<Value>>>),
    /// The value of `Ty::Nothing`: what a branch of a tag without a value starts on, and the
    /// places of arguments a call does not evaluate.
    #[default]
    Nothing,
}


/// What a list, a tuple or a value of a sum holds: dropped on a new stack where this one runs
/// low, so no depth of nesting of a value overflows it.
#[derive(Clone, Default)]
pub struct Inner<T: Default>(T);

impl<T: Default> Inner<T> {
    /// What it holds, taken out.
    pub fn take(mut self) -> T {
        std::mem::take(&mut self.0)
    }
}

impl<T: Default> From<T> for Inner<T> {
    fn from(t: T) -> Inner<T> {
        Inner(t)
    }
}

impl<T: Default> std::ops::Deref for Inner<T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.0
    }
}

impl<T: Default> std::ops::DerefMut for Inner<T> {
    fn deref_mut(&mut self) -> &mut T {
        &mut self.0
    }
}

impl<T: Default> Drop for Inner<T> {
    fn drop(&mut self) {
        drop_deep(&mut self.0, T::default);
    }
}

const _: () = assert!(size_of::<Value>() == 16, "a `Result<Value, Error>` returns in registers only at 16 bytes");

impl Clone for Value {
    #[inline]
    fn clone(&self) -> Value {
        match self {
            Value::Word(n) => Value::Word(*n),
            v => v.clone_held(),
        }
    }
}

impl Value {
    #[inline(never)]
    fn clone_held(&self) -> Value {
        match self {
            Value::Word(n) => Value::Word(*n),
            Value::Float(x) => Value::Float(*x),
            Value::Str(s) => Value::Str(s.clone()),
            Value::Seq(g) => Value::Seq(g.clone()),
            Value::Obj(o) => Value::Obj(o.clone()),
            Value::Fn(c) => Value::Fn(c.clone()),
            Value::Tuple(t) => Value::Tuple(t.clone()),
            Value::Sum(t, v) => Value::Sum(*t, v.clone()),
            Value::Nothing => Value::Nothing,
        }
    }

    /// The name of its tag, where it is a value of a sum.
    pub fn tag_name(&self) -> Option<Sym> {
        match self {
            Value::Sum(t, _) => Some(*t),
            _ => None,
        }
    }

    /// The none of `X?`.
    #[inline]
    pub fn none() -> Value {
        Value::Sum(crate::types::sums::opt_ids().0, None)
    }

    /// The `some` of `v`.
    #[inline]
    pub fn some(v: Value) -> Value {
        Value::Sum(crate::types::sums::opt_ids().1, Some(Rc::new(v.into())))
    }

    /// The value of `X?` that `v` is.
    #[inline]
    pub fn opt(v: Option<Value>) -> Value {
        v.map_or_else(Value::none, Value::some)
    }

    /// The value a `some` carries; `None` for none. Of the two tags of `X?`, only `some`
    /// carries a value.
    #[inline]
    pub fn as_some(&self) -> Option<&Value> {
        match self {
            Value::Sum(_, Some(v)) => Some(v),
            _ => None,
        }
    }

    /// `as_some`, owned.
    #[inline]
    pub fn into_some(self) -> Option<Value> {
        match self {
            Value::Sum(_, Some(v)) => Some(Rc::try_unwrap(v).map_or_else(|v| (**v).clone(), Inner::take)),
            _ => None,
        }
    }
}

impl Value {
    /// The elements of a list.
    #[inline]
    pub fn elems(&self) -> &[Value] {
        match self {
            Value::Seq(g) => g,
            v => unreachable!("the check gives a list where elements are read, not {}", kind_of(v)),
        }
    }

    /// `elems`, owned.
    pub fn into_elems(self) -> Vec<Value> {
        match self {
            Value::Seq(g) => Rc::try_unwrap(g).map_or_else(|g| g.to_vec(), Inner::take),
            v => unreachable!("the check gives a list where elements are read, not {}", kind_of(&v)),
        }
    }

    /// Equal values: numbers and texts by value, floats as IEEE 754 compares them (`NaN` equal
    /// to nothing, `0.0` to `-0.0`), lists and tuples position by position, values
    /// of sums by tag and value, foreign values by `Obj::same`; function values are never equal.
    pub fn same(&self, o: &Value) -> bool {
        match (self, o) {
            (Value::Word(a), Value::Word(b)) => a == b,
            (Value::Float(a), Value::Float(b)) => a == b,
            (Value::Str(a), Value::Str(b)) => a == b,
            (Value::Obj(a), Value::Obj(b)) => a.same(b),
            _ if run_low() => on_new_stack(|| self.same(o)),
            (Value::Seq(a), Value::Seq(b)) => a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x.same(y)),
            (Value::Tuple(a), Value::Tuple(b)) => a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x.same(y)),
            (Value::Sum(s, x), Value::Sum(t, y)) => s == t && match (x, y) {
                (Some(x), Some(y)) => x.same(y),
                (x, y) => x.is_none() && y.is_none(),
            },
            _ => false,
        }
    }
}

/// A function value: a closure the code made from the IR made (`exec::FnValue`).
#[derive(Clone)]
pub struct Closure(pub(crate) Rc<super::exec::FnValue>);

impl Closure {
    /// The term it runs, for errors.
    pub(crate) fn name(&self) -> String {
        self.0.name()
    }

    /// The number `Fun::id` gives.
    pub(crate) fn id(&self) -> Option<u64> {
        self.0.id()
    }
}

/// The value a function is applied to for its last parameter: the value a step takes, or the one an
/// expression reads.
pub enum Last<'s> {
    Own(Value),
    Ref(&'s Value),
}

impl Last<'_> {
    #[inline]
    pub fn get(&self) -> &Value {
        match self {
            Last::Own(v) => v,
            Last::Ref(v) => v,
        }
    }

    #[inline]
    pub fn value(self) -> Value {
        match self {
            Last::Own(v) => v,
            Last::Ref(v) => v.clone(),
        }
    }
}

/// Whether the check found no junction for the step `p`, which is then the function value of
/// its call.
#[inline]
pub(crate) fn flows_not(p: &Pipe) -> bool {
    let c = match p {
        Pipe::App(_, args) => &args.cell,
        Pipe::Apply(a) => &a.feed,
        Pipe::Var(Slot::Param(_, _, c) | Slot::Local(_, Holds::Fn(_, c))) => c,
        _ => return false,
    };
    c.unfilled()
}

pub(crate) fn kind_of(v: &Value) -> String {
    match v {
        Value::Word(_) => "a word".into(),
        Value::Float(_) => "a float".into(),
        Value::Str(_) => "a str".into(),
        Value::Seq(_) => "a seq".into(),
        Value::Obj(o) => format!("a {}", o.type_name()),
        Value::Fn(_) => "a function".into(),
        Value::Tuple(_) => "a tuple".into(),
        Value::Sum(..) => "a value of a sum".into(),
        Value::Nothing => "no value".into(),
    }
}

impl<'a> Run<'a> {
    /// A run of `passes` that starts no deeper than `max_depth` calls allow, its literals
    /// `literals`.
    pub(crate) fn new(passes: &'a Compiled, max_depth: u32, literals: Rc<[Value]>) -> Run<'a> {
        Run::nested(passes, Held::Own(Shared::new(max_depth, literals)))
    }

    /// A run of its own with no states, sharing `shared`.
    pub(crate) fn nested(passes: &'a Compiled, shared: Held<'a, Shared>) -> Run<'a> {
        Run { passes, cx: Cx { states: Default::default(), shared, passes: Some(passes), call: None } }
    }

    /// The in-process run whose context is `cx`, its states and what it shares borrowed.
    pub(crate) fn of_cx(cx: &'a Cx<'_>) -> Run<'a> {
        let passes = cx.passes.expect("the context of a run in process");
        Run { passes, cx: Cx { states: Held::Of(&*cx.states), shared: Held::Of(&*cx.shared), passes: Some(passes), call: None } }
    }

    #[inline]
    pub(crate) fn deeper<R>(&self, name: impl FnOnce() -> String, f: impl FnOnce() -> Result<R, Error>) -> Result<R, Error> {
        self.cx.shared.deeper(name, f)
    }

    /// `f` with `v` as the innermost state of its type, for this run and the runs it starts.
    #[inline]
    pub fn with_state<T: Any, R>(&self, v: Rc<T>, f: impl FnOnce() -> R) -> R {
        self.cx.with_state(v, f)
    }

    /// The innermost state of type `T` (`with_state`).
    #[inline]
    pub fn state<T: Any>(&self) -> Option<Rc<T>> {
        self.cx.state()
    }

    /// The dictionaries the call `args` passes, made in this run; none for a call of a function
    /// without constraints.
    pub(crate) fn call_dicts(&self, args: &Args) -> Option<std::sync::Arc<[crate::types::traits::Dict]>> {
        let ds = args.cell.dicts()?;
        if let Some(b) = &ds.built {
            return Some(b.clone());
        }
        Some(ds.srcs.iter().map(|s| s.get(None)).collect())
    }
}

/// The error where the expression written `e` gives a value that is no word, which the check
/// rules out.
pub(crate) fn no_word_of(e: &str, v: &Value) -> Error {
    let k = kind_of(v);
    Error::new(format!("internal error: {e} gives {k}, no word, which the check should have \
        reported"))
}

/// `f` as a scope (a sequence, `scope` or a pipeline run): an assignment inside it ends
/// with it.
pub(crate) fn scoped<R>(f: impl FnOnce() -> R) -> R {
    super::vars::in_scope(f)
}

thread_local! {
    /// The first error of the run under way that a nested run could not return.
    static FAILED: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
    /// `FAILED` holds an error.
    static ANY_FAILED: Cell<bool> = const { Cell::new(false) };
}

/// Records `e` as the run's error: every later step and `run` give it.
pub(crate) fn fail(e: &Error) {
    FAILED.with(|f| {
        f.borrow_mut().get_or_insert_with(|| e.to_string());
    });
    ANY_FAILED.with(|a| a.set(true));
}

/// The error recorded by `fail` in the run under way.
#[inline]
pub(crate) fn failed() -> Option<Error> {
    match ANY_FAILED.with(Cell::get) {
        false => None,
        true => FAILED.with(|f| f.borrow().clone()).map(Error::new),
    }
}

/// Forgets the error `fail` recorded, for a program that starts.
pub(crate) fn clear_failed() {
    FAILED.with(|f| f.borrow_mut().take());
    ANY_FAILED.with(|a| a.set(false));
}

/// The stack a call of a run needs left, else it continues on a new one of `STACK_SEGMENT`
/// bytes: more than the work between two nested calls takes (an egglog run, a pass), which ran
/// on 1 MB stacks (a Windows main thread) before.
const RED_ZONE: usize = 1 << 20;
/// What a walk over a program's tree needs left at each level, its frames to the next level
/// in a debug build included.
const WALK_ZONE: usize = 256 << 10;
const STACK_SEGMENT: usize = 8 << 20;

thread_local! {
    /// The address above which the stack has `RED_ZONE` bytes left, and `WALK_ZONE`; `usize::MAX`
    /// where it is not known, on a stack `stacker::grow` made.
    static RUN_LOW: Cell<usize> = const { Cell::new(usize::MAX) };
    static WALK_LOW: Cell<usize> = const { Cell::new(usize::MAX) };
}

/// Whether the stack has less than `WALK_ZONE` bytes left: a walk over a program's tree then
/// goes on with the level it is at `on_new_stack`, so no depth of nesting overflows it.
#[inline(always)]
pub fn stack_low() -> bool {
    low(&WALK_LOW, WALK_ZONE)
}

/// `f` one level deeper in a walk over a program's tree, on a new stack where this one runs low.
#[inline(always)]
pub fn deep<R>(f: impl FnOnce() -> R) -> R {
    match stack_low() {
        true => on_new_stack(f),
        false => f(),
    }
}

/// `f`, code of a run nested in the code that runs it, on a new stack where this one has less
/// than `RED_ZONE` left, as a call one level deeper.
#[inline(always)]
pub(crate) fn nested<R>(f: impl FnOnce() -> R) -> R {
    match !past(&RUN_LOW) || stack_left(&RUN_LOW, RED_ZONE) {
        true => f(),
        false => on_new_stack(f),
    }
}

/// Whether the stack has less than `RED_ZONE` bytes left: code of a run that recurses once per
/// level of a value then goes on `on_new_stack`.
#[inline(always)]
pub(crate) fn run_low() -> bool {
    low(&RUN_LOW, RED_ZONE)
}

/// Whether the stack has less than `zone` bytes left, the address above which it has them kept
/// in `low`.
#[inline(always)]
fn low(low: &'static LocalKey<Cell<usize>>, zone: usize) -> bool {
    past(low) && !stack_left(low, zone)
}

/// Whether the stack is at or past the address `low` keeps.
#[inline(always)]
fn past(low: &'static LocalKey<Cell<usize>>) -> bool {
    let here = 0u8;
    std::ptr::from_ref(&here).addr() <= low.with(Cell::get)
}

/// Drops `t` on a new stack where this one runs low, `empty()` left in its place: a part of a
/// program's tree or of a value, whose drop goes on to its parts.
#[inline(always)]
pub(crate) fn drop_deep<T>(t: &mut T, empty: fn() -> T) {
    if past(&WALK_LOW) {
        drop_low(t, empty);
    }
}

#[cold]
#[inline(never)]
fn drop_low<T>(t: &mut T, empty: fn() -> T) {
    if !stack_left(&WALK_LOW, WALK_ZONE) {
        let t = std::mem::replace(t, empty());
        on_new_stack(|| drop(t));
    }
}

/// `f` on a new stack of `STACK_SEGMENT` bytes.
#[cold]
#[inline(never)]
pub fn on_new_stack<R>(f: impl FnOnce() -> R) -> R {
    let saved = (RUN_LOW.with(|l| l.replace(usize::MAX)), WALK_LOW.with(|l| l.replace(usize::MAX)));
    let r = stacker::grow(STACK_SEGMENT, f);
    RUN_LOW.with(|l| l.set(saved.0));
    WALK_LOW.with(|l| l.set(saved.1));
    r
}

/// Whether the stack has `zone` bytes left, the address above which it has them kept in `low`.
#[cold]
#[inline(never)]
fn stack_left(low: &'static LocalKey<Cell<usize>>, zone: usize) -> bool {
    let here = 0u8;
    let at = std::ptr::from_ref(&here).addr();
    match stacker::remaining_stack() {
        Some(left) if left >= zone => {
            low.with(|l| l.set(at - (left - zone)));
            true
        }
        _ => false,
    }
}

/// The run's output channel: `None` is the process's stderr.
pub(crate) type Output = Option<Rc<dyn Fn(&str)>>;

/// The libraries' states of a run (`Cx::with_state`), each by its type, innermost last.
type States = Vec<(TypeId, Rc<dyn Any>)>;

thread_local! {
    static OUTPUT: RefCell<Output> = const { RefCell::new(None) };
}

/// `f` with the output channel `out`; `None` keeps the channel of the run under way.
pub(crate) fn with_output<R>(out: Output, f: impl FnOnce() -> R) -> R {
    struct Back(Option<Output>);
    impl Drop for Back {
        fn drop(&mut self) {
            if let Some(o) = self.0.take() {
                OUTPUT.with(|p| *p.borrow_mut() = o);
            }
        }
    }
    let _back = Back(out.map(|o| OUTPUT.with(|p| p.replace(Some(o)))));
    f()
}

/// What a step of a sequence passes on.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum StepKind {
    /// A value of its own.
    Value,
    /// Nothing of its own: the value it is given (`print`, assignments).
    Nothing,
}

pub(crate) fn step_kind(p: &Pipe) -> StepKind {
    step_kind_in(p, &mut Default::default())
}

/// `step_kind`, `found` what it found of the nodes before, in a pass where no cell it reads
/// changes.
pub(crate) fn step_kind_in(p: &Pipe, found: &mut crate::sema::ast::Facts<StepKind>) -> StepKind {
    match p {
        _ if crate::sema::ast::passes_on(p) => StepKind::Nothing,
        Pipe::Seq(ps) => found.of(p, |found| match deep(|| ps.iter().all(|q| step_kind_in(q, found) == StepKind::Nothing)) {
            true => StepKind::Nothing,
            false => StepKind::Value,
        }),
        _ => StepKind::Value,
    }
}

/// Whether `d` is an `@inline` function named by an operator, whose call is an expression: the
/// junction at its cell hands the value its operands read, not its last operand.
pub(crate) fn infix(d: &crate::sema::defs::Def) -> bool {
    d.inline && crate::parse::lexer::is_operator_name(&d.name)
}

/// The position of the last parameter written in the arguments `args` of a call of `d`; a
/// function there is an argument the body applies.
pub(crate) fn written_at(d: &crate::sema::defs::Def, args: &Args) -> Option<usize> {
    let k = d.sig.params.len();
    (d.sig.last.as_ref().is_some_and(|i| !matches!(i.ty, Ty::Fn(..))) && args.len() > k).then_some(k)
}

/// The type of the value parameter of `params` argument `i` is for; `None` for a function.
pub(crate) fn value_param(params: &[crate::types::Param], i: usize) -> Option<&Ty> {
    params.get(i).or_else(|| params.last().filter(|p| p.rep == crate::types::Rep::Many)).map(|p| &p.ty).filter(|t| !matches!(t, Ty::Fn(..)))
}

/// Whether each argument of `args` for a value parameter of `params` is a value already.
pub(crate) fn values_done(params: &[crate::types::Param], args: &[Pipe]) -> bool {
    let done = |a: &Pipe| matches!(a, Pipe::Lit(_) | Pipe::Var(Slot::Given(_)));
    args.iter().enumerate().all(|(i, a)| done(a) || value_param(params, i).is_none())
}

/// The names `p` may read as variables of the run, not those a sequence in it binds before, and
/// the parameters it reads, by position; inside the body of an `@inline` call too, which shares
/// the run.
pub(crate) fn reads(p: &Pipe, names: &mut Vec<Name>, params: &mut Vec<usize>) {
    reads_with(p, names, params, &mut Default::default());
}

fn reads_with(p: &Pipe, names: &mut Vec<Name>, params: &mut Vec<usize>, steps: &mut StepReads) {
    let mut seen = Seen { names: names.iter().copied().collect(), choices: Default::default() };
    reads_in(p, names, &mut seen, params, steps);
}

/// The names found so far, and the choices walked, which readings of the arguments around them
/// share (`Elab::open_arg`): a walk of one again finds no name.
struct Seen {
    names: rustc_hash::FxHashSet<Name>,
    choices: rustc_hash::FxHashSet<usize>,
}

/// What `reads` found of each step readings share (`Pipe::shared`), holding the step: the names
/// and the parameters it reads, each in the order first read.
type StepReads = crate::hash::FastMap<usize, (Pipe, std::rc::Rc<(Vec<Name>, Vec<usize>)>)>;

/// `reads` of the step `q` alone, found once where readings share it.
fn step_reads(q: &Pipe, steps: &mut StepReads) -> std::rc::Rc<(Vec<Name>, Vec<usize>)> {
    if let Some((_, r)) = q.shared().and_then(|k| steps.get(&k)) {
        return r.clone();
    }
    let (mut names, mut params) = (Vec::new(), Vec::new());
    reads_with(q, &mut names, &mut params, steps);
    let r = std::rc::Rc::new((names, params));
    if let Some(k) = q.shared() {
        steps.insert(k, (q.clone(), r.clone()));
    }
    r
}

/// `reads`, `seen` the names in `names`.
fn reads_in(p: &Pipe, names: &mut Vec<Name>, seen: &mut Seen, params: &mut Vec<usize>, steps: &mut StepReads) {
    if stack_low() {
        return on_new_stack(|| reads_in(p, names, seen, params, steps));
    }
    match p {
        Pipe::Name(n) if *n == crate::sema::ast::given() => {}
        Pipe::Name(n) | Pipe::Var(Slot::Local(n, _)) if seen.names.insert(*n) => names.push(*n),
        Pipe::Var(Slot::Param(i, _, _)) if !params.contains(i) => params.push(*i),
        Pipe::Name(_) | Pipe::Var(Slot::Local(..) | Slot::Param(..)) => {}
        Pipe::App(f, ps) => {
            ps.iter().for_each(|q| reads_in(q, names, seen, params, steps));
            if let Fun::Def(c) = f
                && c.def.inline
            {
                // The body's parameters are the call's own, those it leaves to the value it is
                // fed too, and so are the locals it binds, which each copy of the body binds
                // under names of its own.
                let mut own = Vec::new();
                reads_with(&c.body, &mut own, &mut Vec::new(), steps);
                own.retain(|n| !binds(&c.body, *n) && !c.def.params.iter().any(|q| *n == q.name) && !seen.names.contains(n));
                seen.names.extend(own.iter().copied());
                names.append(&mut own);
            }
        }
        Pipe::Seq(ps) => {
            let mut bound: rustc_hash::FxHashSet<Name> = Default::default();
            for q in ps.iter() {
                let read = step_reads(q, steps);
                for i in &read.1 {
                    if !params.contains(i) {
                        params.push(*i);
                    }
                }
                for n in &read.0 {
                    if !bound.contains(n) && seen.names.insert(*n) {
                        names.push(*n);
                    }
                }
                bound.extend(bound_locals(q));
            }
        }
        Pipe::Bind(_, q, _) | Pipe::Unpack(_, q) => reads_in(q, names, seen, params, steps),
        Pipe::Tuple(ps, _) => ps.iter().for_each(|(q, _)| reads_in(q, names, seen, params, steps)),
        Pipe::Apply(a) => match &a.head {
            Head::Call { call, .. } => reads_in(call, names, seen, params, steps),
            Head::Value(f, args) => {
                reads_in(f, names, seen, params, steps);
                args.iter().for_each(|(q, _)| reads_in(q, names, seen, params, steps));
            }
        },
        Pipe::Choice(c) if seen.choices.insert(std::sync::Arc::as_ptr(c) as usize) => c.readings.iter().flatten().for_each(|q| reads_in(q, names, seen, params, steps)),
        Pipe::Choice(_) => {}
        Pipe::Lit(_) | Pipe::Var(Slot::Global(_) | Slot::Given(_)) | Pipe::FnValue(_) => {}
    }
}

/// Whether `p` reads no name `reads` gives that is not in `bound`, and no parameter; `found` the
/// nodes found so before with nothing bound, which read none with any names bound.
pub(crate) fn reads_none(p: &Pipe, bound: &mut Vec<Name>, found: &mut crate::sema::ast::Facts<()>) -> bool {
    if stack_low() {
        return on_new_stack(|| reads_none(p, bound, found));
    }
    if found.get(p).is_some() {
        return true;
    }
    let none = match p {
        Pipe::Name(n) if *n == crate::sema::ast::given() => true,
        Pipe::Name(n) | Pipe::Var(Slot::Local(n, _)) => bound.contains(n),
        Pipe::Var(Slot::Param(..)) => false,
        Pipe::App(f, ps) => {
            ps.iter().all(|q| reads_none(q, bound, found))
                && match f {
                    Fun::Def(c) if c.def.inline => {
                        let mut own = Vec::new();
                        reads(&c.body, &mut own, &mut Vec::new());
                        own.iter().all(|n| bound.contains(n) || binds(&c.body, *n) || c.def.params.iter().any(|q| *n == q.name))
                    }
                    _ => true,
                }
        }
        Pipe::Seq(ps) => {
            let mark = bound.len();
            let mut none = true;
            for q in ps.iter() {
                if !reads_none(q, bound, found) {
                    none = false;
                    break;
                }
                bound.extend(bound_locals(q));
            }
            bound.truncate(mark);
            none
        }
        Pipe::Bind(_, q, _) | Pipe::Unpack(_, q) => reads_none(q, bound, found),
        Pipe::Tuple(ps, _) => ps.iter().all(|(q, _)| reads_none(q, bound, found)),
        Pipe::Apply(a) => match &a.head {
            Head::Call { call, .. } => reads_none(call, bound, found),
            Head::Value(f, args) => reads_none(f, bound, found) && args.iter().all(|(q, _)| reads_none(q, bound, found)),
        },
        Pipe::Choice(c) => c.readings.iter().flatten().all(|q| reads_none(q, bound, found)),
        Pipe::Lit(_) | Pipe::Var(Slot::Global(_) | Slot::Given(_)) | Pipe::FnValue(_) => true,
    };
    if none && bound.is_empty() {
        found.put(p, ());
    }
    none
}

/// The local variables the step `q` of a sequence binds for the steps after it.
pub(crate) fn bound_locals(q: &Pipe) -> Vec<Name> {
    match q {
        Pipe::Bind(Slot::Local(n, _), _, _) => vec![*n],
        Pipe::Unpack(slots, _) => slots.iter().filter_map(|x| if let Slot::Local(n, _) = x { Some(*n) } else { None }).collect(),
        _ => Vec::new(),
    }
}

/// Whether `p` binds the local variable `n`, in the bodies of its `@inline` calls too.
fn binds(p: &Pipe, n: Name) -> bool {
    crate::sema::defs::any(p, true, &mut |q| match q {
        Pipe::Bind(Slot::Local(m, _), _, _) => *m == n,
        Pipe::Unpack(slots, _) => slots.iter().any(|x| matches!(x, Slot::Local(m, _) if *m == n)),
        _ => false,
    })
}

/// Whether the call of `b` with `args`, fed as it is, is a comparison `==` the check made
/// structural, which needs no steps of a call (`Rhs::Same`).
#[inline]
pub(crate) fn same_call(b: &Builtin, args: &Args) -> bool {
    args.cell.joint().is_none_or(|j| j.plain) && compares_structurally(b, args)
}

/// Whether the call `args` of `b`, on the value a junction handed it too, is a comparison `==`
/// the check made structural.
#[inline]
pub(crate) fn compares_structurally(b: &Builtin, args: &Args) -> bool {
    matches!(b.imp, Impl::Method(_)) && args.cell.compares_structurally()
}

/// The arguments, by bit, among the first `m` of a call of `b` with `args` that it evaluates,
/// whose values it may keep (`ir::Stmt::keep`, `check::reusable`): none where no one that is
/// not quick to evaluate may be kept, nor one of a type held in an `Rc` (`ir::holds_rc`), which
/// a function taking it gets only where nothing else holds it.
pub(crate) fn kept_args(b: &Builtin, args: &Args, m: usize, defs: &[std::sync::Arc<crate::sema::defs::Def>], reuse: &mut crate::sema::check::Reuse) -> u32 {
    let quick = |a: &Pipe| matches!(a, Pipe::Lit(_) | Pipe::Var(_));
    let held = |i: usize| b.sig.param(i).is_some_and(|p| crate::ir::holds_rc(&p.ty));
    let values = || args.iter().take(m.min(32)).enumerate().filter(|(i, _)| b.is_value(*i) && !held(*i));
    let slow = values().filter(|(_, a)| !quick(a) && reuse.reusable(a, defs)).fold(0, |k, (i, _)| k | 1 << i);
    match slow {
        0 => 0,
        _ => values().filter(|(_, a)| quick(a) && reuse.reusable(a, defs)).fold(slow, |k, (i, _)| k | 1 << i),
    }
}

/// The calls whose values a run keeps at most (`Shared::values`).
const KEPT_CALLS: usize = 4096;

static KEPT_KEYS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// A number for a group of statements whose value a run may keep, no other in the process.
pub(crate) fn kept_key() -> u64 {
    KEPT_KEYS.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
}
