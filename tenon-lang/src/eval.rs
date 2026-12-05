//! What the code `compile` makes runs on: the values a term gives (a list, an ordered sequence
//! of values of one type; a value of a foreign type; a tuple; a value of a sum; a function
//! value), the run it is in (`Run`: the program, the variables and arguments of the call under
//! way, the libraries' states, the nesting of calls, the values of pure arguments kept), and the
//! frames of calls of `def`s.

use super::ast::{Args, Fast, Fun, Head, Holds, Pipe, RoleCall, Slot};
use super::builtins::{Builtin, Impl};
use super::compile::{FrameValues, Site};
use super::error::Error;
use super::program::Compiled;
use super::types::Ty;
use super::value::Obj;
use std::any::{Any, TypeId};
use std::cell::{Cell, RefCell};
use std::rc::Rc;
use std::sync::Arc;

pub(crate) type Steps = Result<Value, Error>;

/// A run of code of the program `passes`.
pub struct Run<'a> {
    pub(crate) passes: &'a Compiled,
    /// The variables and frame of the call the run is, in place while nothing holds them.
    own: Own,
    /// The variables and arguments read instead of `own`: a closure's, those of the call where a
    /// pipeline argument is written while it runs, or `own` moved to the heap (`Run::lex_rc`).
    pub(crate) lex: RefCell<Option<Rc<Lex>>>,
    /// The steps of the junctions whose runs this is in, innermost first.
    pub(crate) steps: Option<&'a StepLink<'a>>,
    pub(crate) cx: Cx<'a>,
}

/// What host code sees of the run a call is in: the libraries' states, and the nesting of
/// calls and its limit.
pub struct Cx<'a> {
    /// The libraries' states (`with_state`), innermost last; shared by the runs it starts.
    states: Held<'a, RefCell<Vec<(TypeId, Rc<dyn Any>)>>>,
    pub(crate) shared: Held<'a, Shared>,
}

impl Cx<'static> {
    /// The context of a run of code compiled to Rust, no deeper than `max_depth` calls.
    pub fn new(max_depth: u32) -> Cx<'static> {
        let shared = Shared { depth: Cell::new(0), max_depth, kept: Default::default(), values: Default::default(), next: RefCell::new(None), compiled: true };
        Cx::of(Held::Own(Rc::new(shared)))
    }
}

impl<'a> Cx<'a> {
    /// The context of a run of its own with no states, sharing `shared`.
    fn of(shared: Held<'a, Shared>) -> Cx<'a> {
        Cx { states: Default::default(), shared }
    }

    /// The context of a run this one starts: its states and nesting borrowed.
    #[inline]
    fn lend(&self) -> Cx<'_> {
        Cx { states: self.states.lend(), shared: self.shared.lend() }
    }

    /// `f` with `v` as the innermost state of its type, for this run and the runs it starts.
    pub fn with_state<T: Any, R>(&self, v: Rc<T>, f: impl FnOnce() -> R) -> R {
        struct Pop<'s>(&'s RefCell<Vec<(TypeId, Rc<dyn Any>)>>);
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
                let _scope = super::rt::scope::Scope::open();
                scoped(f)
            }
            false => scoped(f),
        }
    }

    /// The error a nested run of the run under way recorded and could not return.
    pub fn failed(&self) -> Option<Error> {
        failed()
    }
}

/// The variables, frame and dictionaries of the call a run is, kept in the run.
#[derive(Default)]
struct Own {
    regs: RefCell<Regs>,
    frame: Option<Rc<Frame>>,
    dicts: Option<std::sync::Arc<[super::traits::Dict]>>,
}

/// What a run reads its variables and arguments from: its own, or a `Lex`.
pub(crate) struct Scope<'x> {
    pub(crate) regs: &'x RefCell<Regs>,
    pub(crate) frame: Option<&'x Rc<Frame>>,
    pub(crate) given: &'x [Option<Value>],
    pub(crate) dicts: Option<&'x std::sync::Arc<[super::traits::Dict]>>,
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
/// nesting of calls and its limit, and the values of the pure arguments of its calls (`Kept`).
pub(crate) struct Shared {
    depth: Cell<u32>,
    max_depth: u32,
    /// By the number of the call (`compile::Built`); past `KEPT_CALLS` it starts again.
    kept: RefCell<super::hash::FastMap<u64, Rc<Kept>>>,
    /// The values of the pure arguments the code of the IR keeps (`ir::Stmt::keep`), by the
    /// number of the group of statements (`kept_key`), with the `vars::version` they were
    /// evaluated at; past `KEPT_CALLS` it starts again.
    values: RefCell<super::hash::FastMap<u64, (u64, Value)>>,
    /// The call a `def` makes of itself in tail position, its variables and frame bound, and the
    /// value it is fed, which the code of its body runs next (`Run::next_round`).
    next: RefCell<Option<(Own, Value)>>,
    /// It is the run of code compiled to Rust, whose global variables `rt::scope` keeps.
    compiled: bool,
}

impl Shared {
    pub(crate) fn new(max_depth: u32) -> Rc<Shared> {
        Rc::new(Shared { depth: Cell::new(0), max_depth, kept: Default::default(), values: Default::default(), next: RefCell::new(None), compiled: false })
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
        match stacker::remaining_stack().is_some_and(|left| left >= RED_ZONE) {
            true => f(),
            false => stacker::grow(STACK_SEGMENT, f),
        }
    }
}

/// The step a junction's run is given, which the function value of it that run's first
/// argument holds (`FnBody::Step`) calls by its number, and the steps of the runs it is in.
pub(crate) struct StepLink<'a> {
    pub(crate) id: u64,
    step: super::call::Step<'a>,
    outer: Option<&'a StepLink<'a>>,
}

static STEP_IDS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

impl<'a> StepLink<'a> {
    pub(crate) fn new(step: super::call::Step<'a>, outer: Option<&'a StepLink<'a>>) -> StepLink<'a> {
        StepLink { id: STEP_IDS.fetch_add(1, std::sync::atomic::Ordering::Relaxed), step, outer }
    }
}

/// What a term of the language gives: a value of a foreign type by its carrier (a machine
/// word, a text, a sequence of values, an object of the host), a function value, a tuple of
/// those or a value of a sum, which a value of `X?` is (`Value::none`, `Value::some`).
pub enum Value {
    Word(u64),
    Str(std::sync::Arc<str>),
    Seq(Vec<Value>),
    Obj(Obj),
    Fn(Closure),
    Tuple(Rc<[Value]>),
    /// A value of a sum: its tag (`sums::tag_id`) and the value it carries.
    Sum(u32, Option<Rc<Value>>),
    /// The value of `Ty::Nothing`: what a branch of a tag without a value starts on, and the
    /// places of arguments a call does not evaluate.
    Nothing,
}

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
    pub fn tag_name(&self) -> Option<std::sync::Arc<str>> {
        match self {
            Value::Sum(t, _) => Some(super::sums::tag_name(*t)),
            _ => None,
        }
    }

    /// The none of `X?`.
    #[inline]
    pub fn none() -> Value {
        Value::Sum(super::sums::opt_ids().0, None)
    }

    /// The `some` of `v`.
    #[inline]
    pub fn some(v: Value) -> Value {
        Value::Sum(super::sums::opt_ids().1, Some(Rc::new(v)))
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
            Value::Sum(_, Some(v)) => Some(Rc::try_unwrap(v).unwrap_or_else(|v| (*v).clone())),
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
            Value::Seq(g) => g,
            v => unreachable!("the check gives a list where elements are read, not {}", kind_of(&v)),
        }
    }

    /// Equal values: numbers and texts by value, lists and tuples position by position, values
    /// of sums by tag and value, foreign values by `Obj::same`; function values are never equal.
    pub fn same(&self, o: &Value) -> bool {
        match (self, o) {
            (Value::Word(a), Value::Word(b)) => a == b,
            (Value::Str(a), Value::Str(b)) => a == b,
            (Value::Obj(a), Value::Obj(b)) => a.same(b),
            (Value::Seq(a), Value::Seq(b)) => a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x.same(y)),
            (Value::Tuple(a), Value::Tuple(b)) => a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x.same(y)),
            (Value::Sum(s, x), Value::Sum(t, y)) => s == t && match (x, y) {
                (Some(x), Some(y)) => x.same(y),
                (x, y) => x.is_none() && y.is_none(),
            },
            _ => false,
        }
    }
}

/// A function value: a term that takes the value it is given implicitly (`size`, `(under 20)`,
/// `(with_budget 8 rewrite)`), or a call with parameters left (`ast::Apply`), and what it
/// reads of the run it is written in: the values its local variables had then, the call's
/// arguments, and for a call the arguments given so far (`Lex::given`), wherever it is applied;
/// or the step of a junction's run.
#[derive(Clone)]
pub struct Closure {
    pub(crate) body: FnBody,
    pub(crate) lex: Rc<Lex>,
    /// The `@convert` its result takes, as the binding of a function variable or the argument
    /// of a function parameter records it.
    pub(crate) out: Option<std::sync::Arc<RoleCall>>,
}

/// What a function value runs.
#[derive(Clone)]
pub(crate) enum FnBody {
    Term(std::sync::Arc<super::compile::Lambda>),
    /// The step of the junction's run of the number (`StepLink`).
    Step(u64),
    /// A function value the code of the IR made (`exec`).
    Ir(Rc<super::exec::FnValue>),
}

impl Closure {
    /// The closure of `l` written in the run `lex`: the values of the local variables it reads
    /// now, in their slots, and the call's arguments where it reads parameters, so it holds no
    /// table it may be stored in.
    pub(crate) fn over(l: &std::sync::Arc<super::compile::Lambda>, lex: &Scope) -> Closure {
        let given = match l.holes() {
            Some(k) => vec![None; k],
            None => lex.given.to_vec(),
        };
        Closure { body: FnBody::Term(l.clone()), lex: Closure::lex_over(l, lex, given), out: None }
    }

    /// The run a closure of `l` written in the run `lex` runs in (`over`), the arguments given
    /// `given`.
    pub(crate) fn lex_over(l: &super::compile::Lambda, lex: &Scope, given: Vec<Option<Value>>) -> Rc<Lex> {
        let regs = {
            let all = lex.regs.borrow();
            let mut own = Regs::default();
            for &s in l.captured().iter().rev() {
                if let Some(v) = all.get(s) {
                    own.set(s, v.clone());
                }
            }
            own
        };
        let frame = lex.frame.filter(|_| l.reads_params()).cloned();
        Lex::with(regs, frame, given, lex.dicts.cloned())
    }

    /// The term it runs, for errors.
    pub(crate) fn name(&self) -> String {
        match &self.body {
            FnBody::Term(l) => super::ast::show(&l.pipe),
            FnBody::Step(_) => "step".into(),
            FnBody::Ir(f) => f.name(),
        }
    }

    /// The number `Fun::id` gives a function value the code of the IR made (`exec`).
    pub(crate) fn id(&self) -> Option<u64> {
        match &self.body {
            FnBody::Ir(f) => f.id(),
            FnBody::Term(_) | FnBody::Step(_) => None,
        }
    }

    /// The term it runs, where it runs one.
    pub(crate) fn pipe(&self) -> Option<&Pipe> {
        match &self.body {
            FnBody::Term(l) => Some(&l.pipe),
            FnBody::Step(_) | FnBody::Ir(_) => None,
        }
    }

    /// It with its result then taking the `@convert` `w`.
    pub(crate) fn then(self, w: Option<std::sync::Arc<RoleCall>>) -> Closure {
        match (&self.out, w) {
            (_, None) => self,
            (None, w) => Closure { out: w, ..self },
            (Some(o), Some(w)) => unreachable!("the check converts a function's result once, not by {} then {}", o.def.name, w.def.name),
        }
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

/// What a function value or pipeline argument takes along from the run where it is written
/// (a closure): the run's variables and the arguments of the call that run is.
pub(crate) struct Lex {
    /// The value variables (`R = p`) and function variables (`f:term->num = size`) by slot;
    /// shared with the caller in the call of an `@inline` function.
    regs: RegsAt,
    pub(crate) frame: Option<Rc<Frame>>,
    /// The arguments a function value was given, by the position of its parameter among those
    /// left (`Slot::Given`); `None` for one not given yet.
    pub(crate) given: Vec<Option<Value>>,
    /// The dictionaries of the constraints of the function whose call this run is.
    pub(crate) dicts: Option<std::sync::Arc<[super::traits::Dict]>>,
}

/// The local variables of a run by their slots (`compile::Layout`); a slot past those set is
/// unbound. The first `INLINE` are kept in place.
#[derive(Clone, Default)]
pub(crate) struct Regs {
    first: [Option<Value>; INLINE],
    more: Vec<Option<Value>>,
    /// A variable was bound here once: a function argument written in the run is not closed
    /// (`Fun::id`).
    bound: bool,
}

const INLINE: usize = 4;

impl Regs {
    /// Room for `n` slots.
    #[inline]
    pub(crate) fn widen(&mut self, n: usize) {
        if n > INLINE + self.more.len() {
            self.more.resize(n - INLINE, None);
        }
    }

    #[inline]
    pub(crate) fn get(&self, s: usize) -> Option<&Value> {
        match s < INLINE {
            true => self.first[s].as_ref(),
            false => self.more.get(s - INLINE)?.as_ref(),
        }
    }

    #[inline]
    pub(crate) fn set(&mut self, s: usize, v: Value) {
        self.bound = true;
        match s < INLINE {
            true => self.first[s] = Some(v),
            false => self.set_more(s - INLINE, v),
        }
    }

    #[inline(never)]
    fn set_more(&mut self, s: usize, v: Value) {
        if s >= self.more.len() {
            self.more.resize(s + 1, None);
        }
        self.more[s] = Some(v);
    }

    /// No variable was ever bound.
    pub(crate) fn is_empty(&self) -> bool {
        !self.bound
    }
}

/// Where a run's local variables are: its own, or those of the run it shares them with, whose
/// are its own.
enum RegsAt {
    Own(RefCell<Regs>),
    Of(Rc<Lex>),
}

impl Lex {
    pub(crate) fn new(frame: Option<Rc<Frame>>) -> Rc<Lex> {
        Lex::with(Regs::default(), frame, Vec::new(), None)
    }

    /// A run with its own variables `regs`.
    #[inline]
    pub(crate) fn with(regs: Regs, frame: Option<Rc<Frame>>, given: Vec<Option<Value>>, dicts: Option<std::sync::Arc<[super::traits::Dict]>>) -> Rc<Lex> {
        Rc::new(Lex { regs: RegsAt::Own(RefCell::new(regs)), frame, given, dicts })
    }

    pub(crate) fn scope(&self) -> Scope<'_> {
        Scope { regs: self.regs(), frame: self.frame.as_ref(), given: &self.given, dicts: self.dicts.as_ref() }
    }

    /// The run's local variables.
    #[inline]
    pub(crate) fn regs(&self) -> &RefCell<Regs> {
        match &self.regs {
            RegsAt::Own(r) => r,
            RegsAt::Of(l) => match &l.regs {
                RegsAt::Own(r) => r,
                RegsAt::Of(_) => unreachable!("a run shares the variables of a run that has its own"),
            },
        }
    }

    /// The variables of `lex`, shared.
    fn shared(lex: &Rc<Lex>) -> RegsAt {
        match &lex.regs {
            RegsAt::Own(_) => RegsAt::Of(lex.clone()),
            RegsAt::Of(l) => RegsAt::Of(l.clone()),
        }
    }

    /// This run with `given` as the arguments of the function value it calls; its variables
    /// copied where `own`, else shared.
    pub(crate) fn giving(self: &Rc<Lex>, given: Vec<Option<Value>>, own: bool) -> Rc<Lex> {
        let regs = match own {
            true => RegsAt::Own(RefCell::new(self.regs().borrow().clone())),
            false => Lex::shared(self),
        };
        Rc::new(Lex { regs, frame: self.frame.clone(), given, dicts: self.dicts.clone() })
    }

    /// The run a call of a function value whose body binds variables runs in: a copy of the
    /// variables it holds, so each call starts from the values copied when it was made.
    pub(crate) fn fresh(self: &Rc<Lex>, binds: bool) -> Rc<Lex> {
        match binds {
            true => self.giving(self.given.clone(), true),
            false => self.clone(),
        }
    }
}

/// The arguments of a call of a function with parameters.
#[derive(Clone)]
pub(crate) struct Frame {
    pub(crate) def: std::sync::Arc<super::defs::Def>,
    pub(crate) site: Arc<Site>,
    /// The run where the call is written, which its function arguments run with.
    pub(crate) caller: Rc<Lex>,
    /// The value the arguments of an `@inline` call read where it is not the one its parameters
    /// are read on: the value before the `@convert` that made the one the call was fed, or the
    /// value an application was handed.
    pub(crate) read: Option<Value>,
    /// The values of the value arguments of an `@inline` call that evaluated them first.
    pub(crate) vals: Option<Rc<[Value]>>,
    /// The value given for the parameter after the arguments, which the call leaves out.
    pub(crate) extra: Option<Value>,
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

/// The value `v` that fills the `holes` parameters left of an application: the arguments of all
/// but the last of them, the positions of a tuple where there are several, and the one of the
/// last.
pub(crate) fn spread(holes: usize, v: Value) -> (Vec<Value>, Value) {
    match (holes, v) {
        (k, Value::Tuple(vs)) if k > 1 => {
            let (last, more) = vs.split_last().expect("a position for each parameter left");
            (more.to_vec(), last.clone())
        }
        (_, v) => (Vec::new(), v),
    }
}

/// The pipeline argument `args[i]` applied to `v`, its result made the value its parameter
/// takes.
pub(crate) fn run_arg(args: &Site, i: usize, v: Value, env: &Run) -> Steps {
    let r = args.code(i)(env, v)?;
    env.conv(args.cell.wrap(i), r)
}

pub(crate) fn kind_of(v: &Value) -> String {
    match v {
        Value::Word(_) => "a word".into(),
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
    /// A run of `passes` that starts no deeper than `max_depth` calls allow.
    pub(crate) fn new(passes: &'a Compiled, max_depth: u32) -> Run<'a> {
        Run::nested(passes, None, Held::Own(Shared::new(max_depth)))
    }

    /// A run of its own with no states, in the runs of the junctions whose steps are `steps`,
    /// sharing `shared`.
    pub(crate) fn nested(passes: &'a Compiled, steps: Option<&'a StepLink<'a>>, shared: Held<'a, Shared>) -> Run<'a> {
        Run { passes, own: Own::default(), lex: RefCell::new(None), steps, cx: Cx::of(shared) }
    }

    /// The run of a junction in this one: its variables `lex`, its step `link`.
    pub(crate) fn junction_run<'s>(&'s self, lex: Rc<Lex>, link: &'s StepLink<'s>) -> Run<'s> {
        Run { passes: self.passes, own: Own::default(), lex: RefCell::new(Some(lex)), steps: Some(link), cx: self.cx.lend() }
    }

    /// `f` on what the run reads its variables and arguments from now.
    #[inline]
    pub(crate) fn scope<R>(&self, f: impl FnOnce(&Scope) -> R) -> R {
        match &*self.lex.borrow() {
            Some(l) => f(&l.scope()),
            None => f(&Scope { regs: &self.own.regs, frame: self.own.frame.as_ref(), given: &[], dicts: self.own.dicts.as_ref() }),
        }
    }

    /// `f` on the local variables the run reads now.
    #[inline]
    pub(crate) fn regs<R>(&self, f: impl FnOnce(&RefCell<Regs>) -> R) -> R {
        match &*self.lex.borrow() {
            Some(l) => f(l.regs()),
            None => f(&self.own.regs),
        }
    }

    /// `f` on the frame of the call whose body runs.
    #[inline]
    fn frame<R>(&self, f: impl FnOnce(Option<&Rc<Frame>>) -> R) -> R {
        match &*self.lex.borrow() {
            Some(l) => f(l.frame.as_ref()),
            None => f(self.own.frame.as_ref()),
        }
    }

    /// The dictionaries of the constraints of the function whose call the run is.
    pub(crate) fn dicts(&self) -> Option<std::sync::Arc<[super::traits::Dict]>> {
        self.scope(|s| s.dicts.cloned())
    }

    /// What the run reads its variables and arguments from now, as a `Lex` that may outlive the
    /// run: its own are moved to one the first time.
    pub(crate) fn lex_rc(&self) -> Rc<Lex> {
        let cur = self.lex.borrow().clone();
        if let Some(l) = cur {
            return l;
        }
        // `lex` is `None` only outside every `within` of the run, so `own` is not read again.
        let l = Lex::with(self.own.regs.take(), self.own.frame.clone(), Vec::new(), self.own.dicts.clone());
        *self.lex.borrow_mut() = Some(l.clone());
        l
    }

    #[inline]
    pub(crate) fn deeper<R>(&self, name: impl FnOnce() -> String, f: impl FnOnce() -> Result<R, Error>) -> Result<R, Error> {
        self.cx.shared.deeper(name, f)
    }

    /// The step numbered `id` of a junction whose run this is in, applied to `x`.
    pub(crate) fn junction_step(&self, id: u64, x: Last) -> Steps {
        let mut at = self.steps;
        while let Some(l) = at {
            if l.id == id {
                return (l.step)(x);
            }
            at = l.outer;
        }
        Err(Error::new("internal error: the step of a junction is called outside the junction's run"))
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

    /// The value the `@convert` `c` makes of `v`.
    pub(crate) fn convert(&self, c: &RoleCall, v: Value) -> Steps {
        c.code()(self, c, v)
    }

    /// `v`, or the value the `@convert` `w` makes of it.
    #[inline]
    pub(crate) fn conv(&self, w: Option<&RoleCall>, v: Value) -> Steps {
        match w {
            None => Ok(v),
            Some(c) => self.convert(c, v),
        }
    }

    /// The argument `v` made by the `@convert` `w`: a function value's result, any other value
    /// itself.
    pub(crate) fn made(&self, cell: &super::ast::Cell, i: usize, v: Value) -> Steps {
        match v {
            Value::Fn(c) => Ok(Value::Fn(c.then(cell.wrap_arc(i)))),
            v => self.conv(cell.wrap(i), v),
        }
    }

    /// The value of the value variable `r` in slot `s`.
    #[inline]
    pub(crate) fn reg(&self, s: usize, r: &str) -> Value {
        match self.regs(|regs| regs.borrow().get(s).cloned()) {
            Some(v) => v,
            _ => {
                fail(&unbound(r));
                Value::Nothing
            }
        }
    }

    /// The word the value variable `r` in slot `s` holds.
    #[inline]
    pub(crate) fn reg_word(&self, s: usize, r: &str) -> Result<u64, Error> {
        self.regs(|regs| match regs.borrow().get(s) {
            Some(Value::Word(n)) => Ok(*n),
            Some(v) => Err(no_word_of(r, v)),
            None => Err(unbound(r)),
        })
    }

    /// The value of the local variable `n` in slot `s`, a function variable's closure too.
    pub(crate) fn local(&self, s: usize, n: &str) -> Steps {
        self.regs(|regs| regs.borrow().get(s).cloned()).ok_or_else(|| unbound(n))
    }

    /// The closure the function variable `n` in slot `s` holds.
    pub(crate) fn local_closure(&self, s: usize, n: &str) -> Closure {
        self.regs(|regs| match regs.borrow().get(s) {
            Some(Value::Fn(c)) => c.clone(),
            _ => unreachable!("{n} holds no function value"),
        })
    }

    /// Binds the local variable in slot `s` to `v`.
    #[inline]
    pub(crate) fn bind(&self, s: usize, v: Value) {
        self.regs(|regs| regs.borrow_mut().set(s, v));
    }

    /// Whether the parameter `i` of the call whose body runs is a value parameter.
    #[inline]
    pub(crate) fn takes_value(&self, i: usize) -> bool {
        self.frame(|f| f.is_some_and(|f| !matches!(f.def.params[i].ty, Ty::Fn(..))))
    }

    /// The frame of the call whose body runs.
    fn own_frame(&self) -> Rc<Frame> {
        self.frame(|f| f.cloned()).expect("a parameter outside the body of its function")
    }

    /// `f` in the run where the call whose body runs is written, which its function arguments
    /// run in.
    pub(crate) fn in_caller<R>(&self, f: impl FnOnce() -> R) -> R {
        self.within(self.own_frame().caller.clone(), f)
    }

    /// The value of the argument of the value parameter `i` of the call whose body runs on `x`,
    /// evaluated in the run where the call is written on the value it reads, else `x`.
    pub(crate) fn value_param(&self, i: usize, x: &Value) -> Steps {
        let f = self.own_frame();
        if let Some(v) = f.vals.as_ref().and_then(|vs| vs.get(i)) {
            return Ok(v.clone());
        }
        if let Some(v) = f.extra.as_ref().filter(|_| i == f.site.len()) {
            return self.conv(f.site.cell.wrap(i), v.clone());
        }
        // The call of a function that is not `@inline` binds its value parameters (`bind_args`).
        if i >= f.site.len() || !f.def.inline {
            return Ok(self.reg(f.def.frame().params[i], &f.def.params[i].name));
        }
        let v = self.within(f.caller.clone(), || f.site.value_code(i, &f.def.params[i].ty)(self, f.read.as_ref().unwrap_or(x)))?;
        self.conv(f.site.cell.wrap(i), v)
    }

    /// The argument of the function parameter `i` of the call whose body runs, applied to
    /// `last` in the run where the call is written, one call deeper, its result made the value
    /// the parameter takes.
    pub(crate) fn run_param(&self, i: usize, last: Last) -> Steps {
        let f = self.own_frame();
        let call = &f.site;
        if let Some(Value::Fn(c)) = f.extra.as_ref().filter(|_| i == call.len()) {
            let out = self.deeper(|| format!("#{}", f.caller.given.len()), || super::compile::run_closure(self, c, last))?;
            return self.conv(call.cell.wrap(i), out);
        }
        let out = self.deeper(|| super::ast::show(&call[i]), || self.within(f.caller.clone(), || match last {
            Last::Ref(v) => call.expr_code(i)(self, v),
            Last::Own(v) => call.code(i)(self, v),
        }))?;
        self.conv(call.cell.wrap(i), out)
    }

    /// The closure the argument of the function parameter `i` of the call whose body runs
    /// makes in the run where the call is written, its result taking the parameter's `@convert`.
    pub(crate) fn param_closure(&self, i: usize) -> Result<Closure, Error> {
        let f = self.own_frame();
        let v = match f.extra.clone().filter(|_| i == f.site.len()) {
            Some(v) => v,
            None => self.within(f.caller.clone(), || f.site.fn_code(i)(self, &Value::Nothing))?,
        };
        match v {
            Value::Fn(c) => Ok(c.then(f.site.cell.wrap_arc(i))),
            _ => unreachable!("argument {i} is no function value"),
        }
    }

    /// The function value the variable `name` in slot `s` holds applied to `last`.
    pub(crate) fn apply_var(&self, s: usize, name: &str, last: Last) -> Result<Value, Error> {
        super::compile::run_closure(self, &self.local_closure(s, name), last)
    }

    /// The argument `k` the function value whose call runs was given.
    pub(crate) fn given(&self, k: usize) -> Value {
        self.scope(|s| s.given.get(k).cloned().flatten()).expect("an argument given")
    }

    /// `f` with `lex` as the run's variables.
    pub(crate) fn within<R>(&self, lex: Rc<Lex>, f: impl FnOnce() -> R) -> R {
        let outer = self.lex.replace(Some(lex));
        let r = f();
        self.lex.replace(outer);
        r
    }

    /// `f` in the caller's run with the frame of a call `site` of the `@inline` function `d`,
    /// whose parameters its body reads, on `read` where it is given one, taking what `given`
    /// holds.
    pub(crate) fn in_frame<R>(&self, d: &std::sync::Arc<super::defs::Def>, site: &Arc<Site>, read: Option<&Value>, given: FrameValues, f: impl FnOnce() -> R) -> R {
        let caller = self.lex_rc();
        let vals = given.vals.map(Rc::from);
        let frame = Frame { def: d.clone(), site: site.clone(), caller: caller.clone(), read: read.cloned(), vals, extra: given.extra.cloned() };
        let lex = Lex { regs: Lex::shared(&caller), frame: Some(Rc::new(frame)), given: caller.given.clone(), dicts: caller.dicts.clone() };
        self.within(Rc::new(lex), f)
    }

    /// The call of the function `d`, which is not `@inline`, with `args` on the value `x` it is
    /// fed, in a run of its own; its value arguments are `vals` where given, else evaluated on
    /// `read`, else on `x`.
    #[inline]
    pub(crate) fn run_def(&self, d: &std::sync::Arc<super::defs::Def>, site: &Arc<Site>, vals: Option<&[Value]>, x: Value, read: Option<&Value>) -> Steps {
        let f = d.frame();
        // A call that leaves out its last parameter, which takes no step's value, is given `x` for it.
        let (mut x, fed, read) = match site.len() + 1 == d.params.len() && f.fills {
            true if f.fns_last => (Value::Nothing, Some(x), None),
            true => (Value::Nothing, Some(self.conv(site.cell.wrap(site.len()), x)?), None),
            false => (x, None, read),
        };
        let (x, gives) = (&mut x, d.gives().is_some());
        let mut run = self.run_own(Own { dicts: self.call_dicts(site), ..Own::default() });
        // `bind_args` records the error of an argument; the body's code does not look for it.
        if self.bind_own(&mut run.own, d, site, vals, fed, x, read, false) || gives || site.cell.dicts().is_some() {
            failed().map_or(Ok(()), Err)?;
        }
        self.deeper(|| d.name.clone(), || {
            if gives {
                return f.scope(|| d.value_code()(&run, x));
            }
            let r = f.scope(|| d.body_code()(&run, std::mem::replace(x, Value::Nothing)))?;
            self.conv(d.out.as_deref(), r)
        })
    }

    /// The call of `d` that `run_def` makes, made in tail position of the body of `d`: its
    /// variables bound and its frame made (the frame of the call under way where `through`: it
    /// passes on each function parameter as it is), kept for the body's code to run in place of
    /// this one (`compile::body`); `Value::Nothing` meanwhile.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn tail_def(&self, d: &std::sync::Arc<super::defs::Def>, site: &Arc<Site>, vals: Option<&[Value]>, x: Value, read: Option<&Value>, through: bool) -> Steps {
        let f = d.frame();
        let (x, fed, read) = match site.len() + 1 == d.params.len() && f.fills {
            true if f.fns_last => (Value::Nothing, Some(x), None),
            true => (Value::Nothing, Some(self.conv(site.cell.wrap(site.len()), x)?), None),
            false => (x, None, read),
        };
        let always = d.gives().is_some() || site.cell.dicts().is_some();
        self.next(d, site, vals, fed, x, read, through, always)
    }

    /// `tail_def` for the call `TupleDef` makes, on `set`.
    pub(crate) fn tail_tuple_def(&self, d: &std::sync::Arc<super::defs::Def>, site: &Arc<Site>, set: &Value, read: Option<&Value>) -> Steps {
        self.next(d, site, None, None, set.clone(), read, false, true)
    }

    /// Binds the call of `d` (`bind_own`) and keeps it with `x` for `next_round`; the error an
    /// argument recorded where the call looks for one (`always`, or arguments bound).
    #[allow(clippy::too_many_arguments)]
    fn next(&self, d: &std::sync::Arc<super::defs::Def>, site: &Arc<Site>, vals: Option<&[Value]>, fed: Option<Value>, x: Value, read: Option<&Value>, through: bool, always: bool) -> Steps {
        let mut own = Own { dicts: self.call_dicts(site), ..Own::default() };
        if self.bind_own(&mut own, d, site, vals, fed, &x, read, through) || always {
            failed().map_or(Ok(()), Err)?;
        }
        *self.cx.shared.next.borrow_mut() = Some((own, x));
        super::vars::leaving_for_tail_call();
        Ok(Value::Nothing)
    }

    /// The run of the call of the `def` whose body this run is in, which that body made of
    /// itself in tail position (`tail_def`), and the value it is fed; `None` where it made none.
    /// Either way the scopes end as usual again.
    pub(crate) fn next_round(&self) -> Option<(Run<'_>, Value)> {
        let next = self.cx.shared.next.borrow_mut().take();
        super::vars::left_for_tail_call();
        next.map(|(own, x)| (self.run_own(own), x))
    }

    /// The run of a call of `d` with `site` on `set`, its variables bound (`bind_call`).
    pub(crate) fn call_env(&self, d: &std::sync::Arc<super::defs::Def>, site: &Arc<Site>, set: &Value, read: Option<&Value>) -> Run<'_> {
        let mut run = self.run_own(Own { dicts: self.call_dicts(site), ..Own::default() });
        self.bind_own(&mut run.own, d, site, None, None, set, read, false);
        run
    }

    /// Binds in `own` the variables and frame of a call of `d` with `site` on `set`, whose
    /// arguments read `read`, else `set`; the frame of this run where `through`; false for a
    /// call without arguments or a last parameter, whose body reads neither.
    #[allow(clippy::too_many_arguments)]
    #[inline]
    fn bind_own(&self, own: &mut Own, d: &std::sync::Arc<super::defs::Def>, site: &Arc<Site>, vals: Option<&[Value]>, fed: Option<Value>, set: &Value, read: Option<&Value>, through: bool) -> bool {
        if site.is_empty() && d.last.is_none() && d.params.is_empty() {
            return false;
        }
        let slots = d.frame();
        // A function parameter's argument the call leaves out is the value it is fed.
        let (fed, extra) = match slots.fns_last && site.len() + 1 == d.params.len() {
            true => (None, fed),
            false => (fed, None),
        };
        own.frame = match slots.fns {
            false => None,
            true if through => self.own.frame.clone(),
            true => Some(Rc::new(Frame { def: d.clone(), site: site.clone(), caller: self.lex_rc(), read: None, vals: None, extra })),
        };
        let regs = own.regs.get_mut();
        regs.widen(slots.lay.width());
        bind_args(d, site, vals, fed, regs, set, read, self);
        true
    }

    /// The dictionaries the call `args` passes, made in this run; none for a call of a function
    /// without constraints.
    #[inline]
    pub(crate) fn call_dicts(&self, args: &Args) -> Option<std::sync::Arc<[super::traits::Dict]>> {
        let ds = args.cell.dicts()?;
        if let Some(b) = &ds.built {
            return Some(b.clone());
        }
        self.scope(|lex| Some(ds.srcs.iter().map(|s| s.get(lex.dicts.map(|d| &**d))).collect()))
    }

    /// `f` in a run of its own whose arguments given are `given` and whose dictionaries are
    /// `dicts`: the call of a method's `def`.
    pub(crate) fn in_method<R>(&self, given: Vec<Option<Value>>, dicts: std::sync::Arc<[super::traits::Dict]>, f: impl FnOnce() -> R) -> R {
        self.within(Lex::with(Regs::default(), None, given, Some(dicts)), f)
    }

    /// The run of a call in this one, its variables, frame and dictionaries `own`.
    #[inline]
    fn run_own(&self, own: Own) -> Run<'_> {
        Run { passes: self.passes, own, lex: RefCell::new(None), steps: self.steps, cx: self.cx.lend() }
    }
}

/// The tuple `v`, which `p` gave.
pub(crate) fn as_tuple(p: &Pipe, v: Value) -> Result<Rc<[Value]>, Error> {
    match v {
        Value::Tuple(vs) => Ok(vs),
        v => {
            let (p, k) = (super::ast::show(p), kind_of(&v));
            Err(Error::new(format!("internal error: {p} gives {k}, no tuple, which the check \
                should have reported")))
        }
    }
}

/// The error where `p` gives a value that is no function value, which the check rules out.
pub(crate) fn no_function(p: &Pipe, v: &Value) -> Error {
    let (p, k) = (super::ast::show(p), kind_of(v));
    Error::new(format!("internal error: {p} gives {k}, no function value, which \
        the check should have reported"))
}

/// The error where the expression `e` gives a value that is no word, which the check rules out.
pub(crate) fn no_word(e: &Pipe, v: &Value) -> Error {
    no_word_of(&super::ast::show_expr(e, 1), v)
}

/// `no_word` for the expression written `e`.
pub(crate) fn no_word_of(e: &str, v: &Value) -> Error {
    let k = kind_of(v);
    Error::new(format!("internal error: {e} gives {k}, no word, which the check should have \
        reported"))
}

/// `set` without repeats, the first of each kept (`list.distinct`).
pub(crate) fn distinct(set: Vec<Value>) -> Vec<Value> {
    let mut out: Vec<Value> = Vec::with_capacity(set.len());
    for c in set {
        if !out.iter().any(|o| o.same(&c)) {
            out.push(c);
        }
    }
    out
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

/// The error of a read of the local `n` before it is bound, which the check rules out.
fn unbound(n: &str) -> Error {
    Error::new(format!("internal error: {n} is read before it is bound, which the check should \
        have reported"))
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

/// The stack a call needs left, else it continues on a new one of `STACK_SEGMENT` bytes: more
/// than the work between two nested calls takes (an egglog run, a pass), which ran on 1 MB
/// stacks (a Windows main thread) before.
const RED_ZONE: usize = 1 << 20;
const STACK_SEGMENT: usize = 8 << 20;

/// Where the text `print` writes goes: `None` is the process's stderr.
pub(crate) type Sink = Option<Rc<dyn Fn(&str)>>;

thread_local! {
    static PRINT: RefCell<Sink> = const { RefCell::new(None) };
}

/// `f` with `print` writing to `sink`; `None` keeps the sink of the run under way.
pub(crate) fn with_print<R>(sink: Sink, f: impl FnOnce() -> R) -> R {
    struct Back(Option<Sink>);
    impl Drop for Back {
        fn drop(&mut self) {
            if let Some(s) = self.0.take() {
                PRINT.with(|p| *p.borrow_mut() = s);
            }
        }
    }
    let _back = Back(sink.map(|s| PRINT.with(|p| p.replace(Some(s)))));
    f()
}

/// `text` written where the run under way prints.
pub(crate) fn printed(text: &str) {
    match PRINT.with(|p| p.borrow().clone()) {
        Some(s) => s(text),
        None => eprint!("{text}"),
    }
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
    match p {
        _ if super::ast::passes_on(p) => StepKind::Nothing,
        Pipe::Seq(ps) if ps.iter().all(|q| step_kind(q) == StepKind::Nothing) => StepKind::Nothing,
        _ => StepKind::Value,
    }
}

/// Whether `d` is an `@inline` function named by an operator, whose call is an expression: the
/// junction at its cell hands the value its operands read, not its last operand.
pub(crate) fn infix(d: &super::defs::Def) -> bool {
    d.inline && super::lexer::is_operator(&d.name)
}

/// The position of the last parameter written in the arguments `args` of a call of `d`; a
/// function there is an argument the body applies.
pub(crate) fn written_at(d: &super::defs::Def, args: &Args) -> Option<usize> {
    let k = d.sig.params.len();
    (d.sig.last.as_ref().is_some_and(|i| !matches!(i.ty, Ty::Fn(..))) && args.len() > k).then_some(k)
}

/// `f` on the values of the first `k` arguments of `args` for the value parameters of
/// `params`, evaluated on `v` and made by their `@convert`s; `Value::Nothing` in the places of
/// the others.
#[inline]
pub(crate) fn arg_values<R>(env: &Run, params: &[super::types::Param], args: &Site, k: usize, v: &Value, f: impl FnOnce(&[Value]) -> R) -> Result<R, Error> {
    match k {
        0 => Ok(f(&[])),
        k => some_arg_values(env, params, args, k, v, f),
    }
}

fn some_arg_values<R>(env: &Run, params: &[super::types::Param], args: &Site, k: usize, v: &Value, f: impl FnOnce(&[Value]) -> R) -> Result<R, Error> {
    let eval = |vs: &mut [Value]| -> Result<(), Error> {
        for (i, slot) in vs.iter_mut().enumerate() {
            if let Some(t) = value_param(params, i) {
                *slot = env.conv(args.cell.wrap(i), args.value_code(i, t)(env, v)?)?;
            }
        }
        failed().map_or(Ok(()), Err)
    };
    match k {
        ..=4 => {
            let mut vs: [Value; 4] = std::array::from_fn(|_| Value::Nothing);
            eval(&mut vs[..k])?;
            Ok(f(&vs[..k]))
        }
        _ => {
            let mut vs = vec![Value::Nothing; k];
            eval(&mut vs)?;
            Ok(f(&vs))
        }
    }
}

/// The type of the value parameter of `params` argument `i` is for; `None` for a function.
pub(crate) fn value_param(params: &[super::types::Param], i: usize) -> Option<&Ty> {
    params.get(i).or_else(|| params.last().filter(|p| p.rep == super::types::Rep::Many)).map(|p| &p.ty).filter(|t| !matches!(t, Ty::Fn(..)))
}

/// Whether each argument of `args` for a value parameter of `params` is a value already.
pub(crate) fn values_done(params: &[super::types::Param], args: &[Pipe]) -> bool {
    let done = |a: &Pipe| matches!(a, Pipe::Lit(_) | Pipe::Var(Slot::Given(_)));
    args.iter().enumerate().all(|(i, a)| done(a) || value_param(params, i).is_none())
}

/// The names `p` may read as variables of the run, not those a sequence in it binds before, and
/// the parameters it reads, by position; inside the body of an `@inline` call too, which shares
/// the run.
pub(crate) fn reads(p: &Pipe, names: &mut Vec<String>, params: &mut Vec<usize>) {
    let mut all = |ps: &[Pipe]| ps.iter().for_each(|q| reads(q, names, params));
    match p {
        Pipe::Name(n) if n == super::ast::GIVEN => {}
        Pipe::Name(n) | Pipe::Var(Slot::Local(n, _)) => names.push(n.clone()),
        Pipe::Var(Slot::Param(i, _, _)) => params.push(*i),
        Pipe::App(f, ps) => {
            all(ps);
            if let Fun::Def(c) = f
                && c.def.inline
            {
                // The body's parameters are the call's own, those it leaves to the value it is
                // fed too, and so are the locals it binds, which each copy of the body binds
                // under names of its own.
                let mut own = Vec::new();
                reads(&c.body, &mut own, &mut Vec::new());
                own.retain(|n| !binds(&c.body, n) && !c.def.params.iter().any(|q| q.name == *n));
                names.append(&mut own);
            }
        }
        Pipe::Seq(ps) => {
            let mut bound: Vec<&String> = Vec::new();
            for q in ps {
                let mut read = Vec::new();
                reads(q, &mut read, params);
                names.extend(read.into_iter().filter(|n| !bound.contains(&n)));
                bound.extend(bound_locals(q));
            }
        }
        Pipe::Bind(_, q, _) | Pipe::Unpack(_, q) => reads(q, names, params),
        Pipe::Tuple(ps, _) => ps.iter().for_each(|(q, _)| reads(q, names, params)),
        Pipe::Apply(a) => match &a.head {
            Head::Call { call, .. } => reads(call, names, params),
            Head::Value(f, args) => {
                reads(f, names, params);
                args.iter().for_each(|(q, _)| reads(q, names, params));
            }
        },
        Pipe::Choice(c) => c.readings.iter().flatten().for_each(|q| reads(q, names, params)),
        Pipe::Lit(_) | Pipe::Var(Slot::Global(_) | Slot::Given(_)) | Pipe::FnValue(_) => {}
    }
}

/// The local variables the step `q` of a sequence binds for the steps after it.
pub(crate) fn bound_locals(q: &Pipe) -> Vec<&String> {
    match q {
        Pipe::Bind(Slot::Local(n, _), _, _) => vec![n],
        Pipe::Unpack(slots, _) => slots.iter().filter_map(|x| if let Slot::Local(n, _) = x { Some(n) } else { None }).collect(),
        _ => Vec::new(),
    }
}

/// Whether `p` binds the local variable `n`, in the bodies of its `@inline` calls too.
fn binds(p: &Pipe, n: &str) -> bool {
    super::defs::any(p, true, &mut |q| match q {
        Pipe::Bind(Slot::Local(m, _), _, _) => m == n,
        Pipe::Unpack(slots, _) => slots.iter().any(|x| matches!(x, Slot::Local(m, _) if m == n)),
        _ => false,
    })
}

/// How the call of `b` with `args` runs where it needs no steps of a call: an operator's code,
/// or a method whose implementation the check found is one, or `==` whose dictionary is
/// structural (`ast::Fast`).
#[inline]
pub(crate) fn fast(b: &Builtin, args: &Args) -> Option<Fast> {
    if args.cell.joint().is_some_and(|j| !j.plain) {
        return None;
    }
    in_place(b, args)
}

/// How the call `args` of `b` on the value a junction handed it runs in place on words, where
/// it does: an operator, or a method whose call the check made structural or whose dictionary
/// is of an implementation whose method is one.
#[inline]
pub(crate) fn in_place(b: &Builtin, args: &Args) -> Option<Fast> {
    match &b.imp {
        Impl::Operator(o) => Some(Fast::Op(*o)),
        Impl::Method(_) if args.cell.compares_structurally() => Some(Fast::Same),
        Impl::Method(m) => args.cell.dicts().and_then(|d| d.built.as_ref()).and_then(|ds| ds[0].operator(*m)).map(Fast::Op),
        _ => None,
    }
}

/// Whether a call of `b` with `args` whose first `m` arguments it evaluates may keep some of
/// their values (`Kept`): not where every one is quick to evaluate.
pub(crate) fn may_keep(b: &Builtin, args: &Args, m: usize) -> bool {
    let quick = |a: &Pipe| matches!(a, Pipe::Lit(_) | Pipe::Var(_));
    !args.iter().take(m).enumerate().all(|(i, a)| !b.is_value(i) || quick(a))
}

/// `with_values` for the first `m > 0` arguments, keeping their values as those of the call
/// numbered `site` where it is given.
#[inline]
#[allow(clippy::too_many_arguments)]
pub(crate) fn values_at<'i, R>(env: &Run, b: &Builtin, args: &Site, m: usize, site: Option<u64>, x: Option<&Value>, last: Last<'i>, f: impl FnOnce(&[Value], Last<'i>) -> R) -> Result<R, Error> {
    match site.map(|s| Kept::of(env, s, b, args, m)) {
        Some(k) => k.with(env, b, args, m, x, last, f),
        None => values_of(env, b, args, m, x, None, last, f),
    }
}

/// `with_values` for all the arguments of the call `args` of `b`, with the values `kept`
/// keeps for it (`Kept::new`).
pub(crate) fn with_kept_values<'i, R>(env: &Run, b: &Builtin, args: &Site, kept: &Kept, x: Option<&Value>, last: Last<'i>, f: impl FnOnce(&[Value], Last<'i>) -> R) -> Result<R, Error> {
    match b.values_end(args.len()) {
        0 => Ok(f(&[], last)),
        m => kept.with(env, b, args, m, x, last, f),
    }
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn values_of<'i, R>(env: &Run, b: &Builtin, args: &Site, m: usize, x: Option<&Value>, kept: Option<&Kept>, last: Last<'i>, f: impl FnOnce(&[Value], Last<'i>) -> R) -> Result<R, Error> {
    match m {
        ..=4 => values_in::<4, R>(env, b, args, m, x, kept, last, f),
        m => more_values(env, b, args, m, x, kept, last, f),
    }
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn more_values<'i, R>(env: &Run, b: &Builtin, args: &Site, m: usize, x: Option<&Value>, kept: Option<&Kept>, last: Last<'i>, f: impl FnOnce(&[Value], Last<'i>) -> R) -> Result<R, Error> {
    match m {
        ..=8 => values_in::<8, R>(env, b, args, m, x, kept, last, f),
        ..=16 => values_in::<16, R>(env, b, args, m, x, kept, last, f),
        ..=24 => values_in::<24, R>(env, b, args, m, x, kept, last, f),
        _ => {
            let mut vs = vec![Value::Nothing; m];
            fill(env, b, args, x, kept, &last, &mut vs)?;
            Ok(f(&vs, last))
        }
    }
}

/// `with_values` with room for `N` values on the stack.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn values_in<'i, const N: usize, R>(env: &Run, b: &Builtin, args: &Site, m: usize, x: Option<&Value>, kept: Option<&Kept>, last: Last<'i>, f: impl FnOnce(&[Value], Last<'i>) -> R) -> Result<R, Error> {
    let mut vs: [Value; N] = std::array::from_fn(|_| Value::Nothing);
    fill(env, b, args, x, kept, &last, &mut vs[..m])?;
    Ok(f(&vs[..m], last))
}

/// Evaluates into `vs` the arguments of `args` in its places that `b` evaluates, on `x` or
/// else on what `last` gives them; those `kept` keeps for the values the global variables
/// have now are taken from it, and it keeps those it may.
fn fill(env: &Run, b: &Builtin, args: &Site, x: Option<&Value>, kept: Option<&Kept>, last: &Last, vs: &mut [Value]) -> Result<(), Error> {
    let x = x.unwrap_or(last.get());
    for (i, v) in vs.iter_mut().enumerate() {
        if !b.is_value(i) {
            continue;
        }
        let keep = kept.filter(|k| k.reusable >> i.min(31) & 1 != 0);
        if let Some(got) = keep.and_then(|k| k.get(i)) {
            *v = got;
            continue;
        }
        let at = super::vars::version();
        let got = args.value_code(i, &b.sig.param(i).expect("a parameter").ty)(env, x)?;
        *v = env.conv(args.cell.wrap(i), got)?;
        if let Some(k) = keep.filter(|_| failed().is_none()) {
            k.put(i, at, v);
        }
    }
    failed().map_or(Ok(()), Err)
}

/// The values of the arguments of one call kept for its later evaluations: of those that are
/// pure and read no variable but global ones (`check::reusable`), with the `vars::version` they
/// were evaluated at. Taking one again while no global variable changed cannot be told from
/// evaluating it again: a pure argument gives the same value on the same values of the
/// variables it reads and does nothing else.
pub(crate) struct Kept {
    /// The positions of the arguments whose values it keeps, by bit.
    reusable: u32,
    /// It keeps every value the call evaluates, as one list (`every`).
    all: bool,
    values: RefCell<Vec<Option<(u64, Value)>>>,
    every: RefCell<Option<(u64, Rc<[Value]>)>>,
}

/// The calls whose values a run keeps at most (`Shared::kept`).
const KEPT_CALLS: usize = 4096;

static KEPT_KEYS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// A number for a group of statements whose value a run may keep, no other in the process.
pub(crate) fn kept_key() -> u64 {
    KEPT_KEYS.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
}

impl Kept {
    /// The values kept for the call `args` of `b` whose first `m` arguments it evaluates.
    pub(crate) fn new(env: &Run, b: &Builtin, args: &Args, m: usize) -> Kept {
        let ok = |(i, a): &(usize, &Pipe)| b.is_value(*i) && super::check::reusable(a, &env.passes.defs);
        let reusable = args.iter().take(m.min(32)).enumerate().filter(ok).fold(0, |s, (i, _)| s | 1 << i);
        let all = m <= 32 && (0..m).all(|i| !b.is_value(i) || reusable >> i & 1 != 0);
        Kept { reusable, all, values: RefCell::new(Vec::new()), every: RefCell::new(None) }
    }

    /// The values the run keeps for the call numbered `site`, of `b` with `args`.
    fn of(env: &Run, site: u64, b: &Builtin, args: &Args, m: usize) -> Rc<Kept> {
        let mut calls = env.cx.shared.kept.borrow_mut();
        if let Some(k) = calls.get(&site) {
            return k.clone();
        }
        if calls.len() >= KEPT_CALLS {
            calls.clear();
        }
        let k = Rc::new(Kept::new(env, b, args, m));
        calls.insert(site, k.clone());
        k
    }

    /// `f` on the values of the first `m` arguments of the call `args` of `b`, those it keeps
    /// for the values the global variables have now taken again.
    #[allow(clippy::too_many_arguments)]
    fn with<'i, R>(&self, env: &Run, b: &Builtin, args: &Site, m: usize, x: Option<&Value>, last: Last<'i>, f: impl FnOnce(&[Value], Last<'i>) -> R) -> Result<R, Error> {
        if !self.all {
            return values_of(env, b, args, m, x, Some(self), last, f);
        }
        let at = super::vars::version();
        let hit = match &*self.every.borrow() {
            Some((v, vs)) if *v == at && vs.len() == m => Some(vs.clone()),
            _ => None,
        };
        if let Some(vs) = hit {
            return Ok(f(&vs, last));
        }
        let mut vs = vec![Value::Nothing; m];
        fill(env, b, args, x, None, &last, &mut vs)?;
        let vs: Rc<[Value]> = vs.into();
        *self.every.borrow_mut() = Some((at, vs.clone()));
        Ok(f(&vs, last))
    }

    /// The value kept at `i`, if evaluated at the values the global variables have now.
    fn get(&self, i: usize) -> Option<Value> {
        match self.values.borrow().get(i) {
            Some(Some((at, v))) if *at == super::vars::version() => Some(v.clone()),
            _ => None,
        }
    }

    fn put(&self, i: usize, at: u64, v: &Value) {
        let mut vs = self.values.borrow_mut();
        if vs.len() <= i {
            vs.resize(i + 1, None);
        }
        vs[i] = Some((at, v.clone()));
    }
}

/// Binds in the variables `regs` of the call of `d` its value parameters to `vals` where given,
/// else to the values their arguments give on `read`, else `set`, in the caller's run `env`, its
/// last parameter to `set` (a last value parameter not written too), and the parameter after
/// the arguments to `fed` where given.
#[allow(clippy::too_many_arguments)]
fn bind_args(d: &super::defs::Def, args: &Site, vals: Option<&[Value]>, fed: Option<Value>, regs: &mut Regs, set: &Value, read: Option<&Value>, env: &Run) {
    let given = read.unwrap_or(set);
    let slots = d.frame();
    for (i, s) in slots.values.iter().take(args.len()).enumerate() {
        let Some(s) = *s else { continue };
        let v = match vals.and_then(|vs| vs.get(i)) {
            Some(v) => v.clone(),
            None => args.value_code(i, &d.params[i].ty)(env, given).and_then(|v| env.conv(args.cell.wrap(i), v)).unwrap_or_else(|e| {
                fail(&e);
                Value::Nothing
            }),
        };
        regs.set(s, v);
    }
    if let Some(s) = slots.last {
        regs.set(s, set.clone());
    }
    if let Some(s) = slots.next.filter(|_| args.len() + 1 == d.params.len()) {
        regs.set(s, fed.unwrap_or_else(|| set.clone()));
    }
}
