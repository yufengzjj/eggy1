//! Runs an `ast::Pipe`. Every step maps a value to another: a list (an ordered sequence of
//! values of one type, the first one first), a value of a foreign type or none, a tuple or a
//! function value; an operator applied to a value of its own. A function
//! is fed the value it is given as the check decided from the types (`ast::Joint`, in the node's
//! cell): as it is or through the `@junction` and `@convert` definitions chosen there; a
//! built-in function then runs through its entry of `builtins::BUILTINS`.

use super::ast::{Args, Fast, Fun, Head, Holds, Lit, Pipe, RoleCall, Slot};
#[cfg(feature = "testing")]
use super::ast::{Apply, Joint};
use super::builtins::{Builtin, Impl};
#[cfg(feature = "testing")]
use super::call::Call;
use super::error::Error;
use super::program::Compiled;
use super::types::Ty;
use super::value::Obj;
use std::any::{Any, TypeId};
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;

pub(crate) type Steps = Result<Value, Error>;

/// What the passes of one run share.
pub struct Env<'a> {
    pub(crate) passes: &'a Compiled,
    /// The run's value variables and arguments; those of the call where a pipeline argument
    /// is written while it runs.
    pub(crate) lex: RefCell<Rc<Lex>>,
    /// The libraries' states (`with_state`), innermost last; shared by the runs it starts.
    states: Rc<RefCell<Vec<(TypeId, Rc<dyn Any>)>>>,
    /// The steps of the junctions whose runs this is in, innermost first.
    pub(crate) steps: Option<&'a StepLink<'a>>,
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
#[derive(Clone)]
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

impl Value {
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
}

impl Closure {
    /// The closure of `l` written in the run `lex`: the values of the local variables it reads
    /// now, and the call's arguments where it reads parameters, so it holds no table it may be
    /// stored in.
    pub(crate) fn over(l: &std::sync::Arc<super::compile::Lambda>, lex: &Lex) -> Closure {
        let regs: HashMap<String, Value> = {
            let all = lex.regs.borrow();
            l.names().iter().filter_map(|n| all.get(n).cloned().map(|v| (n.clone(), v))).collect()
        };
        let frame = lex.frame.as_ref().filter(|_| l.reads_params()).cloned();
        let given = match l.holes() {
            Some(k) => vec![None; k],
            None => lex.given.clone(),
        };
        let lex = Lex { regs: Rc::new(RefCell::new(regs)), frame, given, dicts: lex.dicts.clone() };
        Closure { body: FnBody::Term(l.clone()), lex: Rc::new(lex), out: None }
    }

    /// The term it runs, for errors.
    pub(crate) fn name(&self) -> String {
        match &self.body {
            FnBody::Term(l) => super::ast::show(&l.pipe),
            FnBody::Step(_) => "step".into(),
        }
    }

    /// The term it runs, where it runs one.
    pub(crate) fn pipe(&self) -> Option<&Pipe> {
        match &self.body {
            FnBody::Term(l) => Some(&l.pipe),
            FnBody::Step(_) => None,
        }
    }

    /// It with its result then taking the `@convert` `w`.
    fn then(self, w: Option<std::sync::Arc<RoleCall>>) -> Closure {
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
    /// The value variables (`R = p`) and function variables (`f:term->num = size`); shared
    /// with the caller in the call of an `@inline` function, as `notes` is.
    pub(crate) regs: Rc<RefCell<HashMap<String, Value>>>,
    pub(crate) frame: Option<Frame>,
    /// The arguments a function value was given, by the position of its parameter among those
    /// left (`Slot::Given`); `None` for one not given yet.
    pub(crate) given: Vec<Option<Value>>,
    /// The dictionaries of the constraints of the function whose call this run is.
    pub(crate) dicts: Option<std::sync::Arc<[super::traits::Dict]>>,
}

impl Lex {
    pub(crate) fn new(frame: Option<Frame>) -> Rc<Lex> {
        Rc::new(Lex { regs: Default::default(), frame, given: Vec::new(), dicts: None })
    }

    /// This run with `given` as the arguments of the function value it calls.
    pub(crate) fn giving(&self, given: Vec<Option<Value>>) -> Rc<Lex> {
        Rc::new(Lex { regs: self.regs.clone(), frame: self.frame.clone(), given, dicts: self.dicts.clone() })
    }
}

/// The arguments of a call of a function with parameters.
#[derive(Clone)]
pub(crate) struct Frame {
    pub(crate) def: std::sync::Arc<super::defs::Def>,
    pub(crate) args: Args,
    /// The run where the call is written, which its function arguments run with.
    pub(crate) caller: Rc<Lex>,
    /// The value the arguments of an `@inline` call read where it is not the one its parameters
    /// are read on: the value before the `@convert` that made the one the call was fed, or the
    /// value an application was handed.
    pub(crate) read: Option<Value>,
}

/// `f` on `v` as the cell `cell` of the step says: as it is, or through the `@junction` and the
/// `@convert` the check chose there (`Env::joined`).
#[cfg(feature = "testing")]
#[inline]
fn fed(env: &Env, cell: &super::ast::Cell, v: Last, f: impl Fn(Last) -> Steps) -> Steps {
    match cell.joint() {
        Some(j) if !j.plain => env.joined(cell, j, v, &f),
        _ => f(v),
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

#[cfg(feature = "testing")]
thread_local! {
    /// The values the arguments of a call read where a `@convert` made the value it takes
    /// another, by the cell of the call, innermost last (`read_by_args`).
    static READS: RefCell<Vec<(super::ast::Cell, Value)>> = const { RefCell::new(Vec::new()) };
}

/// `f` with the arguments of the call whose cell is `cell` reading `x`.
#[cfg(feature = "testing")]
pub(crate) fn reading<R>(cell: &super::ast::Cell, x: Value, f: impl FnOnce() -> R) -> R {
    struct Pop;
    impl Drop for Pop {
        fn drop(&mut self) {
            READS.with(|r| r.borrow_mut().pop());
        }
    }
    READS.with(|r| r.borrow_mut().push((cell.clone(), x)));
    let _pop = Pop;
    f()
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
pub(crate) fn run_arg(args: &Args, i: usize, v: Value, env: &Env) -> Steps {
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

impl<'a> Env<'a> {
    pub(crate) fn new(passes: &'a Compiled) -> Env<'a> {
        Env::in_steps(passes, None)
    }

    /// A run of its own in the runs of the junctions whose steps are `steps`.
    pub(crate) fn in_steps(passes: &'a Compiled, steps: Option<&'a StepLink<'a>>) -> Env<'a> {
        let lex = RefCell::new(Lex::new(None));
        Env { passes, lex, states: Default::default(), steps }
    }

    /// The run of a junction in this one: its variables `lex`, its step `link`.
    pub(crate) fn junction_run<'s>(&'s self, lex: Rc<Lex>, link: &'s StepLink<'s>) -> Env<'s> {
        Env { passes: self.passes, lex: RefCell::new(lex), states: self.states.clone(), steps: Some(link) }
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

    /// `f` on `v` through the junction and the `@convert` of `j`, chosen at the step whose cell
    /// is `cell`: the junction's run given the step `f`, `f` on each value it fills made by the
    /// `@convert`, the arguments of the step reading that value as it was.
    #[cfg(feature = "testing")]
    #[inline(never)]
    fn joined(&self, cell: &super::ast::Cell, j: &Joint, v: Last, f: &dyn Fn(Last) -> Steps) -> Steps {
        let fill = |x: Last| match &j.convert {
            None => f(x),
            Some(c) => {
                let x = x.value();
                let made = self.convert(c, x.clone())?;
                reading(cell, x, || f(Last::Own(made)))
            }
        };
        match &j.junction {
            Some(r) if !j.applies => super::compile::junction(self, r, v, &fill),
            _ => fill(v),
        }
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

    /// The value of the value variable `r`.
    pub(crate) fn reg(&self, r: &str) -> Value {
        match self.lex.borrow().regs.borrow().get(r) {
            Some(v) => v.clone(),
            _ => {
                fail(&unbound(r));
                Value::Nothing
            }
        }
    }

    /// The value of the local variable `n`, a function variable's closure too.
    pub(crate) fn local(&self, n: &str) -> Steps {
        self.lex.borrow().regs.borrow().get(n).cloned().ok_or_else(|| unbound(n))
    }

    /// The closure the function variable `n` holds.
    pub(crate) fn local_closure(&self, n: &str) -> Closure {
        match self.lex.borrow().regs.borrow().get(n) {
            Some(Value::Fn(c)) => c.clone(),
            _ => unreachable!("{n} holds no function value"),
        }
    }

    /// Whether the parameter `i` of the call whose body runs is a value parameter.
    #[inline]
    pub(crate) fn takes_value(&self, i: usize) -> bool {
        self.lex.borrow().frame.as_ref().is_some_and(|f| !matches!(f.def.params[i].ty, Ty::Fn(..)))
    }

    /// The value of the argument of the value parameter `i` of the call whose body runs on `x`,
    /// evaluated in the run where the call is written on the value it reads, else `x`.
    pub(crate) fn value_param(&self, i: usize, x: &Value) -> Steps {
        let (call, caller, d, read) = {
            let lex = self.lex.borrow();
            let f = lex.frame.as_ref().expect("a parameter outside the body of its function");
            (f.args.clone(), f.caller.clone(), f.def.clone(), f.read.clone())
        };
        // A last parameter the call leaves to the value it is made on is bound to it (`bind_args`).
        if i >= call.len() {
            return Ok(self.reg(&d.params[i].name));
        }
        let v = self.within(caller, || call.value_code(i, &d.params[i].ty)(self, read.as_ref().unwrap_or(x)))?;
        self.conv(call.cell.wrap(i), v)
    }

    /// The argument of the function parameter `i` of the call whose body runs, applied to
    /// `last` in the run where the call is written, one call deeper, its result made the value
    /// the parameter takes.
    pub(crate) fn run_param(&self, i: usize, last: Last) -> Steps {
        let (call, caller) = {
            let lex = self.lex.borrow();
            let f = lex.frame.as_ref().expect("a parameter outside the body of its function");
            (f.args.clone(), f.caller.clone())
        };
        let out = deeper(|| super::ast::show(&call[i]), || self.within(caller, || match last {
            Last::Ref(v) => call.expr_code(i)(self, v),
            Last::Own(v) => call.code(i)(self, v),
        }))?;
        self.conv(call.cell.wrap(i), out)
    }

    /// The closure the argument of the function parameter `i` of the call whose body runs
    /// makes in the run where the call is written, its result taking the parameter's `@convert`.
    pub(crate) fn param_closure(&self, i: usize) -> Result<Closure, Error> {
        let (args, caller) = {
            let lex = self.lex.borrow();
            let f = lex.frame.as_ref().expect("a parameter outside the body of its function");
            (f.args.clone(), f.caller.clone())
        };
        match self.within(caller, || args.fn_code(i)(self, &Value::Nothing))? {
            Value::Fn(c) => Ok(c.then(args.cell.wrap_arc(i))),
            _ => unreachable!("argument {i} is no function value"),
        }
    }

    /// The function `f` written in the run `lex` applied to `last`. Every function value and
    /// pipeline argument is applied through it.
    #[cfg(feature = "testing")]
    fn apply_in(&self, f: &Pipe, lex: Rc<Lex>, last: Last) -> Result<Value, Error> {
        deeper(|| super::ast::show(f), || {
            let outer = self.lex.replace(lex);
            let out = match last {
                Last::Ref(v) => self.value_of(f, v),
                Last::Own(v) => step(f, v, self),
            };
            self.lex.replace(outer);
            out
        })
    }

    /// The argument of parameter `i` of the call whose body runs, applied to `last` in the
    /// run where the call is written, its result made the value the parameter takes.
    #[cfg(feature = "testing")]
    fn apply_param(&self, i: usize, last: Last) -> Result<Value, Error> {
        let (call, caller) = {
            let lex = self.lex.borrow();
            let f = lex.frame.as_ref().expect("a parameter outside the body of its function");
            (f.args.clone(), f.caller.clone())
        };
        let out = self.apply_in(&call[i], caller, last)?;
        self.conv(call.cell.wrap(i), out)
    }

    /// The value of the argument of the value parameter `i` (of type `t`) of the call whose
    /// body runs on `x`, evaluated in the run where the call is written.
    #[cfg(feature = "testing")]
    fn value_arg(&self, i: usize, t: Ty, x: &Value) -> Result<Value, Error> {
        let (call, caller, name) = {
            let lex = self.lex.borrow();
            let f = lex.frame.as_ref().expect("a parameter outside the body of its function");
            (f.args.clone(), f.caller.clone(), f.def.params.get(i).map(|p| p.name.clone()))
        };
        // A last parameter the call leaves to the value it is made on is bound to it (`bind_args`).
        if i >= call.len()
            && let Some(n) = name
        {
            return Ok(self.reg(&n));
        }
        let given = read_by_args(&call.cell, x);
        let v = self.within(caller, || self.arg_value(&call[i], &t, &given))?;
        self.conv(call.cell.wrap(i), v)
    }

    /// The function value the variable `name` of the run holds applied to `last`.
    pub(crate) fn apply_var(&self, name: &str, last: Last) -> Result<Value, Error> {
        super::compile::run_closure(self, &self.local_closure(name), last)
    }

    /// The argument `k` the function value whose call runs was given.
    pub(crate) fn given(&self, k: usize) -> Value {
        self.lex.borrow().given.get(k).cloned().flatten().expect("an argument given")
    }

    /// `f` with `lex` as the run's variables.
    pub(crate) fn within<R>(&self, lex: Rc<Lex>, f: impl FnOnce() -> R) -> R {
        let outer = self.lex.replace(lex);
        let r = f();
        self.lex.replace(outer);
        r
    }

    /// The function value of the step `p` no junction fills (`flows_not`).
    #[cfg(feature = "testing")]
    fn unfilled_value(&self, p: &Pipe) -> Steps {
        let c = match p {
            Pipe::App(..) => capture(&std::sync::Arc::new(p.fed_whole()), &self.lex.borrow()),
            Pipe::Apply(a) => partial_closure(a, &self.lex.borrow()),
            p => self.closure_of(p)?,
        };
        Ok(Value::Fn(c))
    }

    /// The function value the term `p` stands for in this run: a function variable's, a
    /// parameter's or an argument given, a call with parameters left, the one a step gives
    /// (a position of a tuple, a call of a `def` that gives one), or `p` on the value it is given.
    #[cfg(feature = "testing")]
    pub(crate) fn closure_of(&self, p: &Pipe) -> Result<Closure, Error> {
        Ok(match p {
            Pipe::Var(Slot::Local(n, Holds::Fn(..))) => self.local_closure(n),
            Pipe::Var(Slot::Given(k)) => match self.given(*k) {
                Value::Fn(c) => c,
                _ => unreachable!("argument {k} is no function value"),
            },
            Pipe::Var(Slot::Param(i, _, _)) => {
                let (args, caller) = {
                    let lex = self.lex.borrow();
                    let f = lex.frame.as_ref().expect("a parameter outside the body of its function");
                    (f.args.clone(), f.caller.clone())
                };
                return Ok(self.within(caller, || self.closure_of(&args[*i]))?.then(args.cell.wrap_arc(*i)));
            }
            Pipe::Apply(a) if matches!(a.head, Head::Call { .. }) && !a.takes_previous => partial_closure(a, &self.lex.borrow()),
            p if super::elab::gives_fn(p).is_some() => match self.tuple_value(p, &Value::Nothing)? {
                Value::Fn(c) => c,
                v => return Err(no_function(p, &v)),
            },
            p => capture(&std::sync::Arc::new(p.clone()), &self.lex.borrow()),
        })
    }

    /// What `p` gives on `set`, a value of type `ty`.
    #[cfg(feature = "testing")]
    pub(crate) fn result_of(&self, p: &Pipe, set: Value, ty: &Ty) -> Result<Value, Error> {
        let v = match ty {
            Ty::Tuple(_) | Ty::Fn(..) => self.tuple_value(p, &set)?,
            _ => step(p, set, self)?,
        };
        failed().map_or(Ok(v), Err)
    }

    /// The step `a` on the value `v` the step before gave, fed as the check decided.
    #[cfg(feature = "testing")]
    fn apply_step(&self, a: &std::sync::Arc<Apply>, v: Value) -> Result<Value, Error> {
        failed().map_or(Ok(()), Err)?;
        match a.takes_previous {
            true => fed(self, &a.feed, Last::Own(v), |x| self.apply_whole(a, x.value())),
            false => self.apply_whole(a, v),
        }
    }

    #[cfg(feature = "testing")]
    fn apply_whole(&self, a: &std::sync::Arc<Apply>, v: Value) -> Result<Value, Error> {
        match &a.head {
            Head::Call { .. } => {
                let c = partial_closure(a, &self.lex.borrow());
                match a.takes_previous {
                    true => {
                        let read = read_by_args(&a.feed, &v).into_owned();
                        let (more, last) = spread(a.holes.len(), v);
                        super::compile::apply_fn(self, &c, more, Some(last), Some(read))
                    }
                    false => Ok(Value::Fn(c)),
                }
            }
            Head::Value(f, args) => {
                let c = self.closure_of(f)?;
                let read = read_by_args(&a.feed, &v);
                let value = |(k, (q, t)): (usize, &(Pipe, Ty))| {
                    self.made(&a.feed, k, self.arg_value(q, t, &read)?)
                };
                let vals = args.iter().enumerate().map(value);
                let mut vals = vals.collect::<Result<Vec<_>, Error>>()?;
                let last = match a.takes_previous {
                    true => {
                        let (more, last) = spread(a.holes.len(), v);
                        vals.extend(more);
                        Some(last)
                    }
                    false => None,
                };
                deeper(|| super::ast::show(f), || super::compile::apply_fn(self, &c, vals, last, None))
            }
        }
    }

    /// The argument `q` for a parameter of type `t`, on `set`.
    #[cfg(feature = "testing")]
    fn arg_value(&self, q: &Pipe, t: &Ty, set: &Value) -> Result<Value, Error> {
        Ok(match (t, q) {
            (Ty::Foreign(..) | Ty::Sum(_) | Ty::Rec(_) | Ty::Var(_), Pipe::Var(Slot::Given(k))) => self.given(*k),
            (Ty::Foreign(..) | Ty::Sum(_) | Ty::Rec(_) | Ty::Var(_), _) => self.list_of(q, set),
            (Ty::Tuple(_), _) => self.tuple_value(q, set)?,
            _ => Value::Fn(self.closure_of(q)?),
        })
    }

    /// The word `e` gives on `set`, where the check made it a value of a type carried as one: a
    /// call evaluated in place (`fast`), a literal or a global variable read without a call,
    /// else the value `value_of` gives.
    #[cfg(feature = "testing")]
    #[inline]
    pub(crate) fn word(&self, e: &Pipe, set: &Value) -> Result<u64, Error> {
        match e {
            Pipe::Lit(Lit::Word(n)) => Ok(*n),
            Pipe::App(Fun::Builtin(b), args) if let Some(f) = fast(b, args) => self.operate(f, args, set),
            Pipe::Var(Slot::Global(i)) => match super::vars::value(*i) {
                Value::Word(n) => Ok(n),
                v => Err(no_word(e, &v)),
            },
            e => match self.value_of(e, set)? {
                Value::Word(n) => Ok(n),
                v => Err(no_word(e, &v)),
            },
        }
    }

    /// The call of `args` that runs as `f` says, on `set`: in place on words, or by
    /// `Value::same` on its two operands.
    #[cfg(feature = "testing")]
    #[inline]
    fn operate(&self, f: Fast, args: &Args, set: &Value) -> Result<u64, Error> {
        match f {
            Fast::Op(o) => o.apply(self, args, set),
            _ => Ok(self.value_of(&args[0], set)?.same(&self.value_of(&args[1], set)?) as u64),
        }
    }

    /// What `e` gives on `set`, as `step` gives it on a copy of `set`: literals, variables,
    /// operators and calls read `set` in place.
    #[cfg(feature = "testing")]
    pub(crate) fn value_of(&self, e: &Pipe, set: &Value) -> Steps {
        if flows_not(e) {
            return self.unfilled_value(e);
        }
        match e {
            Pipe::Lit(l) => Ok(l.value()),
            Pipe::Var(Slot::Global(i)) => Ok(super::vars::value(*i)),
            Pipe::Var(Slot::Local(r, Holds::Value)) => Ok(self.reg(r)),
            Pipe::App(Fun::Builtin(b), args) if let Some(f) = fast(b, args) => Ok(Value::Word(self.operate(f, args, set)?)),
            Pipe::App(Fun::Builtin(b), args) if !b.sig.gives_nothing() => match super::flow::written_last_at(b, args) {
                None => apply(b, args, Last::Ref(set), self),
                Some(k) => {
                    let last = self.list_of(&args[k], set);
                    failed().map_or(Ok(()), Err)?;
                    with_values(self, b, args, k, Some(set), Last::Own(last), |vs, last| fed(self, &args.cell, last, |x| call_on(b, args, vs, x, self)))?
                }
            },
            Pipe::App(Fun::Def(c), args) if !c.def.sig.gives_nothing() => match written_at(&c.def, args) {
                Some(k) if infix(&c.def) => fed(self, &args.cell, Last::Ref(set), |x| self.def_written(c, args, k, x.get())),
                Some(k) => self.def_written(c, args, k, set),
                None => fed(self, &args.cell, Last::Ref(set), |x| self.def_whole(c, args, x.value())),
            },
            Pipe::Apply(a) => self.apply_step(a, set.clone()),
            Pipe::Seq(ps) => scoped(|| run_seq(ps, set.clone(), self)),
            Pipe::Var(Slot::Local(n, Holds::Fn(t, cell))) if t.reads_given() => fed(self, cell, Last::Ref(set), |x| self.apply_var(n, x)),
            Pipe::Var(Slot::Given(k)) => match self.given(*k) {
                Value::Fn(c) => super::compile::run_closure(self, &c, Last::Ref(set)),
                v => Ok(v),
            },
            e => scoped(|| step(e, set.clone(), self)),
        }
    }

    /// The call of the `def` `c` whose last parameter `args[k]` is written, after a step that
    /// gave `v`: it and the other arguments evaluated on `v`, the call made on its value.
    #[cfg(feature = "testing")]
    fn def_written(&self, c: &std::sync::Arc<super::defs::Call>, args: &Args, k: usize, v: &Value) -> Steps {
        let last = self.list_of(&args[k], v);
        failed().map_or(Ok(()), Err)?;
        let d = &c.def;
        let cell = &args.cell;
        let (own, lex) = read_here(self, &d.sig.params, &args[..k], args, &read_by_args(cell, v))?;
        // An `@inline` body has its arguments in place, so it is made again with those read here.
        let remade = (d.inline && lex.is_some()).then(|| c.with_args(&own));
        let remade = remade.transpose().map_err(Error::new)?.map(std::sync::Arc::new);
        let c = remade.as_ref().unwrap_or(c);
        match infix(d) {
            true => self.within_given(lex, || self.def_whole(c, &own, last)),
            false => self.within_given(lex, || fed(self, &cell, Last::Own(last), |x| self.def_whole(c, &own, x.value()))),
        }
    }

    /// `f` with the run's arguments given extended to `lex`'s, where there is one.
    pub(crate) fn within_given<R>(&self, lex: Option<Rc<Lex>>, f: impl FnOnce() -> R) -> R {
        match lex {
            Some(lex) => self.within(lex, f),
            None => f(),
        }
    }

    /// The call of the `def` `c` with `args` on the value `x` it is fed: its body in a run of
    /// its own, or in the caller's for an `@inline` one.
    #[cfg(feature = "testing")]
    pub(crate) fn def_whole(&self, c: &std::sync::Arc<super::defs::Call>, args: &Args, x: Value) -> Steps {
        let d = &c.def;
        if !d.inline {
            let read = read_by_args(&args.cell, &x).into_owned();
            return self.run_def(self.runs(d), args, x, Some(&read));
        }
        if args.len() + 1 == d.params.len() && !d.step() {
            return self.last_given(args, x, |all| {
                // An `@inline` body has its arguments in place, so it is made again with the last one.
                let c = std::sync::Arc::new(c.with_args(all).map_err(Error::new)?);
                self.def_whole(&c, all, Value::Nothing)
            });
        }
        if d.expr || d.gives().is_some() {
            return self.inline_value(c, args, x);
        }
        if let Some(body) = c.direct(args) {
            return match &**body {
                Pipe::Seq(ps) => ps.iter().try_fold(x, |s, p| step(p, s, self)),
                body => step(body, x, self),
            };
        }
        self.in_frame(&c.def, args, None, || match &*c.body {
            Pipe::Seq(ps) => ps.iter().try_fold(x, |s, p| step(p, s, self)),
            body => step(body, x, self),
        })
    }

    /// `f` in the caller's run with the frame of a call of the `@inline` function `d` with
    /// `args`, whose parameters its body reads, on `read` where it is given one.
    pub(crate) fn in_frame<R>(&self, d: &std::sync::Arc<super::defs::Def>, args: &Args, read: Option<&Value>, f: impl FnOnce() -> R) -> R {
        let caller = self.lex.borrow().clone();
        let frame = Frame { def: d.clone(), args: args.clone(), caller: caller.clone(), read: read.cloned() };
        let lex = Lex { regs: caller.regs.clone(), frame: Some(frame), given: caller.given.clone(), dicts: caller.dicts.clone() };
        self.within(Rc::new(lex), f)
    }

    /// The definition a call of `d` runs: for a late one (`Def::late`), the one at its place in
    /// the program run.
    #[cfg(feature = "testing")]
    #[inline]
    fn runs<'s>(&'s self, d: &'s std::sync::Arc<super::defs::Def>) -> &'s std::sync::Arc<super::defs::Def> {
        match d.slot.filter(|_| !d.inline) {
            Some(i) => self.passes.def_at(i, &d.name, &d.module),
            None => d,
        }
    }

    /// The call of the function `d`, which is not `@inline`, with `args` on the value `x` it is
    /// fed, in a run of its own; its arguments read `read`, else `x`.
    pub(crate) fn run_def(&self, d: &std::sync::Arc<super::defs::Def>, args: &Args, x: Value, read: Option<&Value>) -> Steps {
        if args.len() + 1 == d.params.len() && !d.step() && !d.params.last().is_some_and(|p| p.ty.is_value()) {
            return self.last_given(args, x, |all| self.run_def(d, all, Value::Nothing, None));
        }
        deeper(|| d.name.clone(), || {
            if d.gives().is_some() {
                let run = self.call_env(d, args, &x, read);
                // `bind_args` records the error of an argument; the body's code does not look for it.
                failed().map_or(Ok(()), Err)?;
                return scoped(|| d.value_code()(&run, &x));
            }
            // Without arguments or a last parameter a call has no frame.
            if args.is_empty() && d.last.is_none() && d.params.is_empty() && args.cell.dicts().is_none() {
                let run = self.run_env();
                let r = scoped(|| d.body_code()(&run, x))?;
                return self.conv(d.out.as_deref(), r);
            }
            let run = self.call_env(d, args, &x, read);
            // `bind_args` records the error of an argument; the body's code does not look for it.
            failed().map_or(Ok(()), Err)?;
            let r = scoped(|| d.body_code()(&run, x))?;
            self.conv(d.out.as_deref(), r)
        })
    }

    /// `run` on `args` with `x` as its last argument: in place where it is a literal, else
    /// given to the run.
    pub(crate) fn last_given(&self, args: &Args, x: Value, run: impl FnOnce(&Args) -> Steps) -> Steps {
        let base = self.lex.borrow().given.len();
        let (last, given) = match Lit::of(x) {
            Ok(l) => (Pipe::Lit(l), None),
            Err(v) => (Pipe::Var(Slot::Given(base)), Some(v)),
        };
        let all: Args = args.iter().cloned().chain([last]).collect();
        all.cell.copy_wraps(&args.cell);
        if let Some(ds) = args.cell.dicts() {
            all.cell.set_dicts(ds.srcs.clone());
        }
        match given {
            Some(v) => {
                let lex = {
                    let lex = self.lex.borrow();
                    let mut all = lex.given.clone();
                    all.push(Some(v));
                    lex.giving(all)
                };
                self.within(lex, || run(&all))
            }
            None => run(&all),
        }
    }

    /// The call of the `@inline` function `c` that gives a number, a text, a tuple or a function
    /// value with `args` on `x`, in this run: its parameters bound, then its body's value.
    #[cfg(feature = "testing")]
    fn inline_value(&self, c: &std::sync::Arc<super::defs::Call>, args: &Args, x: Value) -> Steps {
        let direct = c.direct(args);
        let body = direct.unwrap_or(&c.body);
        let (binds, last) = match &**body {
            Pipe::Seq(ps) if direct.is_none() && c.def.has_names() => ps.split_last().map(|(l, b)| (b, l)).expect("a body"),
            b => (&[][..], b),
        };
        let run = || -> Steps {
            for p in binds {
                step(p, x.clone(), self)?;
            }
            match c.def.expr {
                true => self.value_of(last, &x),
                false => self.tuple_value(last, &x),
            }
        };
        let out = match direct.is_some() {
            true => scoped(run),
            false => self.in_frame(&c.def, args, None, || scoped(run)),
        };
        failed().map_or(out, Err)
    }

    /// What the list step `p` gives on `set`; no value after an error, which the run then
    /// gives.
    #[cfg(feature = "testing")]
    pub(crate) fn list_of(&self, p: &Pipe, set: &Value) -> Value {
        match p {
            Pipe::Var(Slot::Local(r, Holds::Value)) => self.reg(r),
            p => self.value_of(p, set).unwrap_or_else(|e| {
                fail(&e);
                Value::Nothing
            }),
        }
    }

    /// The tuple or function value `p` gives on `set`: a tuple, a tuple variable, a call of a
    /// function that gives one, or steps that end in one.
    #[cfg(feature = "testing")]
    pub(crate) fn tuple_value(&self, p: &Pipe, set: &Value) -> Result<Value, Error> {
        failed().map_or(Ok(()), Err)?;
        if flows_not(p) {
            return self.unfilled_value(p);
        }
        Ok(match p {
            Pipe::Tuple(ps, cell) => {
                let mut err = None;
                let vs: Rc<[Value]> = ps.iter().enumerate().map(|(i, (q, t))| self.position(q, t, set, cell, i).unwrap_or_else(|e| {
                    err.get_or_insert(e);
                    Value::Nothing
                })).collect();
                match err {
                    Some(e) => return Err(e),
                    None => Value::Tuple(vs),
                }
            }
            Pipe::Var(Slot::Local(n, _)) => self.lex.borrow().regs.borrow().get(n).cloned().ok_or_else(|| unbound(n))?,
            Pipe::Var(Slot::Given(k)) => self.given(*k),
            Pipe::Apply(a) => self.apply_step(a, set.clone())?,
            Pipe::App(Fun::Def(c), args) if let Some(k) = written_at(&c.def, args) => self.def_written(c, args, k, set)?,
            Pipe::App(Fun::Def(c), args) if c.def.inline => fed(self, &args.cell, Last::Ref(set), |x| self.def_whole(c, args, x.value()))?,
            Pipe::App(Fun::Def(c), args) => {
                let d = self.runs(&c.def);
                return deeper(|| d.name.clone(), || {
                    let run = self.call_env(d, args, set, Some(&*read_by_args(&args.cell, set)));
                    scoped(|| run.tuple_value(&d.body, set))
                });
            }
            Pipe::Seq(ps) => scoped(|| run_seq(ps, set.clone(), self))?,
            p => self.value_of(p, set)?,
        })
    }

    /// The tuple `p` gives on `set`.
    #[cfg(feature = "testing")]
    fn tuple(&self, p: &Pipe, set: &Value) -> Result<Rc<[Value]>, Error> {
        as_tuple(p, self.tuple_value(p, set)?)
    }

    /// The position `q` of type `t` of a tuple, on `set`.
    #[cfg(feature = "testing")]
    fn position(&self, q: &Pipe, t: &Ty, set: &Value, cell: &super::ast::Cell, i: usize) -> Result<Value, Error> {
        Ok(match t {
            Ty::Fn(..) => Value::Fn(Closure { out: cell.wrap_arc(i), ..capture(&std::sync::Arc::new(q.clone()), &self.lex.borrow()) }),
            _ => self.tuple_value(q, set)?,
        })
    }

    /// The run of a call of `d` on `set`, with its own value variables and the call's
    /// arguments, which read `read`, else `set`.
    pub(crate) fn call_env(&self, d: &std::sync::Arc<super::defs::Def>, args: &Args, set: &Value, read: Option<&Value>) -> Env<'a> {
        let run = self.run_env();
        if let Some(lex) = self.call_lex(d, args, set, read) {
            run.lex.replace(lex);
        }
        run
    }

    /// The value variables and frame of a call of `d` on `set`; `None` for one without
    /// arguments or a last parameter, whose body reads neither.
    fn call_lex(&self, d: &std::sync::Arc<super::defs::Def>, args: &Args, set: &Value, read: Option<&Value>) -> Option<Rc<Lex>> {
        let dicts = self.call_dicts(args);
        if args.is_empty() && d.last.is_none() && d.params.is_empty() {
            return dicts.map(|d| Rc::new(Lex { regs: Default::default(), frame: None, given: Vec::new(), dicts: Some(d) }));
        }
        let caller = self.lex.borrow().clone();
        let frame = Frame { def: d.clone(), args: args.clone(), caller: caller.clone(), read: None };
        let lex = Rc::new(Lex { regs: Default::default(), frame: Some(frame), given: Vec::new(), dicts });
        bind_args(d, args, &lex, set, read, self);
        Some(lex)
    }

    /// The dictionaries the call `args` passes, made in this run; none for a call of a function
    /// without constraints.
    #[inline]
    pub(crate) fn call_dicts(&self, args: &Args) -> Option<std::sync::Arc<[super::traits::Dict]>> {
        let ds = args.cell.dicts()?;
        if let Some(b) = &ds.built {
            return Some(b.clone());
        }
        let lex = self.lex.borrow();
        Some(ds.srcs.iter().map(|s| s.get(lex.dicts.as_deref())).collect())
    }

    /// `f` in a run of its own whose arguments given are `given` and whose dictionaries are
    /// `dicts`: the call of a method's `def`.
    pub(crate) fn in_method<R>(&self, given: Vec<Option<Value>>, dicts: std::sync::Arc<[super::traits::Dict]>, f: impl FnOnce() -> R) -> R {
        self.within(Rc::new(Lex { regs: Default::default(), frame: None, given, dicts: Some(dicts) }), f)
    }

    /// The run of a call without arguments.
    fn run_env(&self) -> Env<'a> {
        let lex = RefCell::new(Lex::new(None));
        Env { passes: self.passes, lex, states: self.states.clone(), steps: self.steps }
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
}

/// The error recorded by `fail` in the run under way.
pub(crate) fn failed() -> Option<Error> {
    FAILED.with(|f| f.borrow().clone()).map(Error::new)
}

/// Forgets the error `fail` recorded, for a program that starts.
pub(crate) fn clear_failed() {
    FAILED.with(|f| f.borrow_mut().take());
}

/// The stack a call needs left, else it continues on a new one of `STACK_SEGMENT` bytes: more
/// than the work between two nested calls takes (an egglog run, a pass), which ran on 1 MB
/// stacks (a Windows main thread) before.
const RED_ZONE: usize = 1 << 20;
const STACK_SEGMENT: usize = 8 << 20;

thread_local! {
    static DEPTH: Cell<u32> = const { Cell::new(0) };
    static MAX_DEPTH: Cell<u32> = const { Cell::new(super::run::DEFAULT_MAX_DEPTH) };
}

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

/// `f` with `max` the deepest nesting of calls `deeper` allows.
pub(crate) fn with_max_depth<R>(max: u32, f: impl FnOnce() -> R) -> R {
    struct Back(u32);
    impl Drop for Back {
        fn drop(&mut self) {
            MAX_DEPTH.with(|m| m.set(self.0));
        }
    }
    let _back = Back(MAX_DEPTH.with(|m| m.replace(max)));
    f()
}

/// `f` one call deeper, the call one of `name`; past the run's `max_depth` the error that ends
/// the run.
pub(crate) fn deeper<R>(name: impl FnOnce() -> String, f: impl FnOnce() -> Result<R, Error>) -> Result<R, Error> {
    struct Up;
    impl Drop for Up {
        fn drop(&mut self) {
            DEPTH.with(|d| d.set(d.get() - 1));
        }
    }
    let max = MAX_DEPTH.with(Cell::get);
    if DEPTH.with(|d| d.replace(d.get() + 1)) >= max {
        DEPTH.with(|d| d.set(d.get() - 1));
        let msg = format!("recursion deeper than {max} calls in {}, the run's limit", name());
        return Err(Error::new(msg));
    }
    let _up = Up;
    stacker::maybe_grow(RED_ZONE, STACK_SEGMENT, f)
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

/// The steps `ps` in turn, each on the value the one before gives.
#[cfg(feature = "testing")]
fn run_seq(ps: &[Pipe], v: Value, env: &Env) -> Result<Value, Error> {
    ps.iter().try_fold(v, |v, p| step(p, v, env))
}

/// The step `p` on the value `v` the step before gave: a function fed `v` as the check
/// decided, a value written, or `v` passed on by a step that gives nothing.
#[cfg(feature = "testing")]
pub(crate) fn step(p: &Pipe, v: Value, env: &Env) -> Result<Value, Error> {
    // Every element equals the input, so stopping anywhere keeps the result right.
    if let Some(e) = failed() {
        return Err(e);
    }
    if flows_not(p) {
        return env.unfilled_value(p);
    }
    match p {
        Pipe::App(Fun::Builtin(b), args) if let Some(f) = fast(b, args) => Ok(Value::Word(env.operate(f, args, &v)?)),
        Pipe::App(Fun::Builtin(b), args) => builtin_step(b, args, v, env),
        Pipe::App(Fun::Def(c), args) if c.def.sig.gives_nothing() => {
            match written_at(&c.def, args) {
                Some(k) => env.def_written(c, args, k, &v)?,
                None => fed(env, &args.cell, Last::Ref(&v), |x| env.def_whole(c, args, x.value()))?,
            };
            Ok(v)
        }
        Pipe::App(Fun::Def(c), args) => {
            if let Some(k) = written_at(&c.def, args) {
                return match infix(&c.def) {
                    true => fed(env, &args.cell, Last::Own(v), |x| env.def_written(c, args, k, x.get())),
                    false => env.def_written(c, args, k, &v),
                };
            }
            fed(env, &args.cell, Last::Own(v), |x| env.def_whole(c, args, x.value()))
        }
        Pipe::Seq(ps) => scoped(|| run_seq(ps, v, env)),
        Pipe::Var(Slot::Param(i, _, cell)) => {
            let ty = env.lex.borrow().frame.as_ref().map(|f| f.def.params[*i].ty.clone());
            if let Some(t) = ty.filter(|t| !matches!(t, Ty::Fn(..))) {
                return env.value_arg(*i, t, &v);
            }
            fed(env, cell, Last::Own(v), |x| env.apply_param(*i, x))
        }
        Pipe::Var(Slot::Local(n, Holds::Fn(t, cell))) if t.reads_given() => fed(env, cell, Last::Own(v), |x| env.apply_var(n, x)),
        Pipe::Var(Slot::Local(_, Holds::Fn(..))) => env.tuple_value(p, &v),
        Pipe::Var(Slot::Local(r, Holds::Value)) => Ok(env.reg(r)),
        Pipe::Var(Slot::Global(i)) => Ok(super::vars::value(*i)),
        Pipe::Var(Slot::Given(k)) => match env.given(*k) {
            Value::Fn(c) => super::compile::run_closure(env, &c, Last::Own(v)),
            x => Ok(x),
        },
        Pipe::Apply(a) => env.apply_step(a, v),
        Pipe::Choice(c) => match c.pick().map(|k| c.reading(k)) {
            Some(Ok(q)) => step(q, v, env),
            _ => Err(Error::new("internal error: a reading the check did not pick")),
        },
        Pipe::Tuple(..) => env.tuple_value(p, &v),
        Pipe::Unpack(slots, e) => {
            let vs = env.tuple(e, &v)?;
            let lex = env.lex.borrow();
            let mut regs = lex.regs.borrow_mut();
            for (x, val) in slots.iter().zip(vs.iter()) {
                if let Slot::Local(n, _) = x {
                    regs.insert(n.clone(), val.clone());
                }
            }
            Ok(v)
        }
        Pipe::Bind(x, e, cell) => {
            match x {
                Slot::Global(i) => {
                    let val = scoped(|| step(e, v.clone(), env))?;
                    super::vars::bind(*i, env.conv(cell.joint().and_then(|j| j.convert.as_deref()), val)?)
                }
                Slot::Local(r, held) => {
                    let val = match held {
                        Holds::Value => scoped(|| step(e, v.clone(), env))?,
                        Holds::Fn(t, _) if !t.reads_given() || super::ast::is_given(e) => scoped(|| step(e, v.clone(), env))?,
                        Holds::Fn(..) => Value::Fn(Closure { out: cell.joint().and_then(|j| j.convert.clone()), ..capture(e, &env.lex.borrow()) }),
                    };
                    env.lex.borrow().regs.borrow_mut().insert(r.clone(), val);
                }
                Slot::Param(..) | Slot::Given(_) => unreachable!("a parameter is not assigned"),
            }
            failed().map_or(Ok(v), Err)
        }
        Pipe::Lit(l) => Ok(l.value()),
        Pipe::Name(_) => Ok(v),
        Pipe::FnValue(_) => Ok(Value::Fn(env.closure_of(p)?)),
    }
}

/// The step of the built-in `b` with `args` on `v`: a function without a result run for what
/// it does, `v` passing on; else `b` fed its last parameter (`v`, or the one written in `args`).
#[cfg(feature = "testing")]
fn builtin_step(b: &Builtin, args: &Args, v: Value, env: &Env) -> Steps {
    if b.sig.gives_nothing() {
        fed(env, &args.cell, Last::Ref(&v), |x| call(b, args, x, env))?;
        return Ok(v);
    }
    let written = super::flow::written_last_at(b, args);
    let (last, at) = match written {
        Some(k) => (env.list_of(&args[k], &v), Some((k, v))),
        None => (v, None),
    };
    let cell = &args.cell;
    let out = match at {
        Some((k, v)) => with_values(env, b, args, k, Some(&v), Last::Own(last), |vs, last| fed(env, &cell, last, |x| call_on(b, args, vs, x, env)))??,
        None => fed(env, &cell, Last::Own(last), |x| call(b, args, x, env))?,
    };
    failed().map_or(Ok(out), Err)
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

/// The arguments `args` (for `params`) of a call of a `def` (`all`, whose cell they keep) with
/// each value argument evaluated on `v`, the value the arguments read: a word or text written
/// in its place (`Pipe::Lit`), another value given (`Slot::Given`) by the run's variables returned; `None`
/// where every one is a value already.
fn evaluated(env: &Env, params: &[super::types::Param], args: &[Pipe], all: &Args, v: &Value) -> Result<Option<(Args, Option<Rc<Lex>>)>, Error> {
    if values_done(params, args) {
        return Ok(None);
    }
    let ty = |i: usize| value_param(params, i);
    let done = |a: &Pipe| matches!(a, Pipe::Lit(_) | Pipe::Var(Slot::Given(_)));
    let base = env.lex.borrow().given.len();
    let mut given = Vec::new();
    let mut out = Vec::with_capacity(args.len());
    for (i, a) in args.iter().enumerate() {
        out.push(match ty(i) {
            Some(t) if !done(a) => match Lit::of(env.conv(all.cell.wrap(i), all.value_code(i, t)(env, v)?)?) {
                Ok(l) => Pipe::Lit(l),
                Err(v) => {
                    given.push(Some(v));
                    Pipe::Var(Slot::Given(base + given.len() - 1))
                }
            },
            _ => a.clone(),
        });
    }
    failed().map_or(Ok(()), Err)?;
    let lex = (!given.is_empty()).then(|| {
        let lex = env.lex.borrow();
        let mut all_given = lex.given.clone();
        all_given.extend(given);
        lex.giving(all_given)
    });
    Ok(Some((Args::with_cell(out, all.cell.clone()), lex)))
}

/// The type of the value parameter of `params` argument `i` is for; `None` for a function.
fn value_param(params: &[super::types::Param], i: usize) -> Option<&Ty> {
    params.get(i).or_else(|| params.last().filter(|p| p.rep == super::types::Rep::Many)).map(|p| &p.ty).filter(|t| !matches!(t, Ty::Fn(..)))
}

/// Whether each argument of `args` for a value parameter of `params` is a value already, which
/// `evaluated` leaves as it is.
pub(crate) fn values_done(params: &[super::types::Param], args: &[Pipe]) -> bool {
    let done = |a: &Pipe| matches!(a, Pipe::Lit(_) | Pipe::Var(Slot::Given(_)));
    args.iter().enumerate().all(|(i, a)| done(a) || value_param(params, i).is_none())
}

/// `evaluated`, the arguments as they are where none needs it.
pub(crate) fn read_here(env: &Env, params: &[super::types::Param], args: &[Pipe], all: &Args, v: &Value) -> Result<(Args, Option<Rc<Lex>>), Error> {
    Ok(evaluated(env, params, args, all, v)?.unwrap_or_else(|| (Args::with_cell(args.to_vec(), all.cell.clone()), None)))
}

/// The closure of `body` written in the run `lex`: the values of the local variables it reads
/// now, and the call's arguments where it reads parameters (the caller only for those that
/// are not numbers), so it holds no table it may be stored in.
#[cfg(feature = "testing")]
fn capture(body: &std::sync::Arc<Pipe>, lex: &Lex) -> Closure {
    // A step the value it is given fills takes that value whole, not one parameter after another:
    // `(f (1, 2))` with `add` for `f:(num, num)->num` is `(1, 2) | add`.
    match &**body {
        Pipe::Apply(a) if a.filled() => closure_over(&std::sync::Arc::new(Pipe::Seq(vec![(**body).clone()])), lex),
        _ => closure_over(body, lex),
    }
}

#[cfg(feature = "testing")]
fn closure_over(body: &std::sync::Arc<Pipe>, lex: &Lex) -> Closure {
    Closure::over(&std::sync::Arc::new(super::compile::Lambda::new((**body).clone())), lex)
}

/// The function value of the call `a` with its parameters left, written in the run `lex`:
/// none of them given yet.
#[cfg(feature = "testing")]
fn partial_closure(a: &std::sync::Arc<Apply>, lex: &Lex) -> Closure {
    closure_over(&std::sync::Arc::new(Pipe::Apply(a.clone())), lex)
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
/// it does.
#[inline]
pub(crate) fn in_place(b: &Builtin, args: &Args) -> Option<Fast> {
    match &b.imp {
        Impl::Operator(o) => Some(Fast::Op(*o)),
        Impl::Method(m) => match args.cell.fast() {
            Fast::Call => None,
            Fast::Unknown => found_fast(*m, args),
            f => Some(f),
        },
        _ => None,
    }
}

/// `fast` for the call `args` of the method `m` the first time it runs: an operator where the
/// dictionary the check made is of an implementation whose method is one.
#[cold]
fn found_fast(m: usize, args: &Args) -> Option<Fast> {
    let f = match args.cell.dicts().and_then(|d| d.built.as_ref()).and_then(|ds| ds[0].operator(m)) {
        Some(o) => Fast::Op(o),
        None => Fast::Call,
    };
    args.cell.set_fast(f);
    (f != Fast::Call).then_some(f)
}

/// The built-in function `b` applied to `args` and `last`, fed as the check decided.
#[cfg(feature = "testing")]
#[inline]
fn apply(b: &Builtin, args: &Args, last: Last, env: &Env) -> Result<Value, Error> {
    fed(env, &args.cell, last, |x| call(b, args, x, env))
}

/// The built-in function `b` applied to `args` and the value `last` it takes, its value
/// arguments evaluated first.
#[cfg(feature = "testing")]
#[inline]
pub(crate) fn call(b: &Builtin, args: &Args, last: Last, env: &Env) -> Result<Value, Error> {
    if let Some(f) = in_place(b, args) {
        return Ok(Value::Word(env.operate(f, args, last.get())?));
    }
    let run = |x: Option<&Value>, last| with_values(env, b, args, args.len(), x, last, |vs, last| call_on(b, args, vs, last, env));
    let read = match read_by_args(&args.cell, last.get()) {
        std::borrow::Cow::Owned(x) => Some(x),
        std::borrow::Cow::Borrowed(_) => None,
    };
    run(read.as_ref(), last)?
}

#[cfg(feature = "testing")]
#[inline]
fn call_on(b: &Builtin, args: &Args, vals: &[Value], last: Last, env: &Env) -> Result<Value, Error> {
    match &b.imp {
        Impl::Native(f) | Impl::Unstructural(f) if b.constrained => {
            let ds = env.call_dicts(args).expect("the dictionaries of a call the check wrote");
            let c = Call::new(args, vals, env);
            env.with_state(Rc::new(super::traits::WhereDicts(ds)), || f.call(&c, last))
        }
        Impl::Native(f) | Impl::Unstructural(f) => f.call(&Call::new(args, vals, env), last),
        Impl::Method(m) => {
            let d = &env.call_dicts(args).expect("the dictionary of a method's call")[0];
            // A call of an operator writes every operand; a dictionary takes the last as its last
            // parameter.
            match (b.sig.last.is_none(), vals.split_last()) {
                (true, Some((y, xs))) => d.run(*m, args, xs, Last::Ref(y), env),
                _ => d.run(*m, args, vals, last, env),
            }
        }
        Impl::Case(c) => c.run(args, last, env),
        Impl::Operator(_) => unreachable!("{} is evaluated in place (Env::operate)", b.name),
        Impl::Missing => unreachable!("{} is not implemented", b.name),
    }
}

/// `f` on the values of the arguments `args[..n]` of a call of `b`, each made the value its
/// parameter takes, up to the last it evaluates (`Builtin::is_value`), none in the places of
/// the others; and on `last`. The arguments read `x`, else the value `last` gives them.
#[cfg(feature = "testing")]
#[inline]
fn with_values<'i, R>(env: &Env, b: &Builtin, args: &Args, n: usize, x: Option<&Value>, last: Last<'i>, f: impl FnOnce(&[Value], Last<'i>) -> R) -> Result<R, Error> {
    match b.values_end(n) {
        0 => Ok(f(&[], last)),
        m => values_at(env, b, args, m, may_keep(b, args, m), x, last, f),
    }
}

/// Whether a call of `b` with `args` whose first `m` arguments it evaluates may keep some of
/// their values (`Kept`): not where every one is quick to evaluate.
pub(crate) fn may_keep(b: &Builtin, args: &Args, m: usize) -> bool {
    let quick = |a: &Pipe| matches!(a, Pipe::Lit(_) | Pipe::Var(_));
    !args.iter().take(m).enumerate().all(|(i, a)| !b.is_value(i) || quick(a))
}

/// `with_values` for the first `m > 0` arguments, keeping their values where `keeps`.
#[inline]
#[allow(clippy::too_many_arguments)]
pub(crate) fn values_at<'i, R>(env: &Env, b: &Builtin, args: &Args, m: usize, keeps: bool, x: Option<&Value>, last: Last<'i>, f: impl FnOnce(&[Value], Last<'i>) -> R) -> Result<R, Error> {
    match keeps.then(|| Kept::of(env, b, args, m)).flatten() {
        Some(k) => k.with(env, b, args, m, x, last, f),
        None => values_of(env, b, args, m, x, None, last, f),
    }
}

/// `with_values` for all the arguments of the call `args` of `b`, with the values `kept`
/// keeps for it (`Kept::new`).
pub(crate) fn with_kept_values<'i, R>(env: &Env, b: &Builtin, args: &Args, kept: &Kept, x: Option<&Value>, last: Last<'i>, f: impl FnOnce(&[Value], Last<'i>) -> R) -> Result<R, Error> {
    match b.values_end(args.len()) {
        0 => Ok(f(&[], last)),
        m => kept.with(env, b, args, m, x, last, f),
    }
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn values_of<'i, R>(env: &Env, b: &Builtin, args: &Args, m: usize, x: Option<&Value>, kept: Option<&Kept>, last: Last<'i>, f: impl FnOnce(&[Value], Last<'i>) -> R) -> Result<R, Error> {
    match m {
        ..=4 => values_in::<4, R>(env, b, args, m, x, kept, last, f),
        m => more_values(env, b, args, m, x, kept, last, f),
    }
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn more_values<'i, R>(env: &Env, b: &Builtin, args: &Args, m: usize, x: Option<&Value>, kept: Option<&Kept>, last: Last<'i>, f: impl FnOnce(&[Value], Last<'i>) -> R) -> Result<R, Error> {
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
fn values_in<'i, const N: usize, R>(env: &Env, b: &Builtin, args: &Args, m: usize, x: Option<&Value>, kept: Option<&Kept>, last: Last<'i>, f: impl FnOnce(&[Value], Last<'i>) -> R) -> Result<R, Error> {
    let mut vs: [Value; N] = std::array::from_fn(|_| Value::Nothing);
    fill(env, b, args, x, kept, &last, &mut vs[..m])?;
    Ok(f(&vs[..m], last))
}

/// Evaluates into `vs` the arguments of `args` in its places that `b` evaluates, on `x` or
/// else on what `last` gives them; those `kept` keeps for the values the global variables
/// have now are taken from it, and it keeps those it may.
fn fill(env: &Env, b: &Builtin, args: &Args, x: Option<&Value>, kept: Option<&Kept>, last: &Last, vs: &mut [Value]) -> Result<(), Error> {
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

/// The calls whose values are kept (`Kept`) while a program runs, by the address of their
/// arguments, with the arguments, which keep that address theirs; and the program, whose
/// definitions they were judged by.
struct Store {
    passes: *const Compiled,
    calls: super::hash::FastMap<*const Pipe, (Args, Rc<Kept>)>,
}

/// The calls a store keeps at most; past that it starts again.
const STORE_CALLS: usize = 4096;

thread_local! {
    static STORE: RefCell<Option<Store>> = const { RefCell::new(None) };
}

/// `f` as a run of the program `passes`: the values of the pure arguments of the calls it makes
/// are kept (`Kept`) until it ends; a run it starts keeps none.
pub(crate) fn keeping<R>(passes: &Compiled, f: impl FnOnce() -> R) -> R {
    struct End(bool);
    impl Drop for End {
        fn drop(&mut self) {
            if self.0 {
                STORE.with_borrow_mut(|s| *s = None);
            }
        }
    }
    let _end = End(STORE.with_borrow_mut(|s| match s {
        Some(_) => false,
        None => {
            *s = Some(Store { passes, calls: Default::default() });
            true
        }
    }));
    f()
}

impl Kept {
    /// The values kept for the call `args` of `b` whose first `m` arguments it evaluates.
    pub(crate) fn new(env: &Env, b: &Builtin, args: &Args, m: usize) -> Kept {
        let ok = |(i, a): &(usize, &Pipe)| b.is_value(*i) && super::check::reusable(a, &env.passes.defs);
        let reusable = args.iter().take(m.min(32)).enumerate().filter(ok).fold(0, |s, (i, _)| s | 1 << i);
        let all = m <= 32 && (0..m).all(|i| !b.is_value(i) || reusable >> i & 1 != 0);
        Kept { reusable, all, values: RefCell::new(Vec::new()), every: RefCell::new(None) }
    }

    /// The values kept for the call `args` of `b` in the run of the program under way; none
    /// outside one or in a run it starts.
    fn of(env: &Env, b: &Builtin, args: &Args, m: usize) -> Option<Rc<Kept>> {
        STORE.with_borrow_mut(|s| {
            let s = s.as_mut().filter(|s| std::ptr::eq(s.passes, env.passes))?;
            if let Some((_, k)) = s.calls.get(&args.as_ptr()) {
                return Some(k.clone());
            }
            if s.calls.len() >= STORE_CALLS {
                s.calls.clear();
            }
            let k = Rc::new(Kept::new(env, b, args, m));
            s.calls.insert(args.as_ptr(), (args.clone(), k.clone()));
            Some(k)
        })
    }

    /// `f` on the values of the first `m` arguments of the call `args` of `b`, those it keeps
    /// for the values the global variables have now taken again.
    #[allow(clippy::too_many_arguments)]
    fn with<'i, R>(&self, env: &Env, b: &Builtin, args: &Args, m: usize, x: Option<&Value>, last: Last<'i>, f: impl FnOnce(&[Value], Last<'i>) -> R) -> Result<R, Error> {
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

/// The value the arguments of the call whose cell is `cell` read where it takes `x`: the value
/// before the `@convert` that made `x` (`reading`), else `x`.
#[cfg(feature = "testing")]
#[inline]
fn read_by_args<'x>(cell: &super::ast::Cell, x: &'x Value) -> std::borrow::Cow<'x, Value> {
    if cell.joint().is_none_or(|j| j.convert.is_none()) && !cell.reads_handed() {
        return std::borrow::Cow::Borrowed(x);
    }
    let read = READS.with(|r| {
        let r = r.borrow();
        if r.is_empty() {
            return None;
        }
        r.iter().rev().find(|(c, _)| c.same(&cell)).map(|(_, v)| v.clone())
    });
    match read {
        Some(v) => std::borrow::Cow::Owned(v),
        None => std::borrow::Cow::Borrowed(x),
    }
}

/// Binds in the run `lex` of the call of `d` its value parameters to the values their
/// arguments give on `read`, else `set`, in the caller's run `env`, and its last parameter to
/// `set` (a last value parameter not written too).
fn bind_args(d: &super::defs::Def, args: &Args, lex: &Lex, set: &Value, read: Option<&Value>, env: &Env) {
    let given = read.unwrap_or(set);
    let values: Vec<(String, Value)> = d.params.iter().zip(args.iter()).enumerate().filter(|(_, (p, _))| !matches!(p.ty, Ty::Fn(..))).map(|(i, (p, _))| {
        let v = args.value_code(i, &p.ty)(env, given).and_then(|v| env.conv(args.cell.wrap(i), v)).unwrap_or_else(|e| {
            fail(&e);
            Value::Nothing
        });
        (p.name.clone(), v)
    }).collect();
    let mut regs = lex.regs.borrow_mut();
    regs.extend(values);
    if let Some(g) = &d.last {
        regs.insert(g.clone(), set.clone());
    }
    if let Some(p) = d.params.get(args.len()).filter(|p| args.len() + 1 == d.params.len() && !d.step() && !matches!(p.ty, Ty::Fn(..))) {
        regs.insert(p.name.clone(), set.clone());
    }
}
