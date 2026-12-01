//! Runs an `ast::Pipe`. Every step maps a value to another: a list (an ordered sequence of
//! values of one type, the first one first), an element (a foreign value) or none, a number, a
//! text, a tuple or a function value; an expression gives a number for its input. A function
//! is fed its input as the check decided from the types (`ast::Feed`, in the node's cell): as
//! it is, on each element of a list, on the value of an `X?`, or as the list of it; a built-in
//! function then runs through its entry of `builtins::BUILTINS`.

use super::ast::{Apply, Args, Feed, Fun, Head, Holds, Pipe, Slot};
use super::builtins::{Builtin, Cmp, Impl, Operator};
use super::error::Error;
use super::host;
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
    /// The run's list variables and arguments; those of the call where a pipeline argument
    /// is written while it runs.
    pub(crate) lex: RefCell<Rc<Lex>>,
    /// The libraries' states (`with_state`), innermost last; shared by the runs it starts.
    states: Rc<RefCell<Vec<(TypeId, Rc<dyn Any>)>>>,
}

/// What a term of the language gives: a number, a text, a list, an element (a foreign value),
/// none (an element that is not there), a function value, or a tuple of those.
#[derive(Clone)]
pub enum Value {
    Num(u64),
    Text(std::sync::Arc<str>),
    List(Vec<Value>),
    Foreign(Obj),
    None,
    Fn(Closure),
    Tuple(Rc<[Value]>),
    /// A value of a sum: its tag (`sums::tag_id`) and the value it carries.
    Sum(u32, Option<Rc<Value>>),
}

impl Value {
    /// The elements of a list; an element alone; none of none or of any other value.
    #[inline]
    pub fn elems(&self) -> &[Value] {
        match self {
            Value::List(g) => g,
            Value::Foreign(_) => std::slice::from_ref(self),
            _ => &[],
        }
    }

    /// `elems`, owned.
    pub fn into_elems(self) -> Vec<Value> {
        match self {
            Value::List(g) => g,
            Value::Foreign(_) => vec![self],
            _ => Vec::new(),
        }
    }

    /// The list of `elems`.
    pub fn into_list(self) -> Value {
        match self {
            Value::List(_) => self,
            v => Value::List(v.into_elems()),
        }
    }

    /// Equal values: numbers, texts and none by value, lists and tuples position by position,
    /// foreign values by `Obj::same`; function values are never equal.
    pub fn same(&self, o: &Value) -> bool {
        match (self, o) {
            (Value::Num(a), Value::Num(b)) => a == b,
            (Value::Text(a), Value::Text(b)) => a == b,
            (Value::None, Value::None) => true,
            (Value::Foreign(a), Value::Foreign(b)) => a.same(b),
            (Value::List(a), Value::List(b)) => a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x.same(y)),
            (Value::Tuple(a), Value::Tuple(b)) => a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x.same(y)),
            (Value::Sum(s, x), Value::Sum(t, y)) => s == t && match (x, y) {
                (Some(x), Some(y)) => x.same(y),
                (x, y) => x.is_none() && y.is_none(),
            },
            _ => false,
        }
    }
}

/// A function value: a term that takes the input implicitly (`size`, `(under 20)`,
/// `(with_budget 8 rewrite)`), or a call with parameters left (`ast::Apply`), and what it
/// reads of the run it is written in: the values its local variables had then, the call's
/// arguments, and for a call the arguments given so far (`Lex::given`), wherever it is applied.
#[derive(Clone)]
pub struct Closure {
    pub(crate) body: std::sync::Arc<Pipe>,
    pub(crate) lex: Rc<Lex>,
}

impl Closure {
    /// Its type where the term it runs tells it: a function written alone or applied to some
    /// of its arguments.
    pub fn ty(&self) -> Option<Ty> {
        let t = match &*self.body {
            Pipe::Apply(a) => Some(a.shown_ty()),
            Pipe::Var(Slot::Local(_, Holds::Fn(t))) => Some(t.clone()),
            Pipe::FnValue(f) => match &**f {
                Pipe::App(Fun::Builtin(b), _) => Some(super::flow::fn_type(b.sig)),
                Pipe::App(Fun::Def(c), _) => Some(super::flow::fn_type(&super::defs::sig_of(&c.def))),
                _ => None,
            },
            _ => None,
        };
        t.filter(Ty::is_function)
    }
}

/// The input a function is applied to: the value a step takes, or the one an expression reads.
pub(crate) enum In<'s> {
    Own(Value),
    Ref(&'s Value),
}

impl In<'_> {
    #[inline]
    pub(crate) fn get(&self) -> &Value {
        match self {
            In::Own(v) => v,
            In::Ref(v) => v,
        }
    }

    pub(crate) fn value(self) -> Value {
        match self {
            In::Own(v) => v,
            In::Ref(v) => v.clone(),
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
    pub(crate) call: std::sync::Arc<super::defs::Call>,
    pub(crate) args: Args,
    /// The run where the call is written, which its function arguments run with.
    pub(crate) caller: Rc<Lex>,
}

/// `f` on `v` fed as `feed`: as it is, on each element of a list (the results a list, those
/// that are not none, or the result lists joined), on the value of an `X?` (none staying none,
/// or the empty list), or on the list of `v` alone.
#[inline]
pub(crate) fn fed(feed: Feed, v: In, mut f: impl FnMut(In) -> Steps) -> Steps {
    match feed {
        Feed::Whole => f(v),
        Feed::Map | Feed::MapSome | Feed::Concat => {
            let mut out = Vec::new();
            let mut each = |x: In| -> Result<(), Error> {
                match (feed, f(x)?) {
                    (Feed::MapSome, Value::None) => {}
                    (Feed::Concat, r) => out.extend(r.into_elems_all()),
                    (_, r) => out.push(r),
                }
                Ok(())
            };
            match v {
                In::Own(Value::List(l)) => l.into_iter().try_for_each(|x| each(In::Own(x)))?,
                In::Ref(Value::List(l)) => l.iter().try_for_each(|x| each(In::Ref(x)))?,
                v => return Err(Error(format!("internal error: {} is mapped, which the check should have made a list", kind_of(v.get())))),
            }
            Ok(Value::List(out))
        }
        Feed::Opt if matches!(v.get(), Value::None) => Ok(Value::None),
        Feed::OptList if matches!(v.get(), Value::None) => Ok(Value::List(Vec::new())),
        Feed::Opt | Feed::OptList => f(v),
        Feed::Single => f(In::Own(Value::List(vec![v.value()]))),
        Feed::SingleOpt => f(In::Own(Value::List(match v.value() {
            Value::None => Vec::new(),
            v => vec![v],
        }))),
    }
}

/// The value a step fed as `feed` gives where it is skipped past the time limit: its input,
/// as the list of it where the function takes no list and gives one (`wraps`).
fn skipped(feed: Feed, v: Value, wraps: bool) -> Value {
    let list = |v: Value| match v {
        Value::None => Value::List(Vec::new()),
        v => Value::List(vec![v]),
    };
    match feed {
        Feed::Whole | Feed::Opt if wraps => list(v),
        Feed::OptList | Feed::Single | Feed::SingleOpt => list(v),
        _ => v,
    }
}

/// How the first step of the body `p` of an `@inline` function is fed what the body starts
/// on, after the input it names.
fn first_feed(p: &Pipe) -> Feed {
    match p {
        Pipe::Seq(ps) => ps.iter().find(|q| !matches!(q, Pipe::Var(Slot::Local(_, Holds::Value)))).map_or(Feed::Whole, first_feed),
        Pipe::App(_, args) => args.cell.feed(),
        Pipe::Apply(a) => a.feed.feed(),
        Pipe::Var(Slot::Param(_, _, c)) => c.feed(),
        _ => Feed::Whole,
    }
}

/// The result `r` of a pipeline argument made the value its parameter takes (`ast::Feed`:
/// `Whole`, `Single`, `SingleOpt`).
#[inline]
fn wrapped(w: Feed, r: Value) -> Value {
    match (w, r) {
        (Feed::Single, r) => Value::List(vec![r]),
        (Feed::SingleOpt, Value::None) => Value::List(Vec::new()),
        (Feed::SingleOpt, r) => Value::List(vec![r]),
        (_, r) => r,
    }
}

/// The pipeline argument `args[i]` applied to `v`, its result made the value its parameter
/// takes.
pub(crate) fn run_arg(args: &Args, i: usize, v: Value, env: &Env) -> Steps {
    Ok(wrapped(args.cell.wrap(i), step(&args[i], v, env)?))
}

fn kind_of(v: &Value) -> String {
    match v {
        Value::Num(_) => "a number".into(),
        Value::Text(_) => "a text".into(),
        Value::List(_) => "a list".into(),
        Value::Foreign(o) => format!("a {}", o.type_name()),
        Value::None => "none".into(),
        Value::Fn(_) => "a function".into(),
        Value::Tuple(_) => "a tuple".into(),
        Value::Sum(..) => "a value of a sum".into(),
    }
}

impl Value {
    /// The values of a list; any other value alone.
    fn into_elems_all(self) -> Vec<Value> {
        match self {
            Value::List(g) => g,
            v => vec![v],
        }
    }
}

impl<'a> Env<'a> {
    pub(crate) fn new(passes: &'a Compiled) -> Env<'a> {
        let lex = RefCell::new(Lex::new(None));
        Env { passes, lex, states: Default::default() }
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

    /// The text `p` gives on `set`: a string literal, a variable or parameter that holds one, a function
    /// that gives a text on its input written or on `set`, or steps that end in one.
    pub(crate) fn text_of(&self, p: &Pipe, set: &Value) -> Result<std::sync::Arc<str>, Error> {
        match p {
            Pipe::Text(t) => Ok(t.clone()),
            Pipe::Var(Slot::Local(n, Holds::Value)) => match self.lex.borrow().regs.borrow().get(n) {
                Some(Value::Text(t)) => Ok(t.clone()),
                Some(Value::None) => Err(none(p)),
                _ => Err(unbound(n)),
            },
            Pipe::Var(Slot::Param(i, _, _)) => match self.apply_param(*i, In::Ref(set), &Ty::Text)? {
                Value::Text(t) => Ok(t),
                _ => Ok("".into()),
            },
            p => match self.value_of(p, set)? {
                Value::Text(t) => Ok(t),
                Value::None => Err(none(p)),
                _ => Ok("".into()),
            },
        }
    }

    /// The value of the value variable `r`.
    pub(crate) fn reg(&self, r: &str) -> Value {
        match self.lex.borrow().regs.borrow().get(r) {
            Some(v) => v.clone(),
            _ => {
                fail(&unbound(r));
                Value::List(Vec::new())
            }
        }
    }

    /// The first element of the list the value variable `r` holds.
    pub(crate) fn reg_main(&self, r: &str) -> Option<Value> {
        match self.lex.borrow().regs.borrow().get(r) {
            Some(v) => v.elems().first().cloned(),
            _ => {
                fail(&unbound(r));
                None
            }
        }
    }

    /// The function `f` written in the run `lex` applied to `input`: a number or a text where
    /// `want` is one, else what its steps give. Every function value and pipeline argument is
    /// applied through it.
    fn apply_in(&self, f: &Pipe, lex: Rc<Lex>, input: In, want: &Ty) -> Result<Value, Error> {
        deeper(|| super::ast::show(f), || {
            let outer = self.lex.replace(lex);
            let out = match want {
                Ty::Num => Ok(Value::Num(self.value(f, input.get()))),
                Ty::Text => self.text_of(f, input.get()).map(Value::Text),
                _ => step(f, input.value(), self),
            };
            self.lex.replace(outer);
            out
        })
    }

    /// The argument of parameter `i` of the call whose body runs, applied to `input` in the
    /// run where the call is written, its result made the value the parameter takes.
    fn apply_param(&self, i: usize, input: In, want: &Ty) -> Result<Value, Error> {
        let (call, caller) = {
            let lex = self.lex.borrow();
            let f = lex.frame.as_ref().expect("a parameter outside the body of its function");
            (f.args.clone(), f.caller.clone())
        };
        let out = self.apply_in(&call[i], caller, input, want)?;
        Ok(wrapped(call.cell.wrap(i), out))
    }

    /// The value of the argument of the value parameter `i` (of type `t`) of the call whose
    /// body runs on `x`, evaluated in the run where the call is written.
    fn value_arg(&self, i: usize, t: Ty, x: &Value) -> Result<Value, Error> {
        let (call, caller, name) = {
            let lex = self.lex.borrow();
            let f = lex.frame.as_ref().expect("a parameter outside the body of its function");
            (f.args.clone(), f.caller.clone(), f.call.def.params.get(i).map(|p| p.name.clone()))
        };
        // A last parameter the call leaves to the value it is made on is bound to it (`bind_args`).
        if i >= call.len()
            && let Some(n) = name
        {
            return Ok(self.reg(&n));
        }
        let given = args_input(&call, x);
        let v = self.within(caller, || self.arg_value(&call[i], &t, &given))?;
        Ok(wrapped(call.cell.wrap(i), v))
    }

    /// The function value the variable `name` of the run holds applied to `input`.
    fn apply_var(&self, name: &str, input: In, want: &Ty) -> Result<Value, Error> {
        let f = match self.lex.borrow().regs.borrow().get(name) {
            Some(Value::Fn(c)) => c.clone(),
            _ => unreachable!("{name} holds no function value"),
        };
        self.run_closure(&f, input, want)
    }

    /// The closure `c` applied to `input`, its last parameter: a value of type `want`, or the
    /// function of the parameters still left.
    pub(crate) fn run_closure(&self, c: &Closure, input: In, want: &Ty) -> Result<Value, Error> {
        match &*c.body {
            Pipe::Apply(a) if matches!(a.head, Head::Call { .. }) => self.apply_fn(c, Vec::new(), Some(input.value()), want),
            body => self.apply_in(body, c.lex.clone(), input, want),
        }
    }

    /// The argument `k` the function value whose call runs was given.
    fn given(&self, k: usize) -> Value {
        self.lex.borrow().given.get(k).cloned().flatten().expect("an argument given")
    }

    /// `f` with `lex` as the run's variables.
    fn within<R>(&self, lex: Rc<Lex>, f: impl FnOnce() -> R) -> R {
        let outer = self.lex.replace(lex);
        let r = f();
        self.lex.replace(outer);
        r
    }

    /// The function value the term `p` stands for in this run: a function variable's, a
    /// parameter's or an argument given, a call with parameters left, the one a step gives
    /// (a position of a tuple, a call of a `def` that gives one), or `p` on its input.
    pub(crate) fn closure_of(&self, p: &Pipe) -> Result<Closure, Error> {
        Ok(match p {
            Pipe::Var(Slot::Local(n, Holds::Fn(_))) => match self.lex.borrow().regs.borrow().get(n) {
                Some(Value::Fn(c)) => c.clone(),
                _ => unreachable!("{n} holds no function value"),
            },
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
                return self.within(caller, || self.closure_of(&args[*i]));
            }
            Pipe::Apply(a) if matches!(a.head, Head::Call { .. }) && !a.takes_input => partial_closure(a, &self.lex.borrow()),
            p if matches!(p, Pipe::Index(..)) || super::elab::gives_fn(p).is_some() => match self.tuple_value(p, &Value::List(Vec::new()))? {
                Value::Fn(c) => c,
                v => return Err(Error(format!("internal error: {} gives {}, no function value, which the check should have reported", super::ast::show(p), kind_of(&v)))),
            },
            p => capture(&std::sync::Arc::new(p.clone()), &self.lex.borrow()),
        })
    }

    /// The closure `c` given `args` for its first parameters left and `input` for its last:
    /// the function of the parameters still left, or what it gives, of type `want`.
    pub(crate) fn apply_fn(&self, c: &Closure, args: Vec<Value>, input: Option<Value>, want: &Ty) -> Result<Value, Error> {
        let head = match &*c.body {
            Pipe::Apply(a) => match &a.head {
                Head::Call { call, on_set, .. } => Some((a, call, on_set)),
                Head::Value(..) => None,
            },
            _ => None,
        };
        let Some((a, call, on_set)) = head else {
            return match args.into_iter().chain(input).next() {
                Some(v) => self.apply_in(&c.body, c.lex.clone(), In::Own(v), want),
                None => Ok(Value::Fn(c.clone())),
            };
        };
        let mut given = c.lex.given.clone();
        for v in args {
            let k = given.iter().position(Option::is_none).expect("a parameter left");
            given[k] = Some(v);
        }
        if let Some(v) = input {
            let k = given.iter().rposition(Option::is_none).expect("a parameter left");
            given[k] = Some(v);
        }
        let lex = c.lex.giving(given);
        if lex.given.iter().any(Option::is_none) {
            return Ok(Value::Fn(Closure { body: c.body.clone(), lex }));
        }
        let set = match (on_set, lex.given.last()) {
            (true, Some(Some(v))) => v.clone(),
            _ => Value::List(Vec::new()),
        };
        deeper(|| a.name(), || self.within(lex, || self.result_of(call, set, &a.result)))
    }

    /// What `p` gives on `set`, a value of type `ty`.
    fn result_of(&self, p: &Pipe, set: Value, ty: &Ty) -> Result<Value, Error> {
        let v = match ty {
            Ty::Num => Value::Num(self.value(p, &set)),
            Ty::Text => Value::Text(self.text_of(p, &set)?),
            Ty::Tuple(_) | Ty::Fn(..) => self.tuple_value(p, &set)?,
            _ => step(p, set, self)?,
        };
        failed().map_or(Ok(v), Err)
    }

    /// The step `a` on the value `v` the step before gave, fed as the check decided.
    pub(crate) fn apply_step(&self, a: &std::sync::Arc<Apply>, v: Value) -> Result<Value, Error> {
        failed().map_or(Ok(()), Err)?;
        match a.takes_input {
            true => fed(a.feed.feed(), In::Own(v), |x| self.apply_whole(a, x.value())),
            false => self.apply_whole(a, v),
        }
    }

    fn apply_whole(&self, a: &std::sync::Arc<Apply>, v: Value) -> Result<Value, Error> {
        match &a.head {
            Head::Call { .. } => {
                let c = partial_closure(a, &self.lex.borrow());
                match a.takes_input {
                    true => self.apply_fn(&c, Vec::new(), Some(v), &a.result),
                    false => Ok(Value::Fn(c)),
                }
            }
            Head::Value(f, args) => {
                let c = self.closure_of(f)?;
                let vals = args.iter().map(|(q, t)| self.arg_value(q, t, &v)).collect::<Result<Vec<_>, _>>()?;
                let input = a.takes_input.then_some(v);
                deeper(|| super::ast::show(f), || self.apply_fn(&c, vals, input, &a.result))
            }
        }
    }

    /// The argument `q` for a parameter of type `t`, on `set`.
    fn arg_value(&self, q: &Pipe, t: &Ty, set: &Value) -> Result<Value, Error> {
        Ok(match t {
            Ty::Num => Value::Num(self.value(q, set)),
            Ty::Text => Value::Text(self.text_of(q, set)?),
            Ty::List(_) | Ty::Foreign(..) | Ty::Sum(_) | Ty::Rec(_) | Ty::Opt(_) | Ty::Var(_) => self.list_of(q, set),
            Ty::Tuple(_) => self.tuple_value(q, set)?,
            _ => Value::Fn(self.closure_of(q)?),
        })
    }

    /// `e` for the input `set`: a number or `INF`.
    pub(crate) fn value(&self, e: &Pipe, set: &Value) -> u64 {
        match e {
            Pipe::Num(n) => *n,
            Pipe::App(Fun::Op(o, _), args) => match (o, &args[..]) {
                (Operator::Arith(op), [x, y]) => super::builtins::arith(*op, self.value(x, set), self.value(y, set)),
                (Operator::Cmp(c @ (Cmp::Eq | Cmp::Ne)), [x, y]) => match (self.operand(x, set), self.operand(y, set)) {
                    (Value::Num(a), Value::Num(b)) => c.holds(a, b) as u64,
                    (a, b) => ((*c == Cmp::Eq) == a.same(&b)) as u64,
                },
                (Operator::Cmp(op), [x, y]) => op.holds(self.value(x, set), self.value(y, set)) as u64,
                (Operator::Not, [x]) => !self.holds(x, set) as u64,
                (Operator::And, xs) => xs.iter().all(|c| self.holds(c, set)) as u64,
                (Operator::Or, xs) => xs.iter().any(|c| self.holds(c, set)) as u64,
                _ => unreachable!("{o:?} applied to {} operands", args.len()),
            },
            Pipe::Var(Slot::Global(i)) => super::vars::get(*i),
            Pipe::Var(Slot::Param(i, _, cell)) => match cell.feed() == Feed::Opt && matches!(set, Value::None) {
                true => {
                    fail(&none(e));
                    0
                }
                false => self.apply_param(*i, In::Ref(set), &Ty::Num).map_or(0, |v| self.num(v, e)),
            },
            Pipe::Var(Slot::Local(n, Holds::Fn(t))) => match (set, t) {
                (Value::None, Ty::Fn(a, _)) if !a.is_opt() => {
                    fail(&none(e));
                    0
                }
                _ => self.apply_var(n, In::Ref(set), &Ty::Num).map_or(0, |v| self.num(v, e)),
            },
            Pipe::Var(Slot::Given(k)) => match self.given(*k) {
                Value::Num(n) => n,
                Value::Fn(c) => self.run_closure(&c, In::Ref(set), &Ty::Num).map_or(0, |v| self.num(v, e)),
                _ => 0,
            },
            Pipe::Var(Slot::Local(n, _)) => match self.lex.borrow().regs.borrow().get(n) {
                Some(Value::Num(v)) => *v,
                Some(Value::None) => {
                    fail(&none(e));
                    0
                }
                _ => {
                    fail(&unbound(n));
                    0
                }
            },
            Pipe::Seq(ps) => {
                let (e, steps) = ps.split_last().expect("a sequence that gives a number has a last step");
                match steps {
                    [Pipe::Var(Slot::Local(r, Holds::Value))] => self.value(e, &self.reg(r)),
                    steps => scoped(|| match run_seq(steps, set.clone(), self) {
                        Ok(v) => self.value(e, &v),
                        Err(err) => {
                            fail(&err);
                            0
                        }
                    }),
                }
            }
            e => match self.value_of(e, set) {
                Ok(v) => self.num(v, e),
                Err(err) => {
                    fail(&err);
                    0
                }
            },
        }
    }

    /// The value of the operand `e` of `==` or `!=` on `set`, none included.
    fn operand(&self, e: &Pipe, set: &Value) -> Value {
        match e {
            Pipe::Num(n) => Value::Num(*n),
            Pipe::App(Fun::Op(..), _) => Value::Num(self.value(e, set)),
            e => self.value_of(e, set).unwrap_or_else(|err| {
                fail(&err);
                Value::Num(0)
            }),
        }
    }

    /// The number `v` the expression `e` gave; none is an error.
    fn num(&self, v: Value, e: &Pipe) -> u64 {
        match v {
            Value::Num(n) => n,
            Value::None => {
                fail(&none(e));
                0
            }
            v => {
                fail(&Error(format!("internal error: {} gives {}, no number, which the check should have reported", super::ast::show_expr(e, 1), kind_of(&v))));
                0
            }
        }
    }

    /// What the expression `e`, a call or a position of a tuple, gives on `set`, fed as the
    /// check decided.
    fn value_of(&self, e: &Pipe, set: &Value) -> Steps {
        match e {
            Pipe::App(Fun::Builtin(b), args) => match super::flow::written_last_at(b, args) {
                None => apply(b, args, In::Ref(set), self),
                Some(k) => {
                    let input = self.list_of(&args[k], set);
                    failed().map_or(Ok(()), Err)?;
                    with_values(self, b, args, k, Some(set), In::Own(input), |vs, input| fed(args.cell.feed(), input, |x| call_on(b, args, vs, x, self)))?
                }
            },
            Pipe::App(Fun::Def(c), args) => match written_at(&c.def, args) {
                Some(k) => self.def_written(c, args, k, set),
                None => fed(args.cell.feed(), In::Ref(set), |x| self.def_whole(c, args, x.value())),
            },
            Pipe::Apply(a) => self.apply_step(a, set.clone()),
            Pipe::Index(..) => self.tuple_value(e, set),
            Pipe::Seq(ps) => scoped(|| run_seq(ps, set.clone(), self)),
            Pipe::Var(Slot::Local(n, Holds::Fn(_))) => self.apply_var(n, In::Ref(set), &Ty::Text),
            Pipe::Var(Slot::Given(k)) => match self.given(*k) {
                Value::Fn(c) => self.run_closure(&c, In::Ref(set), &Ty::Text),
                v => Ok(v),
            },
            e => scoped(|| step(e, set.clone(), self)),
        }
    }

    /// The call of the `def` `c` whose last parameter `args[k]` is written, after a step that
    /// gave `v`: it and the other arguments evaluated on `v`, the call made on its value.
    fn def_written(&self, c: &std::sync::Arc<super::defs::Call>, args: &Args, k: usize, v: &Value) -> Steps {
        let input = self.list_of(&args[k], v);
        failed().map_or(Ok(()), Err)?;
        let d = &c.def;
        let feed = args.cell.feed();
        if d.timed() && past(0.0) {
            skip(self);
            return Ok(skipped(feed, input, false));
        }
        let (own, lex) = read_here(self, &d.sig.params, &args[..k], args, v)?;
        // An `@inline` body has its arguments in place, so it is made again with those read here.
        let remade = (d.inline && lex.is_some()).then(|| c.with_args(&own).map(std::sync::Arc::new)).transpose().map_err(Error)?;
        let c = remade.as_ref().unwrap_or(c);
        self.within_given(lex, || fed(feed, In::Own(input), |x| self.def_whole(c, &own, x.value())))
    }

    /// `f` with the run's arguments given extended to `lex`'s, where there is one.
    fn within_given<R>(&self, lex: Option<Rc<Lex>>, f: impl FnOnce() -> R) -> R {
        match lex {
            Some(lex) => self.within(lex, f),
            None => f(),
        }
    }

    /// The call of the `def` `c` with `args` on the value `x` it is fed: its body in a run of
    /// its own, or in the caller's for an `@inline` one.
    fn def_whole(&self, c: &std::sync::Arc<super::defs::Call>, args: &Args, x: Value) -> Steps {
        let late = c.def.late().then(|| c.latest_def(&self.passes.defs));
        let d = late.unwrap_or(&c.def);
        if args.len() + 1 == d.params.len() && !d.step() && (d.inline || !d.params.last().is_some_and(|p| p.ty.is_element() || p.ty.is_list())) {
            let base = self.lex.borrow().given.len();
            let (input, given) = match x {
                Value::Num(n) => (Pipe::Num(n), None),
                Value::Text(t) => (Pipe::Text(t), None),
                v => (Pipe::Var(Slot::Given(base)), Some(v)),
            };
            let all: Args = args.iter().cloned().chain([input]).collect();
            all.cell.set_feed(Feed::Whole);
            if let Some(ds) = args.cell.dicts() {
                all.cell.set_dicts(ds.clone());
            }
            // An `@inline` body has its arguments in place, so it is made again with the last one.
            let remade = c.def.inline.then(|| c.with_args(&all).map(std::sync::Arc::new)).transpose().map_err(Error)?;
            let c = remade.as_ref().unwrap_or(c);
            let run = || self.def_whole(c, &all, Value::List(Vec::new()));
            return match given {
                Some(v) => {
                    let lex = {
                        let lex = self.lex.borrow();
                        let mut all = lex.given.clone();
                        all.push(Some(v));
                        lex.giving(all)
                    };
                    self.within(lex, run)
                }
                None => run(),
            };
        }
        if c.def.inline && (d.value.is_some() || d.gives().is_some()) {
            return self.inline_value(c, args, x);
        }
        if d.value.is_some() {
            let c = &c.latest(args, &self.passes.defs);
            let body = c.def.value.as_ref().expect("a function whose body gives a value");
            return deeper(|| c.def.name.clone(), || {
                Ok(match c.def.result() {
                    Ty::Text => Value::Text(self.in_call(c, args, &x, |run| run.text_of(body, &x))?),
                    Ty::Num => Value::Num(self.in_call(c, args, &x, |run| run.value(body, &x))),
                    _ => self.in_call(c, args, &x, |run| run.value_of(body, &x))?,
                })
            });
        }
        if d.gives().is_some() {
            let c = c.latest(args, &self.passes.defs);
            return deeper(|| c.def.name.clone(), || {
                let run = self.call_env(&c, args, &x);
                scoped(|| run.tuple_value(&c.body, &x))
            });
        }
        if let Some(body) = c.direct(args) {
            return match &**body {
                Pipe::Seq(ps) => ps.iter().try_fold(x, |s, p| step(p, s, self)),
                body => step(body, x, self),
            };
        }
        if c.def.inline {
            return deeper(|| c.def.name.clone(), || {
                let caller = self.lex.borrow().clone();
                let frame = Frame { call: c.clone(), args: args.clone(), caller: caller.clone() };
                let lex = Lex { regs: caller.regs.clone(), frame: Some(frame), given: caller.given.clone(), dicts: caller.dicts.clone() };
                let outer = self.lex.replace(Rc::new(lex));
                let out = match &*c.body {
                    Pipe::Seq(ps) => ps.iter().try_fold(x, |s, p| step(p, s, self)),
                    body => step(body, x, self),
                };
                self.lex.replace(outer);
                out
            });
        }
        let out = d.out;
        deeper(|| d.name.clone(), || {
            // Without arguments or input a call has no frame, and its body is the definition's.
            if args.is_empty() && d.input.is_none() && d.params.is_empty() && args.cell.dicts().is_none() {
                let run = self.run_env();
                return scoped(|| step(&d.body, x, &run)).map(|r| wrapped(out, r));
            }
            let c = c.latest(args, &self.passes.defs);
            let run = self.call_env(&c, args, &x);
            scoped(|| step(&c.body, x, &run)).map(|r| wrapped(out, r))
        })
    }

    /// The call of the `@inline` function `c` that gives a number, a text, a tuple or a function
    /// value with `args` on `x`, in this run: its parameters bound, then its body's value.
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
            let e = match last {
                Pipe::App(Fun::Builtin(b), a) if c.def.value.is_some() && b.name == "filter" => &a[0],
                e => e,
            };
            let value = c.def.value.is_some();
            match c.with_result(|t| (matches!(t, Ty::Num), matches!(t, Ty::Text), matches!(t, Ty::Opt(_)))) {
                (true, _, _) if value => Ok(Value::Num(self.value(e, &x))),
                (_, true, _) if value => Ok(Value::Text(self.text_of(e, &x)?)),
                (_, _, true) if value => self.value_of(e, &x),
                _ => self.tuple_value(e, &x),
            }
        };
        let out = match direct.is_some() {
            true => scoped(run),
            false => {
                let caller = self.lex.borrow().clone();
                let frame = Frame { call: c.clone(), args: args.clone(), caller: caller.clone() };
                let lex = Lex { regs: caller.regs.clone(), frame: Some(frame), given: caller.given.clone(), dicts: caller.dicts.clone() };
                let outer = self.lex.replace(Rc::new(lex));
                let out = scoped(run);
                self.lex.replace(outer);
                out
            }
        };
        failed().map_or(out, Err)
    }

    /// What the list step `p` gives on `set`; an empty list after an error, which the run
    /// then gives.
    pub(crate) fn list_of(&self, p: &Pipe, set: &Value) -> Value {
        match p {
            Pipe::Var(Slot::Local(r, Holds::Value)) => self.reg(r),
            Pipe::Seq(ps) if matches!(&ps[..], [Pipe::Var(Slot::Local(_, Holds::Value)), first] if is_first(first)) => match &ps[0] {
                Pipe::Var(Slot::Local(r, _)) => self.reg_main(r).unwrap_or(Value::None),
                _ => unreachable!(),
            },
            p if is_first(p) => set.elems().first().cloned().unwrap_or(Value::None),
            p => scoped(|| step(p, set.clone(), self)).unwrap_or_else(|e| {
                fail(&e);
                Value::List(Vec::new())
            }),
        }
    }

    /// The tuple or function value `p` gives on `set`, or the value of its position where `p`
    /// is `(index i t)`: a tuple, a tuple variable, a call of a function that gives one, or
    /// steps that end in one.
    pub(crate) fn tuple_value(&self, p: &Pipe, set: &Value) -> Result<Value, Error> {
        failed().map_or(Ok(()), Err)?;
        Ok(match p {
            Pipe::Tuple(ps) => {
                let mut err = None;
                let vs: Rc<[Value]> = ps.iter().map(|(q, t)| self.position(q, t, set).unwrap_or_else(|e| {
                    err.get_or_insert(e);
                    Value::None
                })).collect();
                match err {
                    Some(e) => return Err(e),
                    None => Value::Tuple(vs),
                }
            }
            Pipe::Var(Slot::Local(n, _)) => self.lex.borrow().regs.borrow().get(n).cloned().ok_or_else(|| unbound(n))?,
            Pipe::Var(Slot::Given(k)) => self.given(*k),
            Pipe::Apply(a) => self.apply_step(a, set.clone())?,
            Pipe::Index(t, i) => position_of(self.tuple_value(t, set)?, *i)?,
            Pipe::App(Fun::Def(c), args) if let Some(k) = written_at(&c.def, args) => self.def_written(c, args, k, set)?,
            Pipe::App(Fun::Def(c), args) if c.def.inline => fed(args.cell.feed(), In::Ref(set), |x| self.def_whole(c, args, x.value()))?,
            Pipe::App(Fun::Def(c), args) => {
                let c = c.latest(args, &self.passes.defs);
                if c.def.timed() && past(0.0) {
                    skip(self);
                    return self.tuple_value(args.last().expect("a @timed function that gives a tuple takes one"), set);
                }
                return deeper(|| c.def.name.clone(), || {
                    let run = self.call_env(&c, args, set);
                    scoped(|| run.tuple_value(&c.body, set))
                });
            }
            Pipe::Seq(ps) => scoped(|| run_seq(ps, set.clone(), self))?,
            Pipe::App(Fun::Builtin(_), _) => self.value_of(p, set)?,
            p => scoped(|| step(p, set.clone(), self))?,
        })
    }

    /// The tuple `p` gives on `set`.
    pub(crate) fn tuple(&self, p: &Pipe, set: &Value) -> Result<Rc<[Value]>, Error> {
        match self.tuple_value(p, set)? {
            Value::Tuple(vs) => Ok(vs),
            v => Err(Error(format!("internal error: {} gives {}, no tuple, which the check should have reported", super::ast::show(p), kind_of(&v)))),
        }
    }

    /// The position `q` of type `t` of a tuple, on `set`.
    fn position(&self, q: &Pipe, t: &Ty, set: &Value) -> Result<Value, Error> {
        Ok(match t {
            Ty::Num => Value::Num(self.value(q, set)),
            Ty::List(_) => self.list_of(q, set),
            Ty::Text => Value::Text(self.text_of(q, set)?),
            Ty::Fn(..) => Value::Fn(capture(&std::sync::Arc::new(q.clone()), &self.lex.borrow())),
            _ => self.tuple_value(q, set)?,
        })
    }

    /// The run of a call of `c` on `set`, with its own list variables and the call's arguments.
    fn call_env(&self, c: &std::sync::Arc<super::defs::Call>, args: &Args, set: &Value) -> Env<'a> {
        let run = self.run_env();
        if let Some(lex) = self.call_lex(c, args, set) {
            run.lex.replace(lex);
        }
        run
    }

    /// The list variables and frame of a call of `c` on `set`; `None` for one without
    /// arguments or input, whose body reads neither.
    fn call_lex(&self, c: &std::sync::Arc<super::defs::Call>, args: &Args, set: &Value) -> Option<Rc<Lex>> {
        let dicts = self.call_dicts(args);
        if args.is_empty() && c.def.input.is_none() && c.def.params.is_empty() {
            return dicts.map(|d| Rc::new(Lex { regs: Default::default(), frame: None, given: Vec::new(), dicts: Some(d) }));
        }
        let caller = self.lex.borrow().clone();
        let frame = Frame { call: c.clone(), args: args.clone(), caller: caller.clone() };
        let lex = Rc::new(Lex { regs: Default::default(), frame: Some(frame), given: Vec::new(), dicts });
        bind_args(c, args, &lex, set, self);
        Some(lex)
    }

    /// `f` in the run of a call of `c` on `set`, whose body gives a number or a text: a run of
    /// its own where the body runs steps; else this run with the call's variables, which is
    /// the same since an expression reads nothing else of a run.
    fn in_call<R>(&self, c: &std::sync::Arc<super::defs::Call>, args: &Args, set: &Value, f: impl FnOnce(&Env<'a>) -> R) -> R {
        if c.def.steps {
            let run = self.call_env(c, args, set);
            return scoped(|| f(&run));
        }
        match self.call_lex(c, args, set) {
            Some(lex) => self.within(lex, || f(self)),
            None => f(self),
        }
    }

    /// The dictionaries the call `args` passes, made in this run; none for a call of a function
    /// without constraints.
    #[inline]
    pub(crate) fn call_dicts(&self, args: &Args) -> Option<std::sync::Arc<[super::traits::Dict]>> {
        let srcs = args.cell.dicts()?;
        let lex = self.lex.borrow();
        Some(srcs.iter().map(|s| s.get(lex.dicts.as_deref())).collect())
    }

    /// `f` in a run of its own whose arguments given are `given` and whose dictionaries are
    /// `dicts`: the call of a method's `def`.
    pub(crate) fn in_method<R>(&self, given: Vec<Option<Value>>, dicts: std::sync::Arc<[super::traits::Dict]>, f: impl FnOnce() -> R) -> R {
        self.within(Rc::new(Lex { regs: Default::default(), frame: None, given, dicts: Some(dicts) }), f)
    }

    /// The run of a call without arguments.
    fn run_env(&self) -> Env<'a> {
        let lex = RefCell::new(Lex::new(None));
        Env { passes: self.passes, lex, states: self.states.clone() }
    }

    /// Whether `e` is not 0 for the input `set`.
    pub(crate) fn holds(&self, e: &Pipe, set: &Value) -> bool {
        self.value(e, set) != 0
    }
}

/// The error where the expression `e` gives none where a value is needed, which the check rules out.
pub(crate) fn none(e: &Pipe) -> Error {
    Error(format!("internal error: {} gives none where a value is needed, which the check should have reported", super::ast::show_expr(e, 7)))
}

/// Whether `p` is `(index 0)` on the previous step's output, or an `@inline` call that runs it (`main`),
/// fed its input as it is or as the list of it.
fn is_first(p: &Pipe) -> bool {
    let whole = |a: &Args| matches!(a.cell.feed(), Feed::Whole | Feed::Single | Feed::SingleOpt);
    match p {
        Pipe::App(Fun::Builtin(b), a) => b.name == "index" && matches!(&a[..], [Pipe::Num(0)]) && whole(a),
        Pipe::App(Fun::Def(c), a) => whole(a) && c.direct(a).is_some_and(|d| is_first(d)),
        _ => false,
    }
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

pub(crate) fn past(secs: f64) -> bool {
    let at = super::vars::get(super::vars::DEADLINE);
    at != super::vars::INF && super::vars::epoch_ns().saturating_add((secs * 1e9) as u64) >= at.saturating_mul(1_000_000)
}

/// `f` as a scope (a sequence, `scope` or a pipeline run): an assignment inside it ends
/// with it.
pub(crate) fn scoped<R>(f: impl FnOnce() -> R) -> R {
    super::vars::in_scope(f)
}

thread_local! {
    /// The first error of the run under way that a nested run could not return.
    static FAILED: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
    /// The steps skipped past the time limit since the program started.
    static SKIPS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// A step skipped past the time limit: counted (`skips`), and passed on to the host.
pub fn skip(env: &Env) {
    SKIPS.with(|s| s.set(s.get() + 1));
    host::skipped(env);
}

/// The steps skipped past the time limit since the program started.
pub fn skips() -> u64 {
    SKIPS.with(|s| s.get())
}

/// The error of a read of the local `n` before it is bound, which the check rules out.
fn unbound(n: &str) -> Error {
    Error(format!("internal error: {n} is read before it is bound, which the check should have reported"))
}

/// Records `e` as the run's error: every later step and `run` give it.
pub(crate) fn fail(e: &Error) {
    FAILED.with(|f| {
        f.borrow_mut().get_or_insert_with(|| e.to_string());
    });
}

/// The error recorded by `fail` in the run under way.
pub(crate) fn failed() -> Option<Error> {
    FAILED.with(|f| f.borrow().clone()).map(Error)
}

/// Forgets the error `fail` recorded and the steps skipped, for a program that starts.
pub(crate) fn clear_failed() {
    FAILED.with(|f| f.borrow_mut().take());
    SKIPS.with(|s| s.set(0));
}

/// What the pipeline `p` gives for `v`, as a scope of the program under way.
pub fn run(p: &Pipe, v: Value, env: &Env) -> Result<Value, Error> {
    scoped(|| step(p, v, env)).and_then(|out| failed().map_or(Ok(out), Err))
}

/// The deepest nesting of calls (of `def`s, function values and the functions a pass runs) a
/// program may reach; past it the run ends with an error. Programs nest calls about as deep as
/// the terms they rebuild (128 at most over the deep, Tigress and LLVM data).
pub const MAX_DEPTH: u32 = 2000;

/// The stack a call needs left, else it continues on a new one of `STACK_SEGMENT` bytes: more
/// than the work between two nested calls takes (an egglog run, a pass), which ran on 1 MB
/// stacks (a Windows main thread) before.
const RED_ZONE: usize = 1 << 20;
const STACK_SEGMENT: usize = 8 << 20;

thread_local! {
    static DEPTH: Cell<u32> = const { Cell::new(0) };
}

/// `f` one call deeper, the call one of `name`; past `MAX_DEPTH` the error that ends the run.
pub(crate) fn deeper<R>(name: impl FnOnce() -> String, f: impl FnOnce() -> Result<R, Error>) -> Result<R, Error> {
    struct Up;
    impl Drop for Up {
        fn drop(&mut self) {
            DEPTH.with(|d| d.set(d.get() - 1));
        }
    }
    if DEPTH.with(|d| d.replace(d.get() + 1)) >= MAX_DEPTH {
        DEPTH.with(|d| d.set(d.get() - 1));
        return Err(Error(format!("recursion deeper than {MAX_DEPTH} calls in {}", name())));
    }
    let _up = Up;
    stacker::maybe_grow(RED_ZONE, STACK_SEGMENT, f)
}

/// Whether `p` calls a `@timed` function (a built-in or `def`), which past the time
/// limit is skipped and gives its input.
#[cfg(test)]
pub(crate) fn timed(p: &Pipe) -> bool {
    match p {
        Pipe::App(Fun::Builtin(b), _) => b.timed,
        Pipe::App(Fun::Def(c), _) => c.def.timed(),
        _ => false,
    }
}

/// What a step of a sequence passes on.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum StepKind {
    /// A value a step gives.
    List,
    /// A number or a text.
    Value,
    /// Nothing of its own: the value it is given (`print`, assignments).
    Nothing,
    /// A parameter: the number or text argument, or the function argument run as a step.
    Param,
}

pub(crate) fn step_kind(p: &Pipe) -> StepKind {
    match p {
        Pipe::Bind(..) | Pipe::Unpack(..) => StepKind::Nothing,
        Pipe::App(Fun::Builtin(b), _) if b.sig.gives_nothing() => StepKind::Nothing,
        Pipe::App(Fun::Def(c), _) if c.def.sig.gives_nothing() => StepKind::Nothing,
        Pipe::Var(Slot::Param(..)) => StepKind::Param,
        Pipe::Apply(a) => match a.gives() {
            Ty::Num | Ty::Text | Ty::Fn(..) | Ty::Tuple(_) => StepKind::Value,
            _ => StepKind::List,
        },
        Pipe::Seq(ps) => match ps.iter().rev().map(step_kind).find(|k| *k != StepKind::Nothing) {
            Some(StepKind::Value) => StepKind::Value,
            Some(_) => StepKind::List,
            None => StepKind::Nothing,
        },
        p if super::flow::is_expr(p) || matches!(p, Pipe::Index(..)) || super::ast::value_ty(p).is_some() => StepKind::Value,
        _ => StepKind::List,
    }
}

/// The steps `ps` in turn, each on the value the one before gives.
pub(crate) fn run_seq(ps: &[Pipe], v: Value, env: &Env) -> Result<Value, Error> {
    ps.iter().try_fold(v, |v, p| step(p, v, env))
}

/// The pipeline argument `p` applied to `v`.
pub(crate) fn apply_arg(p: &Pipe, v: Value, env: &Env) -> Result<Value, Error> {
    step(p, v, env)
}

/// The step `p` on the value `v` the step before gave: a function fed `v` as the check
/// decided, a value written, or `v` passed on by a step that gives nothing.
pub(crate) fn step(p: &Pipe, v: Value, env: &Env) -> Result<Value, Error> {
    // Every element equals the input, so stopping anywhere keeps the result right.
    if let Some(e) = failed() {
        return Err(e);
    }
    match p {
        Pipe::App(Fun::Builtin(b), args) => builtin_step(b, args, v, env),
        Pipe::App(Fun::Def(c), args) if c.def.sig.gives_nothing() => {
            if c.def.late().then(|| c.latest_def(&env.passes.defs)).unwrap_or(&c.def).timed() && past(0.0) {
                skip(env);
                return Ok(v);
            }
            let kept = v.clone();
            match written_at(&c.def, args) {
                Some(k) => env.def_written(c, args, k, &v)?,
                None => env.def_whole(c, args, v)?,
            };
            Ok(kept)
        }
        Pipe::App(Fun::Def(c), args) => {
            if let Some(k) = written_at(&c.def, args) {
                return env.def_written(c, args, k, &v);
            }
            let late = c.def.late().then(|| c.latest_def(&env.passes.defs));
            let d = late.unwrap_or(&c.def);
            let feed = args.cell.feed();
            if d.timed() && past(0.0) {
                skip(env);
                return match d.inline {
                    true => fed(feed, In::Own(v), |x| Ok(skipped(first_feed(&c.own), x.value(), false))),
                    false => Ok(skipped(feed, v, false)),
                };
            }
            fed(feed, In::Own(v), |x| env.def_whole(c, args, x.value()))
        }
        Pipe::App(Fun::Op(..), _) => {
            let n = env.value(p, &v);
            failed().map_or(Ok(Value::Num(n)), Err)
        }
        Pipe::Seq(ps) => scoped(|| run_seq(ps, v, env)),
        Pipe::Var(Slot::Param(i, _, cell)) => {
            let ty = env.lex.borrow().frame.as_ref().map(|f| f.call.def.params[*i].ty.clone());
            let want = match ty {
                Some(t @ Ty::Fn(..)) => t.params_of().1.clone(),
                Some(t) => return env.value_arg(*i, t, &v),
                None => Ty::Any,
            };
            fed(cell.feed(), In::Own(v), |x| env.apply_param(*i, x, &want))
        }
        Pipe::Var(Slot::Local(n, Holds::Fn(t))) if t.reads_input() => match (&v, t) {
            (Value::None, Ty::Fn(a, _)) if !a.is_opt() => Ok(Value::None),
            _ => env.apply_var(n, In::Own(v), t.params_of().1),
        },
        Pipe::Var(Slot::Local(_, Holds::Fn(_))) => env.tuple_value(p, &v),
        Pipe::Var(Slot::Local(r, Holds::Value)) => Ok(env.reg(r)),
        Pipe::Var(Slot::Global(i)) => Ok(super::vars::value(*i)),
        Pipe::Var(Slot::Given(k)) => match env.given(*k) {
            Value::Fn(c) => env.run_closure(&c, In::Own(v), &Ty::Any),
            x => Ok(x),
        },
        Pipe::Apply(a) => env.apply_step(a, v),
        Pipe::Choice(c) => match c.pick().map(|k| c.reading(k)) {
            Some(Ok(q)) => step(q, v, env),
            _ => Err(Error("internal error: a reading the check did not pick".into())),
        },
        Pipe::Index(q, i) if super::ast::is_input(q) => position_of(v, *i),
        Pipe::Index(..) => env.tuple_value(p, &v),
        Pipe::Tuple(_) => env.tuple_value(p, &v),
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
        Pipe::Bind(x, e) => {
            match x {
                Slot::Global(i) => {
                    let val = scoped(|| step(e, v.clone(), env))?;
                    super::vars::bind(*i, val)
                }
                Slot::Local(r, held) => {
                    let val = match held {
                        Holds::Value => scoped(|| step(e, v.clone(), env))?,
                        Holds::Fn(t) if !t.reads_input() || matches!(**e, Pipe::Index(..)) => scoped(|| step(e, v.clone(), env))?,
                        Holds::Fn(_) => Value::Fn(capture(e, &env.lex.borrow())),
                    };
                    env.lex.borrow().regs.borrow_mut().insert(r.clone(), val);
                }
                Slot::Param(..) | Slot::Given(_) => unreachable!("a parameter is not assigned"),
            }
            failed().map_or(Ok(v), Err)
        }
        Pipe::Num(n) => Ok(Value::Num(*n)),
        Pipe::Text(t) => Ok(Value::Text(t.clone())),
        Pipe::Name(_) => Ok(v),
        Pipe::FnValue(_) => Ok(Value::Fn(env.closure_of(p)?)),
    }
}

/// The step of the built-in `b` with `args` on `v`: a function without a result run for what
/// it does, `v` passing on; else `b` fed its last parameter (`v`, or the one written in `args`).
fn builtin_step(b: &Builtin, args: &Args, v: Value, env: &Env) -> Steps {
    if b.sig.gives_nothing() {
        call(b, args, In::Ref(&v), env)?;
        return Ok(v);
    }
    let written = super::flow::written_last_at(b, args);
    let (input, at) = match written {
        Some(k) => (env.list_of(&args[k], &v), Some((k, v))),
        None => (v, None),
    };
    let feed = args.cell.feed();
    if b.timed && past(0.0) {
        skip(env);
        let wraps = b.sig.last.as_ref().is_some_and(|i| !i.ty.is_list()) && b.sig.result.is_list();
        return Ok(skipped(feed, input, wraps));
    }
    let out = match at {
        Some((k, v)) => with_values(env, b, args, k, Some(&v), In::Own(input), |vs, input| fed(feed, input, |x| call_on(b, args, vs, x, env)))??,
        None => fed(feed, In::Own(input), |x| call(b, args, x, env))?,
    };
    failed().map_or(Ok(out), Err)
}

/// Position `i` of the tuple `v`.
fn position_of(v: Value, i: usize) -> Result<Value, Error> {
    match v {
        Value::Tuple(vs) if i < vs.len() => Ok(vs[i].clone()),
        v => Err(Error(format!("internal error: position {i} of {}, which the check should have reported", kind_of(&v)))),
    }
}

/// The position of the last parameter written in the arguments `args` of a call of `d`; a
/// function there is an argument the body applies.
fn written_at(d: &super::defs::Def, args: &Args) -> Option<usize> {
    let k = d.sig.params.len();
    (d.sig.last.as_ref().is_some_and(|i| !matches!(i.ty, Ty::Fn(..))) && args.len() > k).then_some(k)
}

/// The arguments `args` (for `params`) of a call of a `def` (`all`, whose cell they keep) with
/// each value argument evaluated on `v`, the value the arguments read: a number or text written
/// in its place, another value given (`Slot::Given`) by the run's variables returned; `None`
/// where every one is a value already.
fn evaluated(env: &Env, params: &[super::types::Param], args: &[Pipe], all: &Args, v: &Value) -> Result<Option<(Args, Option<Rc<Lex>>)>, Error> {
    let ty = |i: usize| params.get(i).or_else(|| params.last().filter(|p| p.rep == super::types::Rep::Many)).map(|p| &p.ty).filter(|t| !matches!(t, Ty::Fn(..) | Ty::Any));
    let done = |a: &Pipe| matches!(a, Pipe::Num(_) | Pipe::Text(_) | Pipe::Var(Slot::Given(_)));
    if args.iter().enumerate().all(|(i, a)| done(a) || ty(i).is_none()) {
        return Ok(None);
    }
    let base = env.lex.borrow().given.len();
    let mut given = Vec::new();
    let mut out = Vec::with_capacity(args.len());
    for (i, a) in args.iter().enumerate() {
        out.push(match ty(i) {
            Some(t) if !done(a) => match wrapped(all.cell.wrap(i), env.arg_value(a, t, v)?) {
                Value::Num(n) => Pipe::Num(n),
                Value::Text(t) => Pipe::Text(t),
                v => {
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
    Ok(Some((Args::with_cell(out, all.cell), lex)))
}

/// `evaluated`, the arguments as they are where none needs it.
fn read_here(env: &Env, params: &[super::types::Param], args: &[Pipe], all: &Args, v: &Value) -> Result<(Args, Option<Rc<Lex>>), Error> {
    Ok(evaluated(env, params, args, all, v)?.unwrap_or_else(|| (Args::with_cell(args.to_vec(), all.cell), None)))
}

/// The closure of `body` written in the run `lex`: the values of the local variables it reads
/// now, and the call's arguments where it reads parameters (the caller only for those that
/// are not numbers), so it holds no table it may be stored in.
fn capture(body: &std::sync::Arc<Pipe>, lex: &Lex) -> Closure {
    let (mut names, mut params) = (Vec::new(), Vec::new());
    reads(body, &mut names, &mut params);
    let regs: HashMap<String, Value> = {
        let all = lex.regs.borrow();
        names.into_iter().filter_map(|n| all.get(&n).cloned().map(|v| (n, v))).collect()
    };
    let frame = lex.frame.as_ref().filter(|_| !params.is_empty()).cloned();
    let given = match &**body {
        Pipe::Apply(a) if matches!(a.head, Head::Call { .. }) => vec![None; a.holes.len()],
        _ => lex.given.clone(),
    };
    let lex = Lex { regs: Rc::new(RefCell::new(regs)), frame, given, dicts: lex.dicts.clone() };
    Closure { body: body.clone(), lex: Rc::new(lex) }
}

/// The function value of the call `a` with its parameters left, written in the run `lex`:
/// none of them given yet.
pub(crate) fn partial_closure(a: &std::sync::Arc<Apply>, lex: &Lex) -> Closure {
    capture(&std::sync::Arc::new(Pipe::Apply(a.clone())), lex)
}

/// The names `p` may read as variables, and the parameters it reads, by position; inside the
/// body of an `@inline` call too, which shares the run.
pub(crate) fn reads(p: &Pipe, names: &mut Vec<String>, params: &mut Vec<usize>) {
    let mut all = |ps: &[Pipe]| ps.iter().for_each(|q| reads(q, names, params));
    match p {
        Pipe::Name(n) | Pipe::Var(Slot::Local(n, _)) => names.push(n.clone()),
        Pipe::Var(Slot::Param(i, _, _)) => params.push(*i),
        Pipe::App(f, ps) => {
            all(ps);
            if let Fun::Def(c) = f
                && c.def.inline
            {
                // The body's parameters are the call's own.
                reads(&c.body, names, &mut Vec::new());
            }
        }
        Pipe::Seq(ps) => all(ps),
        Pipe::Bind(_, q) | Pipe::Index(q, _) | Pipe::Unpack(_, q) => reads(q, names, params),
        Pipe::Tuple(ps) => ps.iter().for_each(|(q, _)| reads(q, names, params)),
        Pipe::Apply(a) => match &a.head {
            Head::Call { call, .. } => reads(call, names, params),
            Head::Value(f, args) => {
                reads(f, names, params);
                args.iter().for_each(|(q, _)| reads(q, names, params));
            }
        },
        Pipe::Choice(c) => c.readings.iter().flatten().for_each(|q| reads(q, names, params)),
        Pipe::Num(_) | Pipe::Text(_) | Pipe::Var(Slot::Global(_) | Slot::Given(_)) | Pipe::FnValue(_) => {}
    }
}

/// The built-in function `b` applied to `args` and `input`, fed as the check decided.
#[inline]
fn apply(b: &Builtin, args: &Args, input: In, env: &Env) -> Result<Value, Error> {
    fed(args.cell.feed(), input, |x| call(b, args, x, env))
}

/// The built-in function `b` applied to `args` and the value `input` it takes, its value
/// arguments evaluated first.
#[inline]
fn call(b: &Builtin, args: &Args, input: In, env: &Env) -> Result<Value, Error> {
    with_values(env, b, args, args.len(), None, input, |vs, input| call_on(b, args, vs, input, env))?
}

#[inline]
fn call_on(b: &Builtin, args: &Args, vals: &[Value], input: In, env: &Env) -> Result<Value, Error> {
    match &b.imp {
        Impl::Native(f) if b.constrained => {
            let ds = env.call_dicts(args).expect("the dictionaries of a call the check wrote");
            env.with_state(Rc::new(super::traits::WhereDicts(ds)), || f(args, vals, input, env))
        }
        Impl::Native(f) => f(args, vals, input, env),
        Impl::Method(m) => env.call_dicts(args).expect("the dictionary of a method's call")[0].run(*m, args, vals, input, env),
        Impl::Case(c) => c.run(args, input, env),
        Impl::Operator(_) => unreachable!("{} is evaluated by Env::value", b.name),
        Impl::Missing => unreachable!("{} is not implemented", b.name),
    }
}

/// `f` on the values of the arguments `args[..n]` of a call of `b`, each made the value its
/// parameter takes, up to the last it evaluates (`Builtin::is_value`), none in the places of
/// the others; and on `input`. The arguments read `x`, else the value the call's input gives
/// them (`args_input`).
#[inline]
pub(crate) fn with_values<'i, R>(env: &Env, b: &Builtin, args: &Args, n: usize, x: Option<&Value>, input: In<'i>, f: impl FnOnce(&[Value], In<'i>) -> R) -> Result<R, Error> {
    match b.values_end(n) {
        0 => Ok(f(&[], input)),
        m => match Kept::of(env, b, args, m) {
            Some(k) => k.with(env, b, args, m, x, input, f),
            None => values_of(env, b, args, m, x, None, input, f),
        },
    }
}

/// `with_values` for all the arguments of the call `args` of `b`, with the values `kept`
/// keeps for it (`Kept::new`).
pub(crate) fn with_kept_values<'i, R>(env: &Env, b: &Builtin, args: &Args, kept: &Kept, x: Option<&Value>, input: In<'i>, f: impl FnOnce(&[Value], In<'i>) -> R) -> Result<R, Error> {
    match b.values_end(args.len()) {
        0 => Ok(f(&[], input)),
        m => kept.with(env, b, args, m, x, input, f),
    }
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn values_of<'i, R>(env: &Env, b: &Builtin, args: &Args, m: usize, x: Option<&Value>, kept: Option<&Kept>, input: In<'i>, f: impl FnOnce(&[Value], In<'i>) -> R) -> Result<R, Error> {
    match m {
        ..=4 => values_in::<4, R>(env, b, args, m, x, kept, input, f),
        m => more_values(env, b, args, m, x, kept, input, f),
    }
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn more_values<'i, R>(env: &Env, b: &Builtin, args: &Args, m: usize, x: Option<&Value>, kept: Option<&Kept>, input: In<'i>, f: impl FnOnce(&[Value], In<'i>) -> R) -> Result<R, Error> {
    match m {
        ..=8 => values_in::<8, R>(env, b, args, m, x, kept, input, f),
        ..=16 => values_in::<16, R>(env, b, args, m, x, kept, input, f),
        ..=24 => values_in::<24, R>(env, b, args, m, x, kept, input, f),
        _ => {
            let mut vs = vec![Value::None; m];
            fill(env, b, args, x, kept, &input, &mut vs)?;
            Ok(f(&vs, input))
        }
    }
}

/// `with_values` with room for `N` values on the stack.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn values_in<'i, const N: usize, R>(env: &Env, b: &Builtin, args: &Args, m: usize, x: Option<&Value>, kept: Option<&Kept>, input: In<'i>, f: impl FnOnce(&[Value], In<'i>) -> R) -> Result<R, Error> {
    let mut vs: [Value; N] = std::array::from_fn(|_| Value::None);
    fill(env, b, args, x, kept, &input, &mut vs[..m])?;
    Ok(f(&vs[..m], input))
}

/// Evaluates into `vs` the arguments of `args` in its places that `b` evaluates, on `x` or
/// else on what `input` gives them; those `kept` keeps for the values the global variables
/// have now are taken from it, and it keeps those it may.
fn fill(env: &Env, b: &Builtin, args: &Args, x: Option<&Value>, kept: Option<&Kept>, input: &In, vs: &mut [Value]) -> Result<(), Error> {
    let x = match x {
        Some(x) => std::borrow::Cow::Borrowed(x),
        None => args_input(args, input.get()),
    };
    for (i, (v, a)) in vs.iter_mut().zip(args.iter()).enumerate() {
        if !b.is_value(i) {
            continue;
        }
        let keep = kept.filter(|k| k.reusable >> i.min(31) & 1 != 0);
        if let Some(got) = keep.and_then(|k| k.get(i)) {
            *v = got;
            continue;
        }
        let at = super::vars::version();
        let got = match a {
            Pipe::Var(Slot::Global(g)) => super::vars::value(*g),
            a => env.arg_value(a, &b.sig.param(i).expect("a parameter").ty, &x)?,
        };
        *v = wrapped(args.cell.wrap(i), got);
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
    calls: host::FastMap<*const Pipe, (Args, Rc<Kept>)>,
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
    /// outside one, in a run it starts, or where every argument is quick to evaluate.
    fn of(env: &Env, b: &Builtin, args: &Args, m: usize) -> Option<Rc<Kept>> {
        let quick = |a: &Pipe| matches!(a, Pipe::Num(_) | Pipe::Text(_) | Pipe::Var(_));
        if args.iter().take(m).enumerate().all(|(i, a)| !b.is_value(i) || quick(a)) {
            return None;
        }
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
    fn with<'i, R>(&self, env: &Env, b: &Builtin, args: &Args, m: usize, x: Option<&Value>, input: In<'i>, f: impl FnOnce(&[Value], In<'i>) -> R) -> Result<R, Error> {
        if !self.all {
            return values_of(env, b, args, m, x, Some(self), input, f);
        }
        let at = super::vars::version();
        let hit = match &*self.every.borrow() {
            Some((v, vs)) if *v == at && vs.len() == m => Some(vs.clone()),
            _ => None,
        };
        if let Some(vs) = hit {
            return Ok(f(&vs, input));
        }
        let mut vs = vec![Value::None; m];
        fill(env, b, args, x, None, &input, &mut vs)?;
        let vs: Rc<[Value]> = vs.into();
        *self.every.borrow_mut() = Some((at, vs.clone()));
        Ok(f(&vs, input))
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

/// The value the arguments of a call read: the value the step gave, where the call is made
/// the list of it (`Feed::Single`), else the one the call takes.
fn args_input<'v>(args: &Args, x: &'v Value) -> std::borrow::Cow<'v, Value> {
    match args.cell.feed() {
        Feed::Single | Feed::SingleOpt => std::borrow::Cow::Owned(x.elems().first().cloned().unwrap_or(Value::None)),
        _ => std::borrow::Cow::Borrowed(x),
    }
}

/// Binds in the run `lex` of the call `c` its value parameters to the values their arguments
/// give on `set` in the caller's run `env`, and its input parameter to `set` (a last value
/// parameter not written too).
fn bind_args(c: &super::defs::Call, args: &Args, lex: &Lex, set: &Value, env: &Env) {
    let given = args_input(args, set);
    let values: Vec<(String, Value)> = c.def.params.iter().zip(args.iter()).enumerate().filter(|(_, (p, _))| !matches!(p.ty, Ty::Fn(..))).map(|(i, (p, a))| {
        let v = env.arg_value(a, &p.ty, &given).unwrap_or_else(|e| {
            fail(&e);
            Value::None
        });
        (p.name.clone(), wrapped(args.cell.wrap(i), v))
    }).collect();
    let mut regs = lex.regs.borrow_mut();
    regs.extend(values);
    if let Some(g) = &c.def.input {
        regs.insert(g.clone(), set.clone());
    }
    if let Some(p) = c.def.params.get(args.len()).filter(|p| args.len() + 1 == c.def.params.len() && !c.def.step() && !matches!(p.ty, Ty::Fn(..))) {
        regs.insert(p.name.clone(), set.clone());
    }
}
