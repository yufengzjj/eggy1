//! Runs an `ast::Pipe`. Every step maps a group (an ordered set of foreign values, the first
//! one first) to another; an expression gives a number for a group. A built-in function runs
//! through its entry of `builtins::BUILTINS`, whose shape (`builtins::Impl`) says how the input
//! is fed to it: on each element, replaced by its result, or the group whole.

use super::ast::{Apply, Fun, Head, Holds, Pipe, Slot};
use super::builtins::{Builtin, Impl, Operator};
use super::error::Error;
use super::host;
use super::program::Compiled;
use super::types::Ty;
use super::value::Obj;
use super::vars::INF;
use std::any::{Any, TypeId};
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;

pub(crate) type Steps = Result<Vec<Obj>, Error>;

/// What the passes of one run share.
pub struct Env<'a> {
    pub(crate) passes: &'a Compiled,
    pub(crate) w: u32,
    pub(crate) signed: Option<bool>,
    pub(crate) trace: bool,
    /// The run's group variables and arguments; those of the call where a pipeline argument
    /// is written while it runs.
    pub(crate) lex: RefCell<Rc<Lex>>,
    /// The libraries' states (`with_state`), innermost last; shared by the runs it starts.
    states: Rc<RefCell<Vec<(TypeId, Rc<dyn Any>)>>>,
}

/// What a term of the language gives: a number, a group, a text, a function value, a foreign
/// value, or a tuple of those.
#[derive(Clone)]
pub enum Value {
    Num(u64),
    Group(Vec<Obj>),
    Text(String),
    Fn(Closure),
    Tuple(Rc<[Value]>),
    Foreign(Obj),
}

impl Value {
    fn group(self) -> Vec<Obj> {
        match self {
            Value::Group(g) => g,
            _ => unreachable!("a value that is not a group where a group is wanted"),
        }
    }

    fn num(self) -> u64 {
        match self {
            Value::Num(n) => n,
            _ => unreachable!("a value that is not a number where a number is wanted"),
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

/// The input a function is applied to: the group a step takes, or the one an expression reads.
pub(crate) enum In<'s> {
    Own(Vec<Obj>),
    Ref(&'s [Obj]),
}

impl In<'_> {
    pub(crate) fn slice(&self) -> &[Obj] {
        match self {
            In::Own(v) => v,
            In::Ref(s) => s,
        }
    }

    pub(crate) fn vec(self) -> Vec<Obj> {
        match self {
            In::Own(v) => v,
            In::Ref(s) => s.to_vec(),
        }
    }
}

/// What a function value or pipeline argument takes along from the run where it is written
/// (a closure): the run's variables and the arguments of the call that run is.
pub(crate) struct Lex {
    /// The group variables (`R = p`) and function variables (`f = size`); shared
    /// with the caller in the call of an `@inline` function, as `notes` is.
    pub(crate) regs: Rc<RefCell<HashMap<String, Value>>>,
    pub(crate) frame: Option<Frame>,
    /// The arguments a function value was given, by the position of its parameter among those
    /// left (`Slot::Given`); `None` for one not given yet.
    pub(crate) given: Vec<Option<Value>>,
}

impl Lex {
    pub(crate) fn new(frame: Option<Frame>) -> Rc<Lex> {
        Rc::new(Lex { regs: Default::default(), frame, given: Vec::new() })
    }

    /// This run with `given` as the arguments of the function value it calls.
    pub(crate) fn giving(&self, given: Vec<Option<Value>>) -> Rc<Lex> {
        Rc::new(Lex { regs: self.regs.clone(), frame: self.frame.clone(), given })
    }
}

/// The arguments of a call of a function with parameters.
#[derive(Clone)]
pub(crate) struct Frame {
    pub(crate) call: std::sync::Arc<super::defs::Call>,
    pub(crate) args: std::sync::Arc<[Pipe]>,
    /// The run where the call is written, which its pipeline arguments run with.
    pub(crate) caller: Rc<Lex>,
    /// By parameter position, the values of the number and text arguments; empty without any.
    pub(crate) values: Vec<Value>,
}

impl<'a> Env<'a> {
    pub(crate) fn with(passes: &'a Compiled, w: u32, signed: Option<bool>, trace: bool) -> Env<'a> {
        let lex = RefCell::new(Lex::new(None));
        Env { passes, w, signed, trace, lex, states: Default::default() }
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

    /// The text `p` gives on `set`: a string literal, a text variable or parameter, a function
    /// that gives a text on its input written or on the first element of `set`, or steps that
    /// end in one.
    pub(crate) fn text_of(&self, p: &Pipe, set: &[Obj]) -> Result<String, Error> {
        match p {
            Pipe::Text(t) => Ok(t.clone()),
            Pipe::Var(Slot::Local(n, Holds::Text)) => match self.lex.borrow().regs.borrow().get(n) {
                Some(Value::Text(t)) => Ok(t.clone()),
                _ => Err(unbound(n)),
            },
            Pipe::Var(Slot::Local(n, Holds::Fn(_))) => match self.apply_var(n, In::Ref(set), &Ty::Text)? {
                Value::Text(t) => Ok(t),
                _ => Ok(String::new()),
            },
            Pipe::Seq(ps) => match scoped(|| run_seq(ps, Value::Group(set.to_vec()), self))? {
                Value::Text(t) => Ok(t),
                _ => Ok(String::new()),
            },
            Pipe::App(Fun::Def(c), args) => {
                let c = &c.latest(args, &self.passes.defs);
                let input = args.get(c.def.params.len()).map(|p| self.group_of(p, set));
                let set = input.as_deref().unwrap_or(set);
                deeper(|| c.def.name.clone(), || self.in_call(c, args, set, |run| run.text_of(c.def.value.as_ref().expect("a function whose body gives a text"), set)))
            }
            Pipe::Var(Slot::Param(i, _)) => match self.lex.borrow().frame.as_ref().map(|f| &f.values[*i]) {
                Some(Value::Text(t)) => Ok(t.clone()),
                _ => unreachable!("a text parameter outside the body of its function"),
            },
            Pipe::Var(Slot::Given(k)) => match self.given(*k) {
                Value::Text(t) => Ok(t),
                _ => Ok(String::new()),
            },
            Pipe::Apply(a) => match self.apply_step(a, Value::Group(set.to_vec()))? {
                Value::Text(t) => Ok(t),
                _ => Ok(String::new()),
            },
            Pipe::Index(..) => match self.tuple_value(p, set)? {
                Value::Text(t) => Ok(t),
                _ => Ok(String::new()),
            },
            Pipe::App(Fun::Builtin(b), args) => {
                let v = match b.input_at(args) {
                    None => apply(b, args, In::Ref(set), self),
                    Some(k) => {
                        let input = self.group_of(&args[k], set);
                        failed().map_or(Ok(()), Err)?;
                        apply(b, &args[..k], In::Own(input), self)
                    }
                };
                match v? {
                    Value::Text(t) => Ok(t),
                    _ => unreachable!("{} gives no text", b.name),
                }
            }
            p => unreachable!("{p:?} gives no text"),
        }
    }

    pub(crate) fn reg(&self, r: &str) -> Vec<Obj> {
        match self.lex.borrow().regs.borrow().get(r) {
            Some(Value::Group(g)) => g.clone(),
            _ => {
                fail(&unbound(r));
                Vec::new()
            }
        }
    }

    pub(crate) fn reg_main(&self, r: &str) -> Option<Obj> {
        match self.lex.borrow().regs.borrow().get(r) {
            Some(Value::Group(g)) => g.first().cloned(),
            _ => {
                fail(&unbound(r));
                None
            }
        }
    }

    /// The function `f` written in the run `lex` applied to `input`: a number or a text where
    /// `want` is one, else candidates. Every function value and pipeline argument is applied
    /// through it.
    fn apply_in(&self, f: &Pipe, lex: Rc<Lex>, input: In, want: &Ty) -> Result<Value, Error> {
        deeper(|| super::ast::show(f), || {
            let outer = self.lex.replace(lex);
            let out = match want {
                Ty::Num => Ok(Value::Num(self.value(f, input.slice()))),
                Ty::Text => self.text_of(f, input.slice()).map(Value::Text),
                _ => go(f, input.vec(), self).map(Value::Group),
            };
            self.lex.replace(outer);
            out
        })
    }

    /// The argument of parameter `i` of the call whose body runs, applied to `input` in the
    /// run where the call is written.
    fn apply_param(&self, i: usize, input: In, want: &Ty) -> Result<Value, Error> {
        let (call, caller) = {
            let lex = self.lex.borrow();
            let f = lex.frame.as_ref().expect("a parameter outside the body of its function");
            (f.args.clone(), f.caller.clone())
        };
        if let Pipe::Apply(a) = &call[i] {
            let c = partial_closure(a, &caller);
            return self.run_closure(&c, input, want);
        }
        self.apply_in(&call[i], caller, input, want)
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
            Pipe::Apply(_) => self.apply_fn(c, Vec::new(), Some(Value::Group(input.vec())), want),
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
            Pipe::Var(Slot::Param(i, _)) => {
                let (args, caller) = {
                    let lex = self.lex.borrow();
                    let f = lex.frame.as_ref().expect("a parameter outside the body of its function");
                    (f.args.clone(), f.caller.clone())
                };
                return self.within(caller, || self.closure_of(&args[*i]));
            }
            Pipe::Apply(a) if matches!(a.head, Head::Call { .. }) && !a.takes_input => partial_closure(a, &self.lex.borrow()),
            p if matches!(p, Pipe::Index(..)) || super::elab::gives_fn(p).is_some() => match self.tuple_value(p, &[])? {
                Value::Fn(c) => c,
                _ => unreachable!("a position that holds no function value"),
            },
            p => capture(&std::sync::Arc::new(p.clone()), &self.lex.borrow()),
        })
    }

    /// The closure `c` given `args` for its first parameters left and `input` for its last:
    /// the function of the parameters still left, or what it gives, of type `want`.
    pub(crate) fn apply_fn(&self, c: &Closure, args: Vec<Value>, input: Option<Value>, want: &Ty) -> Result<Value, Error> {
        let Pipe::Apply(a) = &*c.body else {
            return match args.into_iter().chain(input).next() {
                Some(Value::Group(g)) => self.apply_in(&c.body, c.lex.clone(), In::Own(g), want),
                Some(_) => unreachable!("a function of the input given another value"),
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
        let Head::Call { call, on_set, .. } = &a.head else { unreachable!("a closure of a function value applied") };
        let set = match (on_set, lex.given.last()) {
            (true, Some(Some(Value::Group(g)))) => g.clone(),
            _ => Vec::new(),
        };
        deeper(|| a.name(), || self.within(lex, || self.result_of(call, set, &a.result)))
    }

    /// What `p` gives on `set`, a value of type `ty`.
    fn result_of(&self, p: &Pipe, set: Vec<Obj>, ty: &Ty) -> Result<Value, Error> {
        let v = match ty {
            Ty::Num => Value::Num(self.value(p, &set)),
            Ty::Text => Value::Text(self.text_of(p, &set)?),
            Ty::Tuple(_) | Ty::Fn(..) => self.tuple_value(p, &set)?,
            _ => Value::Group(go(p, set, self)?),
        };
        failed().map_or(Ok(v), Err)
    }

    /// The step `a` on the value `v` the step before gave.
    pub(crate) fn apply_step(&self, a: &std::sync::Arc<Apply>, v: Value) -> Result<Value, Error> {
        failed().map_or(Ok(()), Err)?;
        let set = match &v {
            Value::Group(g) => g.clone(),
            _ => Vec::new(),
        };
        let input = a.takes_input.then_some(v);
        match &a.head {
            Head::Call { .. } => {
                let c = partial_closure(a, &self.lex.borrow());
                match input {
                    Some(v) => self.apply_fn(&c, Vec::new(), Some(v), &a.result),
                    None => Ok(Value::Fn(c)),
                }
            }
            Head::Value(f, args) => {
                let c = self.closure_of(f)?;
                let vals = args.iter().map(|(q, t)| self.arg_value(q, t, &set)).collect::<Result<Vec<_>, _>>()?;
                deeper(|| super::ast::show(f), || self.apply_fn(&c, vals, input, &a.result))
            }
        }
    }

    /// The argument `q` for a parameter of type `t`, on `set`.
    fn arg_value(&self, q: &Pipe, t: &Ty, set: &[Obj]) -> Result<Value, Error> {
        Ok(match t {
            Ty::Num => Value::Num(self.value(q, set)),
            Ty::Text => Value::Text(self.text_of(q, set)?),
            Ty::Group(_) | Ty::Term(_) | Ty::MaybeTerm(_) => Value::Group(self.group_of(q, set)),
            Ty::Tuple(_) => self.tuple_value(q, set)?,
            _ => Value::Fn(self.closure_of(q)?),
        })
    }

    /// `e` for the candidates `set`: a number or `INF`.
    pub(crate) fn value(&self, e: &Pipe, set: &[Obj]) -> u64 {
        match e {
            Pipe::Num(n) => *n,
            Pipe::App(Fun::Op(o, _), args) => match (o, &args[..]) {
                (Operator::Arith(op), [x, y]) => super::builtins::arith(*op, self.value(x, set), self.value(y, set)),
                (Operator::Cmp(op), [x, y]) => op.holds(self.value(x, set), self.value(y, set)) as u64,
                (Operator::Not, [x]) => !self.holds(x, set) as u64,
                (Operator::And, xs) => xs.iter().all(|c| self.holds(c, set)) as u64,
                (Operator::Or, xs) => xs.iter().any(|c| self.holds(c, set)) as u64,
                _ => unreachable!("{o:?} applied to {} operands", args.len()),
            },
            Pipe::App(Fun::Builtin(b), args) => {
                let v = match b.input_at(args) {
                    None => apply(b, args, In::Ref(set), self),
                    Some(k) => apply(b, &args[..k], In::Ref(&self.group_of(&args[k], set)), self),
                };
                v.map_or_else(
                    |e| {
                        fail(&e);
                        0
                    },
                    Value::num,
                )
            }
            Pipe::Var(Slot::Global(i)) => super::vars::read_var(*i),
            Pipe::Var(Slot::Param(i, _)) => {
                let v = match self.lex.borrow().frame.as_ref().expect("a parameter outside the body of its function") {
                    f if f.call.def.params[*i].ty == Ty::Num => Some(f.values[*i].clone().num()),
                    _ => None,
                };
                v.unwrap_or_else(|| self.apply_param(*i, In::Ref(set), &Ty::Num).map_or(0, Value::num))
            }
            Pipe::Var(Slot::Local(n, Holds::Fn(_))) => self.apply_var(n, In::Ref(set), &Ty::Num).map_or(0, Value::num),
            Pipe::Var(Slot::Given(k)) => match self.given(*k) {
                Value::Num(n) => n,
                Value::Fn(c) => self.run_closure(&c, In::Ref(set), &Ty::Num).map_or(0, Value::num),
                _ => 0,
            },
            Pipe::Apply(a) => self.apply_step(a, Value::Group(set.to_vec())).map_or_else(
                |e| {
                    fail(&e);
                    0
                },
                Value::num,
            ),
            Pipe::Index(..) => match self.tuple_value(e, set) {
                Ok(Value::Num(n)) => n,
                Ok(Value::Fn(c)) => self.run_closure(&c, In::Ref(set), &Ty::Num).map_or(0, Value::num),
                Ok(_) => 0,
                Err(e) => {
                    fail(&e);
                    0
                }
            },
            Pipe::Var(Slot::Local(n, _)) => match self.lex.borrow().regs.borrow().get(n) {
                Some(Value::Num(v)) => *v,
                _ => {
                    fail(&unbound(n));
                    0
                }
            },
            Pipe::Seq(ps) => {
                let (e, steps) = ps.split_last().expect("a sequence that gives a number has a last step");
                let v = match steps {
                    [Pipe::Var(Slot::Local(r, Holds::Group))] => Value::Group(self.reg(r)),
                    steps => scoped(|| run_seq(steps, Value::Group(set.to_vec()), self)).unwrap_or_else(|e| {
                        fail(&e);
                        Value::Group(Vec::new())
                    }),
                };
                match v {
                    Value::Group(g) => self.value(e, &g),
                    v => step_on(e, v, self).map_or_else(
                        |e| {
                            fail(&e);
                            0
                        },
                        Value::num,
                    ),
                }
            }
            Pipe::App(Fun::Def(c), args) => {
                let c = &c.latest(args, &self.passes.defs);
                let input = args.get(c.def.params.len()).map(|p| self.group_of(p, set));
                let set = input.as_deref().unwrap_or(set);
                let v = deeper(|| c.def.name.clone(), || Ok(self.in_call(c, args, set, |run| run.value(c.def.value.as_ref().expect("a function whose body is an expression"), set))));
                v.unwrap_or_else(|e| {
                    fail(&e);
                    0
                })
            }
            e => unreachable!("{e:?} gives no number"),
        }
    }

    /// The candidates `p` gives on `set`: a group value, or steps of this run; none after an
    /// error, which the run then gives.
    pub(crate) fn group_of(&self, p: &Pipe, set: &[Obj]) -> Vec<Obj> {
        match p {
            Pipe::Var(Slot::Local(r, Holds::Group)) => self.reg(r),
            Pipe::Seq(ps) if matches!(&ps[..], [Pipe::Var(Slot::Local(_, Holds::Group)), first] if is_first(first)) => match &ps[0] {
                Pipe::Var(Slot::Local(r, _)) => self.reg_main(r).into_iter().collect(),
                _ => unreachable!(),
            },
            p if is_first(p) => set.first().cloned().into_iter().collect(),
            p => scoped(|| go(p, set.to_vec(), self)).unwrap_or_else(|e| {
                fail(&e);
                Vec::new()
            }),
        }
    }

    /// The tuple or function value `p` gives on `set`, or the value of its position where `p`
    /// is `(index i t)`: a tuple, a tuple variable, a call of a function that gives one, or
    /// steps that end in one.
    pub(crate) fn tuple_value(&self, p: &Pipe, set: &[Obj]) -> Result<Value, Error> {
        failed().map_or(Ok(()), Err)?;
        Ok(match p {
            Pipe::Tuple(ps) => Value::Tuple(ps.iter().map(|(q, t)| self.position(q, t, set)).collect::<Result<Rc<[Value]>, Error>>()?),
            Pipe::Var(Slot::Local(n, _)) => self.lex.borrow().regs.borrow().get(n).cloned().ok_or_else(|| unbound(n))?,
            Pipe::Var(Slot::Given(k)) => self.given(*k),
            Pipe::Apply(a) => self.apply_step(a, Value::Group(set.to_vec()))?,
            Pipe::Index(t, i) => match self.tuple_value(t, set)? {
                Value::Tuple(vs) => vs.get(*i).cloned().unwrap_or_else(|| Value::Tuple(Rc::from([]))),
                _ => unreachable!("{t:?} gives no tuple"),
            },
            Pipe::App(Fun::Def(c), args) => {
                let c = c.latest(args, &self.passes.defs);
                if c.def.timed && past(0.0) {
                    skip(self);
                    return self.tuple_value(args.last().expect("a @timed function that gives a tuple takes one"), set);
                }
                return deeper(|| c.def.name.clone(), || {
                    let run = self.call_env(&c, args, set);
                    scoped(|| run.tuple_value(&c.body, set))
                });
            }
            Pipe::Seq(ps) => scoped(|| run_seq(ps, Value::Group(set.to_vec()), self))?,
            Pipe::App(Fun::Builtin(b), args) => apply(b, args, In::Own(set.to_vec()), self)?,
            p => unreachable!("{p:?} gives no tuple"),
        })
    }

    /// The tuple `p` gives on `set`.
    pub(crate) fn tuple(&self, p: &Pipe, set: &[Obj]) -> Result<Rc<[Value]>, Error> {
        match self.tuple_value(p, set)? {
            Value::Tuple(vs) => Ok(vs),
            _ => unreachable!("{p:?} gives no tuple"),
        }
    }

    /// The position `q` of type `t` of a tuple, on `set`.
    fn position(&self, q: &Pipe, t: &Ty, set: &[Obj]) -> Result<Value, Error> {
        Ok(match t {
            Ty::Num => Value::Num(self.value(q, set)),
            Ty::Group(_) => Value::Group(self.group_of(q, set)),
            Ty::Text => Value::Text(self.text_of(q, set)?),
            _ if matches!(t, Ty::Tuple(_)) || matches!(q, Pipe::Index(..)) => self.tuple_value(q, set)?,
            _ => Value::Fn(capture(&std::sync::Arc::new(q.clone()), &self.lex.borrow())),
        })
    }

    /// The run of a call of `c` on `set`, with its own group variables and the call's arguments.
    fn call_env(&self, c: &std::sync::Arc<super::defs::Call>, args: &std::sync::Arc<[Pipe]>, set: &[Obj]) -> Env<'a> {
        let run = self.run_env();
        if let Some(lex) = self.call_lex(c, args, set) {
            run.lex.replace(lex);
        }
        run
    }

    /// The group variables and frame of a call of `c` on `set`; `None` for one without
    /// arguments or input, whose body reads neither.
    fn call_lex(&self, c: &std::sync::Arc<super::defs::Call>, args: &std::sync::Arc<[Pipe]>, set: &[Obj]) -> Option<Rc<Lex>> {
        if args.is_empty() && c.def.input.is_none() && c.def.params.is_empty() {
            return None;
        }
        let caller = self.lex.borrow().clone();
        let frame = Frame { call: c.clone(), args: args.clone(), caller: caller.clone(), values: arg_values(c, args, set, self) };
        let lex = Lex::new(Some(frame));
        bind_args(c, args, &lex, set, &caller, self);
        Some(lex)
    }

    /// `f` in the run of a call of `c` on `set`, whose body gives a number or a text: a run of
    /// its own where the body runs steps; else this run with the call's variables, which is
    /// the same since an expression reads nothing else of a run.
    fn in_call<R>(&self, c: &std::sync::Arc<super::defs::Call>, args: &std::sync::Arc<[Pipe]>, set: &[Obj], f: impl FnOnce(&Env<'a>) -> R) -> R {
        if c.def.steps {
            let run = self.call_env(c, args, set);
            return scoped(|| f(&run));
        }
        match self.call_lex(c, args, set) {
            Some(lex) => self.within(lex, || f(self)),
            None => f(self),
        }
    }

    /// The run of a call without arguments.
    fn run_env(&self) -> Env<'a> {
        let lex = RefCell::new(Lex::new(None));
        Env { passes: self.passes, w: self.w, signed: self.signed, trace: self.trace, lex, states: self.states.clone() }
    }

    /// Whether `e` is not 0 for the candidates `set`.
    pub(crate) fn holds(&self, e: &Pipe, set: &[Obj]) -> bool {
        self.value(e, set) != 0
    }

    /// `e` as a count: `inf` is no limit.
    pub(crate) fn times(&self, e: &Pipe, set: &[Obj]) -> usize {
        self.value(e, set).try_into().unwrap_or(usize::MAX)
    }
}

/// Whether `p` is `(index 0)` on the step's input, or an `@inline` call that runs it (`main`).
fn is_first(p: &Pipe) -> bool {
    match p {
        Pipe::App(Fun::Builtin(b), a) => b.name == "index" && matches!(&a[..], [Pipe::Num(0)]),
        Pipe::App(Fun::Def(c), _) => c.direct.as_deref().is_some_and(is_first),
        _ => false,
    }
}

pub(crate) fn dedup(set: Vec<Obj>) -> Vec<Obj> {
    let mut out: Vec<Obj> = Vec::with_capacity(set.len());
    for c in set {
        if !out.iter().any(|o| o.same(&c)) {
            out.push(c);
        }
    }
    out
}

pub(crate) fn past(secs: f64) -> bool {
    let at = super::vars::get(host::DEADLINE);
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

/// The candidates `p` gives for `set`, as a scope of the program under way.
pub fn run(p: &Pipe, set: Vec<Obj>, env: &Env) -> Result<Vec<Obj>, Error> {
    scoped(|| go(p, set, env)).and_then(|out| failed().map_or(Ok(out), Err))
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
pub(crate) fn timed(p: &Pipe) -> bool {
    match p {
        Pipe::App(Fun::Builtin(b), _) => b.timed,
        Pipe::App(Fun::Def(c), _) => c.def.timed,
        _ => false,
    }
}

/// What a step of a sequence passes on.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum StepKind {
    /// Candidates.
    Group,
    /// A number or a text.
    Value,
    /// Nothing of its own: the value it is given (`print`, assignments).
    Nothing,
    /// A parameter: the number or text argument, or the function argument run as a step.
    Param,
}

/// Whether the step `p` takes `v`, a number, a text or a tuple, as its last argument: a call,
/// for a tuple one that lacks only its last parameter, a tuple.
fn takes_value(p: &Pipe, v: &Value) -> bool {
    match (p, v) {
        (Pipe::App(Fun::Def(c), args), Value::Tuple(_)) => args.len() + 1 == c.def.params.len() && c.def.params.last().is_some_and(|q| q.ty.positions().is_some()),
        (Pipe::App(Fun::Def(c), args), Value::Fn(_)) => args.len() + 1 == c.def.params.len() && c.def.params.last().is_some_and(|q| q.ty.is_function()),
        (_, Value::Tuple(_) | Value::Fn(_)) => false,
        (p, _) => matches!(p, Pipe::App(..)),
    }
}

pub(crate) fn step_kind(p: &Pipe) -> StepKind {
    match p {
        Pipe::Bind(..) | Pipe::Unpack(..) => StepKind::Nothing,
        Pipe::App(Fun::Builtin(b), _) if b.sig.kind() == super::types::Kind::Effect => StepKind::Nothing,
        Pipe::Var(Slot::Param(..)) => StepKind::Param,
        Pipe::Apply(a) => match a.gives() {
            Ty::Group(_) | Ty::Term(_) | Ty::MaybeTerm(_) => StepKind::Group,
            _ => StepKind::Value,
        },
        Pipe::Seq(ps) => match ps.iter().rev().map(step_kind).find(|k| *k != StepKind::Nothing) {
            Some(StepKind::Value) => StepKind::Value,
            Some(_) => StepKind::Group,
            None => StepKind::Nothing,
        },
        p if super::flow::is_expr(p) || matches!(p, Pipe::Index(..)) || super::ast::value_ty(p).is_some() => StepKind::Value,
        _ => StepKind::Group,
    }
}

/// The steps `ps` in turn, each on the value the one before gives.
pub(crate) fn run_seq(ps: &[Pipe], v: Value, env: &Env) -> Result<Value, Error> {
    ps.iter().try_fold(v, |v, p| step_on(p, v, env))
}

/// The step `p` on the value `v` the step before gave: candidates go to `p` as they are, a
/// number or a text is the input of the function `p` calls without it, and a step that gives
/// nothing passes `v` on.
pub(crate) fn step_on(p: &Pipe, v: Value, env: &Env) -> Result<Value, Error> {
    match (step_kind(p), v) {
        (StepKind::Group | StepKind::Nothing, Value::Group(g)) => go(p, g, env).map(Value::Group),
        (StepKind::Param, v) => {
            let Pipe::Var(Slot::Param(i, _)) = p else { unreachable!() };
            let want = {
                let lex = env.lex.borrow();
                match lex.frame.as_ref().map(|f| (f, &f.call.def.params[*i].ty)) {
                    Some((f, Ty::Num | Ty::Text)) => return Ok(f.values[*i].clone()),
                    Some((_, t @ Ty::Fn(..))) => matches!(t.params_of().1, Ty::Num | Ty::Text).then(|| t.params_of().1.clone()),
                    _ => None,
                }
            };
            let set = match v {
                Value::Group(g) => g,
                _ => Vec::new(),
            };
            match want {
                Some(r) => env.apply_param(*i, In::Own(set), &r),
                None => go(p, set, env).map(Value::Group),
            }
        }
        (StepKind::Nothing, v) => {
            go(p, Vec::new(), env)?;
            Ok(v)
        }
        (_, v) if let Pipe::Apply(a) = p => env.apply_step(a, v),
        (_, v) if let Pipe::Seq(ps) = p
            && super::elab::gives_fn(p).is_some() =>
        {
            scoped(|| run_seq(ps, v, env))
        }
        (StepKind::Value, Value::Group(g)) => {
            let v = match p {
                p if super::ast::gives_text(p) => Value::Text(env.text_of(p, &g)?),
                p if matches!(p, Pipe::Index(..)) || super::ast::value_ty(p).is_some() => env.tuple_value(p, &g)?,
                p => Value::Num(env.value(p, &g)),
            };
            failed().map_or(Ok(v), Err)
        }
        (_, Value::Tuple(vs)) if matches!(p, Pipe::Index(q, _) if super::ast::is_input(q)) => {
            let Pipe::Index(_, i) = p else { unreachable!() };
            Ok(vs[*i].clone())
        }
        // A step that does not take the value it is given starts from none.
        (_, v) if !takes_value(p, &v) => step_on(p, Value::Group(Vec::new()), env),
        // The value is the call's last argument: a number or a text written in, a tuple or a
        // function value given to the call's run.
        (kind, v) => {
            let (input, given) = match v {
                Value::Num(n) => (Pipe::Num(n), None),
                Value::Text(t) => (Pipe::Text(t), None),
                v => (Pipe::Var(Slot::Given(0)), Some(v)),
            };
            let Pipe::App(f, args) = p else { unreachable!("{p:?} takes no number, text, tuple or function") };
            let call = Pipe::App(f.clone(), args.iter().cloned().chain([input]).collect());
            let run = || match kind {
                StepKind::Group => go(&call, Vec::new(), env).map(Value::Group),
                _ => step_on(&call, Value::Group(Vec::new()), env),
            };
            match given {
                Some(v) => {
                    let lex = env.lex.borrow().giving(vec![Some(v)]);
                    env.within(lex, run)
                }
                None => run(),
            }
        }
    }
}

pub(crate) fn go(p: &Pipe, set: Vec<Obj>, env: &Env) -> Steps {
    // Every candidate equals the input, so stopping anywhere keeps the result right.
    if let Some(e) = failed() {
        return Err(e);
    }
    let late = match p {
        Pipe::App(Fun::Def(c), _) if c.def.late() => Some(c.latest_def(&env.passes.defs)),
        _ => None,
    };
    if late.map_or_else(|| timed(p), |d| d.timed) && past(0.0) {
        skip(env);
        return Ok(set);
    }
    match p {
        Pipe::App(Fun::Builtin(b), args) => apply(b, args, In::Own(set), env).map(Value::group),
        Pipe::Seq(ps) => match scoped(|| run_seq(ps, Value::Group(set), env))? {
            Value::Group(g) => Ok(g),
            _ => Err(Error(format!("{} gives a number or a text where a group is wanted", super::ast::show(p)))),
        },
        Pipe::App(Fun::Def(c), _) if c.def.implicit == Some(Ty::TERM) && c.def.value.is_none() && set.len() > 1 => {
            let mut out = Vec::new();
            for t in &set {
                out.extend(kept(go(p, vec![t.clone()], env)?, std::slice::from_ref(t)));
            }
            Ok(dedup(out))
        }
        Pipe::App(Fun::Def(c), _) if let Some(body) = &c.direct => match &**body {
            Pipe::Seq(ps) => ps.iter().try_fold(set, |s, p| go(p, s, env)),
            body => go(body, set, env),
        },
        Pipe::App(Fun::Def(c), args) if c.def.inline => deeper(|| c.def.name.clone(), || {
            let caller = env.lex.borrow().clone();
            let values = arg_values(c, args, &set, env);
            let frame = Frame { call: c.clone(), args: args.clone(), caller: caller.clone(), values };
            let lex = Lex { regs: caller.regs.clone(), frame: Some(frame), given: Vec::new() };
            let outer = env.lex.replace(Rc::new(lex));
            let out = match &*c.body {
                Pipe::Seq(ps) => ps.iter().try_fold(set, |s, p| go(p, s, env)),
                body => go(body, set, env),
            };
            env.lex.replace(outer);
            out
        }),
        Pipe::App(Fun::Def(c), args) => {
            let d = late.unwrap_or(&c.def);
            deeper(|| d.name.clone(), || {
                // Without arguments or input a call has no frame, and its body is the definition's.
                if args.is_empty() && d.input.is_none() {
                    let run = env.run_env();
                    return scoped(|| go(&d.body, set, &run));
                }
                let c = c.latest(args, &env.passes.defs);
                let run = env.call_env(&c, args, &set);
                scoped(|| go(&c.body, set, &run))
            })
        }
        Pipe::Var(Slot::Param(i, _)) => env.apply_param(*i, In::Own(set), &Ty::GROUP).map(Value::group),
        Pipe::Var(Slot::Local(n, Holds::Fn(_))) => env.apply_var(n, In::Own(set), &Ty::GROUP).map(Value::group),
        Pipe::Var(Slot::Local(r, Holds::Group)) => Ok(env.reg(r)),
        Pipe::Var(Slot::Given(k)) => match env.given(*k) {
            Value::Group(g) => Ok(g),
            Value::Fn(c) => env.run_closure(&c, In::Own(set), &Ty::GROUP).map(Value::group),
            _ => Ok(set),
        },
        Pipe::Apply(a) => env.apply_step(a, Value::Group(set)).map(Value::group),
        Pipe::Index(..) => match env.tuple_value(p, &set)? {
            Value::Group(g) => Ok(g),
            Value::Fn(c) => env.run_closure(&c, In::Own(set), &Ty::GROUP).map(Value::group),
            _ => Ok(set),
        },
        Pipe::Tuple(_) | Pipe::Var(Slot::Local(_, Holds::Tuple(_))) => {
            env.tuple_value(p, &set)?;
            Ok(set)
        }
        Pipe::Unpack(slots, e) => {
            let vs = env.tuple(e, &set)?;
            let lex = env.lex.borrow();
            let mut regs = lex.regs.borrow_mut();
            for (x, v) in slots.iter().zip(vs.iter()) {
                if let Slot::Local(n, _) = x {
                    regs.insert(n.clone(), v.clone());
                }
            }
            Ok(set)
        }
        Pipe::Bind(x, e) => {
            match x {
                Slot::Global(i) => {
                    let v = match &**e {
                        Pipe::Name(t) => host::NUM_TYPES.iter().position(|n| n == t).map_or(INF, |k| k as u64),
                        e => env.value(e, &set),
                    };
                    super::vars::bind(*i, v)
                }
                Slot::Local(r, held) => {
                    let v = match held {
                        Holds::Num => Value::Num(env.value(e, &set)),
                        Holds::Text => Value::Text(env.text_of(e, &set)?),
                        Holds::Group => Value::Group(scoped(|| go(e, set.clone(), env))?),
                        Holds::Fn(t) if !t.reads_input() => scoped(|| step_on(e, Value::Group(set.clone()), env))?,
                        Holds::Fn(_) => Value::Fn(capture(e, &env.lex.borrow())),
                        Holds::Tuple(_) => env.tuple_value(e, &set)?,
                    };
                    env.lex.borrow().regs.borrow_mut().insert(r.clone(), v);
                }
                Slot::Param(..) | Slot::Given(_) => unreachable!("a parameter is not assigned"),
            }
            Ok(set)
        }
        p => unreachable!("{p:?} is not a step"),
    }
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
    let frame = lex.frame.as_ref().filter(|_| !params.is_empty()).map(|f| match params.iter().all(|i| matches!(f.call.def.params[*i].ty, Ty::Num | Ty::Text)) {
        true => Frame { caller: Lex::new(None), ..f.clone() },
        false => f.clone(),
    });
    let lex = Lex { regs: Rc::new(RefCell::new(regs)), frame, given: lex.given.clone() };
    Closure { body: body.clone(), lex: Rc::new(lex) }
}

/// The function value of the call `a` with its parameters left, written in the run `lex`:
/// none of them given yet.
pub(crate) fn partial_closure(a: &std::sync::Arc<Apply>, lex: &Lex) -> Closure {
    let c = capture(&std::sync::Arc::new(Pipe::Apply(a.clone())), lex);
    Closure { lex: c.lex.giving(vec![None; a.holes.len()]), body: c.body }
}

/// The names `p` may read as variables, and the parameters it reads, by position; inside the
/// body of an `@inline` call too, which shares the run.
pub(crate) fn reads(p: &Pipe, names: &mut Vec<String>, params: &mut Vec<usize>) {
    let mut all = |ps: &[Pipe]| ps.iter().for_each(|q| reads(q, names, params));
    match p {
        Pipe::Name(n) | Pipe::Var(Slot::Local(n, _)) => names.push(n.clone()),
        Pipe::Var(Slot::Param(i, _)) => params.push(*i),
        Pipe::App(f, ps) => {
            all(ps);
            if let Fun::Def(c) = f
                && c.def.inline
            {
                reads(c.direct.as_ref().unwrap_or(&c.body), names, params);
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
        Pipe::Num(_) | Pipe::Text(_) | Pipe::Var(Slot::Global(_) | Slot::Given(_)) | Pipe::FnValue(_) => {}
    }
}

/// The built-in function `b` applied to `args` and `input`, the input fed as its shape says.
fn apply(b: &Builtin, args: &[Pipe], input: In, env: &Env) -> Result<Value, Error> {
    match &b.imp {
        Impl::Group(f) => f(args, input.vec(), env).map(Value::Group),
        Impl::Value(f) => {
            if input.slice().is_empty() && b.sig.input.as_ref().is_some_and(|i| matches!(i.ty, Ty::Term(_))) {
                return Err(Error(format!("{} takes a term; its input is an empty group", b.name)));
            }
            f(args, input, env)
        }
        Impl::Each(f) => {
            let set = input.slice();
            let mut out = Vec::with_capacity(set.len());
            for c in set {
                match f(args, c, env)? {
                    Some(r) => out.push(r),
                    None if !b.drops => out.push(c.clone()),
                    None => {}
                }
            }
            Ok(Value::Group(dedup(out)))
        }
        Impl::Join(f) => Ok(Value::Group(match input.slice() {
            [one] => kept(f(args, one, env)?, std::slice::from_ref(one)),
            set => {
                let mut out = Vec::new();
                for c in set {
                    out.extend(kept(f(args, c, env)?, std::slice::from_ref(c)));
                }
                dedup(out)
            }
        })),
        Impl::Operator(_) => unreachable!("{} is evaluated by Env::value", b.name),
        Impl::Missing => unreachable!("{} is not implemented", b.name),
    }
}

/// `out` without repeats, an element equal to one of `set` given as that one.
pub(crate) fn kept(out: Vec<Obj>, set: &[Obj]) -> Vec<Obj> {
    dedup(out)
        .into_iter()
        .map(|c| match set.iter().find(|s| s.same(&c)) {
            Some(s) => s.clone(),
            None => c,
        })
        .collect()
}

/// The values of the number and text arguments of `c` on the caller's candidates `set`, by
/// parameter position; empty without any.
fn arg_values(c: &super::defs::Call, args: &[Pipe], set: &[Obj], env: &Env) -> Vec<Value> {
    if !c.def.params.iter().any(|p| matches!(p.ty, Ty::Num | Ty::Text)) {
        return Vec::new();
    }
    let value = |(a, p): (&Pipe, &super::types::Param)| match p.ty {
        Ty::Num => Value::Num(env.value(a, set)),
        Ty::Text => Value::Text(env.text_of(a, set).unwrap_or_else(|e| {
            fail(&e);
            String::new()
        })),
        _ => Value::Num(0),
    };
    args.iter().zip(&c.def.params).map(value).collect()
}

/// Binds in the run `lex` of the call `c` its group parameters to the caller's group
/// variables, its term parameters to the first term their arguments give on `set` in the
/// caller's run `env`, and its input parameter to `set` (a last term parameter not written to
/// its first element).
fn bind_args(c: &super::defs::Call, args: &[Pipe], lex: &Lex, set: &[Obj], caller: &Lex, env: &Env) {
    let terms: Vec<(String, Vec<Obj>)> = c.def.params.iter().zip(args).filter(|(p, _)| p.ty == Ty::TERM).map(|(p, a)| (p.name.clone(), env.group_of(a, set).into_iter().take(1).collect())).collect();
    let tuples: Vec<(String, Value)> = c.def.params.iter().zip(args).filter(|(p, _)| p.ty.positions().is_some()).map(|(p, a)| (p.name.clone(), env.tuple_value(a, set).unwrap_or_else(|e| {
        fail(&e);
        Value::Tuple(Rc::from([]))
    }))).collect();
    let mut regs = lex.regs.borrow_mut();
    regs.extend(tuples);
    for (p, a) in c.def.params.iter().zip(args) {
        if let (Ty::Group(_), Pipe::Var(Slot::Local(r, _))) = (&p.ty, a) {
            let g = match caller.regs.borrow().get(r) {
                Some(Value::Group(g)) => g.clone(),
                _ => {
                    fail(&unbound(r));
                    Vec::new()
                }
            };
            regs.insert(p.name.clone(), Value::Group(g));
        }
    }
    for (n, t) in terms {
        regs.insert(n, Value::Group(t));
    }
    if let Some(g) = &c.def.input {
        regs.insert(g.clone(), Value::Group(set.to_vec()));
    }
    if let Some(p) = c.def.params.get(args.len()).filter(|p| args.len() + 1 == c.def.params.len() && !c.def.step && p.ty == Ty::TERM) {
        regs.insert(p.name.clone(), Value::Group(set.first().cloned().into_iter().collect()));
    }
}
