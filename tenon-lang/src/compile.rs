//! Checked terms made into code: a step's code takes the value it is given and gives its value,
//! an expression's reads a value and gives one, a word expression's gives a word. The object
//! that holds a term holds its code (`CodeSlot`, a call's `Site`, `Lambda`), compiled where it
//! first runs. An error a nested run recorded (`eval::fail`) is looked for after each call of a
//! built-in and where a native call runs code again.

use super::ast::{Apply, Args, Cell, Fast, Fun, Head, Holds, Joint, Lit, Pipe, RoleCall, Slot};
use super::builtins::{BuiltinRef, Choose, Impl, NativeFn};
use super::call::Call;
use super::defs::{Def, Role};
use super::error::Error;
use super::eval::{Closure, Run, FnBody, Last, Lex, StepLink, Value, failed, flows_not, no_word, scoped, written_at};
use super::live::{Counted, Kind};
use super::std::Operator;
use super::sums::{Cases, Form};
use super::traits::{Dict, WhereDicts};
use super::types::Ty;
use std::rc::Rc;
use std::sync::{Arc, OnceLock};

/// The code of a step: what it gives on the value it is given, in the run `Run`.
pub(crate) type Code = Arc<dyn Fn(&Run, Value) -> Result<Value, Error> + Send + Sync>;
/// The code of an expression: what it gives reading a value in place.
pub(crate) type Expr = Arc<dyn Fn(&Run, &Value) -> Result<Value, Error> + Send + Sync>;
/// The code of an expression of a type carried as a word.
pub(crate) type Word = Arc<dyn Fn(&Run, &Value) -> Result<u64, Error> + Send + Sync>;
/// The code of the call a function value with parameters left makes once each is given: what
/// it gives on its last parameter's value, its arguments reading the value the application was
/// handed where its cell says they read one (`Cell::reads_handed`).
pub(crate) type Handed = Arc<dyn Fn(&Run, Option<&Value>, Value) -> Result<Value, Error> + Send + Sync>;
/// The code of a `@junction` or `@convert` chosen at a site, run on a value.
pub(crate) type RoleCode = Arc<dyn Fn(&Run, &RoleCall, Value) -> Result<Value, Error> + Send + Sync>;

/// The code of an argument of a call: as a step, as the value of its parameter, as an
/// expression, as a condition; and what a function argument made of it needs.
#[derive(Default)]
pub(crate) struct ArgCode {
    pub(crate) step: CodeSlot,
    pub(crate) value: OnceLock<Expr>,
    pub(crate) expr: OnceLock<Expr>,
    pub(crate) cond: OnceLock<Word>,
    pub(crate) fun: OnceLock<FunArg>,
    /// Where the argument is a call, that call as code runs it.
    pub(crate) inner: OnceLock<Arc<Site>>,
}

/// A call as code runs it: its arguments, the layout of the frame they run in, and the code of
/// each argument, made where it is first needed.
pub(crate) struct Site {
    pub(crate) args: Args,
    pub(crate) lay: Lay,
    codes: Box<[ArgCode]>,
    /// The arguments it gives, the first of `args` (`part`).
    n: usize,
    /// For a part, the call whose code it shares.
    of: Option<Arc<Site>>,
}

impl Site {
    pub(crate) fn new(args: &Args, lay: &Lay) -> Arc<Site> {
        Arc::new(Site { args: args.clone(), lay: lay.clone(), codes: args.iter().map(|_| ArgCode::default()).collect(), n: args.len(), of: None })
    }

    /// The call of its first `k` arguments, in its cell and its frame, sharing their code.
    pub(crate) fn part(self: &Arc<Site>, k: usize) -> Arc<Site> {
        Arc::new(Site { args: self.args.clone(), lay: self.lay.clone(), codes: Box::new([]), n: k, of: Some(self.clone()) })
    }

    #[inline]
    fn codes(&self) -> &[ArgCode] {
        match &self.of {
            Some(s) => &s.codes,
            None => &self.codes,
        }
    }

    /// How many arguments it gives; `args` may write more (`part`).
    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.n
    }

    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        self.n == 0
    }

    /// The code of argument `i` as a step.
    #[inline]
    pub(crate) fn code(&self, i: usize) -> &Code {
        self.codes()[i].step.get(|| node(&self.args[i], &self.lay))
    }

    /// The code of argument `i` as the value of a parameter of type `t`.
    #[inline]
    pub(crate) fn value_code(&self, i: usize, t: &Ty) -> &Expr {
        self.value_as(i, ArgKind::of(t))
    }

    /// The code of argument `i` as the value of a parameter of a tuple type.
    #[inline]
    pub(crate) fn tuple_code(&self, i: usize) -> &Expr {
        self.value_as(i, ArgKind::Tuple)
    }

    /// The code of argument `i` as the value of a function parameter: its closure.
    #[inline]
    pub(crate) fn fn_code(&self, i: usize) -> &Expr {
        self.value_as(i, ArgKind::Function)
    }

    /// An argument is evaluated one way for its parameter, which the first code made fixes.
    #[inline]
    fn value_as(&self, i: usize, kind: ArgKind) -> &Expr {
        self.codes()[i].value.get_or_init(|| arg(&self.args[i], kind, &self.lay))
    }

    /// The code of argument `i` as an expression on the value it reads.
    #[inline]
    pub(crate) fn expr_code(&self, i: usize) -> &Expr {
        self.codes()[i].expr.get_or_init(|| expr(&self.args[i], &self.lay))
    }

    /// The code of argument `i` as a condition.
    #[inline]
    pub(crate) fn cond_code(&self, i: usize) -> &Word {
        self.codes()[i].cond.get_or_init(|| word(&self.args[i], &self.lay))
    }

    /// What a function argument made of argument `i` needs.
    #[inline]
    pub(crate) fn fun_arg(&self, i: usize) -> &FunArg {
        self.codes()[i].fun.get_or_init(|| FunArg::of(&self.args[i], &self.lay))
    }

    /// The call argument `i` is, as code runs it.
    pub(crate) fn inner(&self, i: usize) -> Option<&Arc<Site>> {
        match &self.args[i] {
            Pipe::App(_, args) => Some(self.codes()[i].inner.get_or_init(|| Site::new(args, &self.lay))),
            _ => None,
        }
    }
}

impl std::ops::Deref for Site {
    type Target = Args;

    #[inline]
    fn deref(&self) -> &Args {
        &self.args
    }
}

/// The call of no arguments, in a frame of its own.
pub(crate) static NO_SITE: std::sync::LazyLock<Arc<Site>> = std::sync::LazyLock::new(|| Site::new(&Vec::new().into(), &Layout::new()));

/// What a function argument made of an argument needs (`fun::Fun`): whether the argument reads
/// no local variable or parameter of its run, and for a call with parameters left, the
/// function value it makes.
pub(crate) struct FunArg {
    pub(crate) closed: bool,
    pub(crate) lambda: Option<Arc<Lambda>>,
    /// For a local variable, its slot.
    pub(crate) var: Option<usize>,
}

impl FunArg {
    pub(crate) fn of(q: &Pipe, lay: &Lay) -> FunArg {
        let lambda = matches!(q, Pipe::Apply(_)).then(|| Arc::new(Lambda::new(q.clone(), lay)));
        let var = match q {
            Pipe::Var(Slot::Local(n, _)) => Some(lay.slot(n)),
            _ => None,
        };
        FunArg { closed: super::fun::closed(q), lambda, var }
    }
}

/// How an argument is evaluated for its parameter: a value, a tuple, a function value.
#[derive(Clone, Copy)]
pub(crate) enum ArgKind {
    Plain,
    Tuple,
    Function,
}

impl ArgKind {
    pub(crate) fn of(t: &Ty) -> ArgKind {
        match t {
            Ty::Foreign(..) | Ty::Sum(_) | Ty::Rec(_) | Ty::Var(_) => ArgKind::Plain,
            Ty::Tuple(_) => ArgKind::Tuple,
            _ => ArgKind::Function,
        }
    }
}

macro_rules! code {
    (|$env:ident, $v:ident| $body:expr) => {{
        let count = Counted::new(Kind::Code);
        Arc::new(move |$env: &Run, $v: Value| {
            let _ = &count;
            $body
        }) as Code
    }};
}

macro_rules! expr_code {
    (|$env:ident, $v:ident| $body:expr) => {{
        let count = Counted::new(Kind::Code);
        Arc::new(move |$env: &Run, $v: &Value| {
            let _ = &count;
            $body
        }) as Expr
    }};
}

macro_rules! handed_code {
    (|$env:ident, $h:ident, $v:ident| $body:expr) => {{
        let count = Counted::new(Kind::Code);
        Arc::new(move |$env: &Run, $h: Option<&Value>, $v: Value| {
            let _ = &count;
            $body
        }) as Handed
    }};
}

/// `r`, or the error a nested run recorded, which comes first.
#[inline]
fn after(r: Result<Value, Error>) -> Result<Value, Error> {
    match failed() {
        Some(e) => Err(e),
        None => r,
    }
}

/// The code of the step `p`, its local variables in the slots of `lay`.
pub(crate) fn node(p: &Pipe, lay: &Lay) -> Code {
    super::exec::old_path("compile::node");
    if flows_not(p) {
        let f = unfilled(p, lay);
        return code!(|env, v| f(env, &v));
    }
    match p {
        Pipe::Lit(l) => {
            let l = l.clone();
            code!(|_env, _v| Ok(l.value()))
        }
        Pipe::Var(Slot::Global(i)) => {
            let i = *i;
            code!(|_env, _v| Ok(super::vars::value(i)))
        }
        Pipe::Var(Slot::Local(r, Holds::Value)) => {
            let (s, r) = (lay.slot(r), r.clone());
            code!(|env, _v| Ok(env.reg(s, &r)))
        }
        Pipe::Var(Slot::Local(n, Holds::Fn(t, cell))) if t.reads_given() => {
            let (s, n, f) = (lay.slot(n), n.clone(), Feed::new(cell));
            code!(|env, v| f.run(env, Last::Own(v), &|_, x| env.apply_var(s, &n, x)))
        }
        Pipe::Var(Slot::Local(n, Holds::Fn(..))) => {
            let (s, n) = (lay.slot(n), n.clone());
            code!(|env, _v| env.local(s, &n))
        }
        Pipe::Var(Slot::Param(i, _, cell)) => {
            let (i, f) = (*i, Feed::new(cell));
            code!(|env, v| match env.takes_value(i) {
                true => env.value_param(i, &v),
                false => f.run(env, Last::Own(v), &|_, x| env.run_param(i, x)),
            })
        }
        Pipe::Var(Slot::Given(k)) => {
            let k = *k;
            code!(|env, v| match env.given(k) {
                Value::Fn(c) => run_closure(env, &c, Last::Own(v)),
                x => Ok(x),
            })
        }
        Pipe::App(Fun::Builtin(b), args) if let Some(f) = super::eval::fast(b, args) => {
            let w = fast_word(f, args, lay);
            code!(|env, v| Ok(Value::Word(w(env, &v)?)))
        }
        Pipe::App(Fun::Builtin(b), args) => {
            let c = Built::new(b, Site::new(args, lay));
            match b.sig.gives_nothing() {
                true => code!(|env, v| {
                    c.fed(env, Last::Ref(&v), None)?;
                    Ok(v)
                }),
                false => code!(|env, v| c.fed(env, Last::Own(v), None)),
            }
        }
        Pipe::App(Fun::Def(c), args) if c.def.inline => {
            let call = InlineCall::new(c, Site::new(args, lay));
            code!(|env, v| call.step(env, v, None))
        }
        Pipe::App(Fun::Def(c), args) => {
            let call = DefCall::new(&c.def, Site::new(args, lay));
            match c.def.sig.gives_nothing() {
                true => code!(|env, v| {
                    call.run(env, Last::Ref(&v), None)?;
                    Ok(v)
                }),
                false => code!(|env, v| call.run(env, Last::Own(v), None)),
            }
        }
        Pipe::Seq(ps) => {
            let codes: Vec<Code> = ps.iter().map(|q| node(q, lay)).collect();
            match ps.iter().any(may_bind) {
                true => code!(|env, v| scoped(|| codes.iter().try_fold(v, |v, c| c(env, v)))),
                false => code!(|env, v| codes.iter().try_fold(v, |v, c| c(env, v))),
            }
        }
        Pipe::Choice(c) => match c.pick().map(|k| c.reading(k)) {
            Some(Ok(q)) => node(q, lay),
            _ => code!(|_env, _v| Err(Error::new("internal error: a reading the check did not pick"))),
        },
        Pipe::Apply(a) => {
            let a = ApplyCode::new(a, lay);
            code!(|env, v| a.step(env, v))
        }
        Pipe::Tuple(..) => {
            let t = tuple(p, lay);
            code!(|env, v| t(env, &v))
        }
        Pipe::Unpack(slots, e) => {
            let at: Vec<Option<usize>> = slots.iter().map(|x| if let Slot::Local(n, _) = x { Some(lay.slot(n)) } else { None }).collect();
            let (t, e) = (tuple(e, lay), e.clone());
            code!(|env, v| {
                let vs = super::eval::as_tuple(&e, t(env, &v)?)?;
                env.regs(|regs| {
                    let mut regs = regs.borrow_mut();
                    for (s, val) in at.iter().zip(vs.iter()) {
                        if let Some(s) = s {
                            regs.set(*s, val.clone());
                        }
                    }
                });
                Ok(v)
            })
        }
        Pipe::Bind(Slot::Global(i), e, cell) => {
            let (i, c, cell) = (*i, node(e, lay), cell.clone());
            code!(|env, v| {
                let val = scoped(|| c(env, v.clone()))?;
                super::vars::bind(i, env.conv(cell.joint().and_then(|j| j.convert.as_deref()), val)?);
                after(Ok(v))
            })
        }
        Pipe::Bind(Slot::Local(r, held), e, cell) => {
            let s = lay.slot(r);
            match held {
                Holds::Fn(..) if matches!(&**e, Pipe::Var(Slot::Param(..))) => {
                    let (f, cell) = (closure(e, lay), cell.clone());
                    code!(|env, v| {
                        let Value::Fn(c) = f(env, &Value::Nothing)? else { unreachable!("a function parameter's value") };
                        env.bind(s, Value::Fn(c.then(cell.joint().and_then(|j| j.convert.clone()))));
                        after(Ok(v))
                    })
                }
                Holds::Fn(t, _) if t.reads_given() && !super::ast::is_given(e) => {
                    let (l, cell) = (captured(e, lay), cell.clone());
                    code!(|env, v| {
                        let c = env.scope(|s| Closure::over(&l, s));
                        let val = Value::Fn(Closure { out: cell.joint().and_then(|j| j.convert.clone()), ..c });
                        env.bind(s, val);
                        after(Ok(v))
                    })
                }
                _ => {
                    let c = node(e, lay);
                    code!(|env, v| {
                        let val = scoped(|| c(env, v.clone()))?;
                        env.bind(s, val);
                        after(Ok(v))
                    })
                }
            }
        }
        Pipe::Bind(Slot::Param(..) | Slot::Given(_), ..) => unreachable!("a parameter is not assigned"),
        Pipe::Name(_) => code!(|_env, v| Ok(v)),
        Pipe::FnValue(_) => {
            let c = closure(p, lay);
            code!(|env, v| c(env, &v))
        }
    }
}

/// The code of the expression `e`: what it gives reading a value in place.
pub(crate) fn expr(e: &Pipe, lay: &Lay) -> Expr {
    super::exec::old_path("compile::expr");
    if flows_not(e) {
        return unfilled(e, lay);
    }
    match e {
        Pipe::Lit(l) => {
            let l = l.clone();
            expr_code!(|_env, _set| Ok(l.value()))
        }
        Pipe::Var(Slot::Global(i)) => {
            let i = *i;
            expr_code!(|_env, _set| Ok(super::vars::value(i)))
        }
        Pipe::Var(Slot::Local(r, Holds::Value)) => {
            let (s, r) = (lay.slot(r), r.clone());
            expr_code!(|env, _set| Ok(env.reg(s, &r)))
        }
        Pipe::App(Fun::Builtin(b), args) if let Some(f) = super::eval::fast(b, args) => {
            let w = fast_word(f, args, lay);
            expr_code!(|env, set| Ok(Value::Word(w(env, set)?)))
        }
        Pipe::App(Fun::Builtin(b), args) if !b.sig.gives_nothing() => {
            let c = Built::new(b, Site::new(args, lay));
            expr_code!(|env, set| c.fed(env, Last::Ref(set), None))
        }
        Pipe::App(Fun::Def(c), args) if c.def.inline && !c.def.sig.gives_nothing() => {
            let call = InlineCall::new(c, Site::new(args, lay));
            expr_code!(|env, set| call.call(env, Last::Ref(set), None))
        }
        Pipe::App(Fun::Def(c), args) if !c.def.inline && !c.def.sig.gives_nothing() => {
            let call = DefCall::new(&c.def, Site::new(args, lay));
            expr_code!(|env, set| call.run(env, Last::Ref(set), None))
        }
        Pipe::Apply(a) => {
            let a = ApplyCode::new(a, lay);
            expr_code!(|env, set| a.step(env, set.clone()))
        }
        Pipe::Seq(ps) => {
            let codes: Vec<Code> = ps.iter().map(|q| node(q, lay)).collect();
            let scope = ps.iter().any(may_bind);
            expr_code!(|env, set| {
                let run = || codes.iter().try_fold(set.clone(), |v, c| c(env, v));
                if scope { scoped(run) } else { run() }
            })
        }
        Pipe::Var(Slot::Local(n, Holds::Fn(t, cell))) if t.reads_given() => {
            let (s, n, f) = (lay.slot(n), n.clone(), Feed::new(cell));
            expr_code!(|env, set| f.run(env, Last::Ref(set), &|_, x| env.apply_var(s, &n, x)))
        }
        Pipe::Var(Slot::Given(k)) => {
            let k = *k;
            expr_code!(|env, set| match env.given(k) {
                Value::Fn(c) => run_closure(env, &c, Last::Ref(set)),
                v => Ok(v),
            })
        }
        Pipe::Var(Slot::Local(n, Holds::Fn(..))) => {
            let (s, n) = (lay.slot(n), n.clone());
            expr_code!(|env, _set| env.local(s, &n))
        }
        Pipe::Name(_) => expr_code!(|_env, set| Ok(set.clone())),
        Pipe::Tuple(..) => tuple(e, lay),
        Pipe::FnValue(_) => closure(e, lay),
        e => {
            let c = node(e, lay);
            match may_bind(e) {
                true => expr_code!(|env, set| scoped(|| c(env, set.clone()))),
                false => expr_code!(|env, set| c(env, set.clone())),
            }
        }
    }
}

/// The code of the tuple or function value `p` gives: a tuple, a variable that holds one, a
/// call of a function that gives one, or steps that end in one.
pub(crate) fn tuple(p: &Pipe, lay: &Lay) -> Expr {
    super::exec::old_path("compile::tuple");
    if flows_not(p) {
        return unfilled(p, lay);
    }
    match p {
        Pipe::Tuple(ps, cell) => {
            enum Position {
                Function(Arc<Lambda>),
                Value(Expr),
            }
            let at: Vec<Position> = ps.iter().map(|(q, t)| match t {
                Ty::Fn(..) => Position::Function(captured(q, lay)),
                _ => Position::Value(tuple(q, lay)),
            }).collect();
            let cell = cell.clone();
            expr_code!(|env, set| {
                let mut err = None;
                let vs: Rc<[Value]> = at.iter().enumerate().map(|(i, x)| match x {
                    Position::Function(l) => Value::Fn(Closure { out: cell.wrap_arc(i), ..env.scope(|s| Closure::over(l, s)) }),
                    Position::Value(c) => c(env, set).unwrap_or_else(|e| {
                        err.get_or_insert(e);
                        Value::Nothing
                    }),
                }).collect();
                match err {
                    Some(e) => Err(e),
                    None => Ok(Value::Tuple(vs)),
                }
            })
        }
        Pipe::Var(Slot::Local(n, _)) => {
            let (s, n) = (lay.slot(n), n.clone());
            expr_code!(|env, _set| env.local(s, &n))
        }
        Pipe::Var(Slot::Given(k)) => {
            let k = *k;
            expr_code!(|env, _set| Ok(env.given(k)))
        }
        Pipe::Apply(a) => {
            let a = ApplyCode::new(a, lay);
            expr_code!(|env, set| a.step(env, set.clone()))
        }
        Pipe::App(Fun::Def(c), args) if c.def.inline => {
            let call = InlineCall::new(c, Site::new(args, lay));
            expr_code!(|env, set| call.call(env, Last::Ref(set), None))
        }
        Pipe::App(Fun::Def(c), args) if written_at(&c.def, args).is_some() => {
            let call = DefCall::new(&c.def, Site::new(args, lay));
            expr_code!(|env, set| call.run(env, Last::Ref(set), None))
        }
        Pipe::App(Fun::Def(c), args) => {
            let call = TupleDef::new(&c.def, Site::new(args, lay));
            expr_code!(|env, set| call.run(env, set, None))
        }
        Pipe::Seq(_) => {
            let c = node(p, lay);
            expr_code!(|env, set| c(env, set.clone()))
        }
        p => expr(p, lay),
    }
}

/// The code of the function value the term `p` stands for: a function variable's, an argument given's or a parameter's, a call with parameters left, the
/// one a step gives, or `p` on the value it is given.
fn closure(p: &Pipe, lay: &Lay) -> Expr {
    match p {
        Pipe::Var(Slot::Local(n, Holds::Fn(..))) => {
            let (s, n) = (lay.slot(n), n.clone());
            expr_code!(|env, _set| Ok(Value::Fn(env.local_closure(s, &n))))
        }
        Pipe::Var(Slot::Given(k)) => {
            let k = *k;
            expr_code!(|env, _set| match env.given(k) {
                Value::Fn(c) => Ok(Value::Fn(c)),
                _ => unreachable!("argument {k} is no function value"),
            })
        }
        Pipe::Var(Slot::Param(i, ..)) => {
            let i = *i;
            expr_code!(|env, _set| Ok(Value::Fn(env.param_closure(i)?)))
        }
        Pipe::Apply(a) if matches!(a.head, Head::Call { .. }) && !a.takes_previous => {
            let l = Arc::new(Lambda::new(p.clone(), lay));
            expr_code!(|env, _set| Ok(Value::Fn(env.scope(|s| Closure::over(&l, s)))))
        }
        p if super::elab::gives_fn(p).is_some() => {
            let (t, p) = (tuple(p, lay), p.clone());
            expr_code!(|env, _set| match t(env, &Value::Nothing)? {
                Value::Fn(c) => Ok(Value::Fn(c)),
                v => Err(super::eval::no_function(&p, &v)),
            })
        }
        p => {
            let l = captured(p, lay);
            expr_code!(|env, _set| Ok(Value::Fn(env.scope(|s| Closure::over(&l, s)))))
        }
    }
}

/// The code of the function value of the step `p` no junction fills (`flows_not`).
fn unfilled(p: &Pipe, lay: &Lay) -> Expr {
    let l = match p {
        Pipe::App(..) => captured(&p.fed_whole(), lay),
        Pipe::Apply(_) => Arc::new(Lambda::new(p.clone(), lay)),
        p => return closure(p, lay),
    };
    expr_code!(|env, _set| Ok(Value::Fn(env.scope(|s| Closure::over(&l, s)))))
}

/// The function value's term a closure over `p` runs: a step the value it is given fills
/// takes that value whole, not one parameter after another (`(f (1, 2))` with `add` for
/// `f:(num, num)->num` is `(1, 2) | add`).
fn captured(p: &Pipe, lay: &Lay) -> Arc<Lambda> {
    match p {
        Pipe::Apply(a) if a.filled() => Arc::new(Lambda::new(Pipe::Seq(vec![p.clone()]), lay)),
        p => Arc::new(Lambda::new(p.clone(), lay)),
    }
}

/// The code of the expression `e` of a type carried as a word, a condition too.
pub(crate) fn word(e: &Pipe, lay: &Lay) -> Word {
    super::exec::old_path("compile::word");
    let count = Counted::new(Kind::Code);
    match e {
        Pipe::Lit(Lit::Word(n)) => {
            let n = *n;
            Arc::new(move |_, _| {
                let _ = &count;
                Ok(n)
            })
        }
        Pipe::App(Fun::Builtin(b), args) if let Some(f) = super::eval::fast(b, args) => fast_word(f, args, lay),
        Pipe::Var(Slot::Local(r, Holds::Value)) => {
            let (s, r) = (lay.slot(r), r.clone());
            Arc::new(move |env, _| {
                let _ = &count;
                env.reg_word(s, &r)
            })
        }
        Pipe::Var(Slot::Global(i)) => {
            let (i, e) = (*i, e.clone());
            Arc::new(move |_, _| {
                let _ = &count;
                match super::vars::value(i) {
                    Value::Word(n) => Ok(n),
                    v => Err(no_word(&e, &v)),
                }
            })
        }
        e => {
            let (x, e) = (expr(e, lay), e.clone());
            Arc::new(move |env, set| {
                let _ = &count;
                match x(env, set)? {
                    Value::Word(n) => Ok(n),
                    v => Err(no_word(&e, &v)),
                }
            })
        }
    }
}

/// The code of the argument `q` as the value of a parameter evaluated as `kind` says.
pub(crate) fn arg(q: &Pipe, kind: ArgKind, lay: &Lay) -> Expr {
    super::exec::old_path("compile::arg");
    match (kind, q) {
        (_, Pipe::Var(Slot::Global(_))) => expr(q, lay),
        (ArgKind::Plain, Pipe::Var(Slot::Given(k))) => {
            let k = *k;
            expr_code!(|env, _set| Ok(env.given(k)))
        }
        (ArgKind::Plain, q) => expr(q, lay),
        (ArgKind::Tuple, q) => tuple(q, lay),
        (ArgKind::Function, q) => closure(q, lay),
    }
}

/// How a node is fed the value that flows to it: as it is where its cell's joint is plain,
/// else through the joint (`joined`).
struct Feed {
    cell: Cell,
    plain: bool,
}

impl Feed {
    fn new(cell: &Cell) -> Feed {
        Feed { cell: cell.clone(), plain: cell.joint().is_none_or(|j| j.plain) }
    }

    #[inline]
    fn run(&self, env: &Run, x: Last, f: &dyn Fn(Option<&Value>, Last) -> Result<Value, Error>) -> Result<Value, Error> {
        match self.plain {
            true => f(None, x),
            false => joined(env, self.cell.joint().expect("the joint of a site fed through one"), x, f),
        }
    }
}

/// A call of a built-in as code: fed the value of its last parameter as the check decided,
/// its last parameter where written evaluated on that value first.
struct Built {
    b: BuiltinRef,
    site: Arc<Site>,
    how: How,
    /// Fed as it is, without a junction or a `@convert`.
    plain: bool,
    /// The arguments it evaluates, up to the last (`Builtin::values_end`).
    values: usize,
    /// Its number among the calls whose values a run may keep (`eval::Kept`).
    kept: Option<u64>,
    last: Option<Expr>,
    in_place: Option<Word>,
}

static SITES: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// How a built-in runs on the values of its value arguments and of its last parameter.
enum How {
    Native(NativeFn),
    /// A native function with constraints, and the dictionaries its call passes where the check
    /// made them once.
    Where(NativeFn, Option<Arc<[Dict]>>),
    /// A method by its place in its trait, whether its call writes every operand, and the
    /// dictionaries.
    Method(usize, bool, Option<Arc<[Dict]>>),
    /// A `case`, the code of the value it takes apart where written, and in tail position the
    /// code of its branches there.
    Case(Arc<Cases>, Option<Expr>, Option<Box<[Code]>>),
    /// In tail position, a native function that gives which `@tail` parameter to call on what
    /// (`NativeFn::with_tail`), the dictionaries where it has constraints, and the code there of the
    /// arguments of those parameters.
    Tail(Arc<Choose>, Option<Option<Arc<[Dict]>>>, Box<[Option<Code>]>),
    Operator(&'static str),
    Missing(&'static str),
    /// Declared by a library without code (`Library::declared`).
    Declared(&'static str),
}

impl Built {
    fn new(b: &BuiltinRef, site: Arc<Site>) -> Built {
        let (args, lay) = (&site.args, &site.lay);
        let built = || args.cell.dicts().and_then(|d| d.built.clone());
        let how = match &b.imp {
            Impl::Native(f) | Impl::Unstructural(f) if b.constrained => How::Where(f.clone(), built()),
            Impl::Native(f) | Impl::Unstructural(f) => How::Native(f.clone()),
            Impl::Method(m) => How::Method(*m, b.sig.last.is_none(), built()),
            Impl::Case(c) => {
                let n = c.branches.len();
                How::Case(c.clone(), (c.nothing && args.len() > n).then(|| expr(&args[n], lay)), None)
            }
            Impl::Operator(_) => How::Operator(b.name),
            Impl::Missing => How::Missing(b.name),
            Impl::Declared => How::Declared(b.name),
        };
        let written = super::flow::written_last_at(b, args).filter(|_| !b.sig.gives_nothing());
        let last = written.map(|k| expr(&args[k], lay));
        let in_place = match written {
            None => super::eval::in_place(b, args).map(|f| fast_word(f, args, lay)),
            Some(_) => None,
        };
        let values = b.values_end(written.unwrap_or(args.len()));
        Built {
            b: b.clone(),
            how,
            plain: args.cell.joint().is_none_or(|j| j.plain),
            values,
            kept: (values > 0 && super::eval::may_keep(b, args, values)).then(|| SITES.fetch_add(1, std::sync::atomic::Ordering::Relaxed)),
            last,
            in_place,
            site,
        }
    }

    /// The call `site` of `b` in tail position of the body of `t`'s def: a `case`, or a built-in
    /// that calls one of its `@tail` parameters, fed as it is; its branches or those parameters'
    /// arguments made in tail position too.
    fn tail(b: &BuiltinRef, args: &Args, lay: &Lay, t: &Tail) -> Option<Built> {
        if !tail_builtin(b, args) {
            return None;
        }
        let mut c = Built::new(b, Site::new(args, lay));
        let choose = match &b.imp {
            Impl::Native(f) | Impl::Unstructural(f) => f.choose(),
            _ => None,
        };
        match (&mut c.how, choose) {
            (How::Case(cases, _, tails), _) => *tails = Some((0..cases.branches.len()).map(|i| tail_node(&args[i], lay, t)).collect()),
            (_, Some(choose)) => {
                let tail = |i: usize| b.sig.param(i).is_some_and(|p| p.tail) && args.cell.wrap(i).is_none();
                let codes = (0..args.len()).map(|i| tail(i).then(|| tail_node(&args[i], lay, t))).collect();
                let built = b.constrained.then(|| args.cell.dicts().and_then(|d| d.built.clone()));
                c.how = How::Tail(choose.clone(), built, codes);
            }
            _ => return None,
        }
        Some(c)
    }

    /// What the call gives fed `x`, its arguments reading `handed` where the value an
    /// application was handed is theirs.
    #[inline(always)]
    fn fed(&self, env: &Run, x: Last, handed: Option<&Value>) -> Result<Value, Error> {
        let Some(last) = &self.last else {
            return after(self.feed(env, x, |read, y| self.call(env, read.or(handed), y)));
        };
        let x = x.get();
        let l = Last::Own(last(env, x)?);
        if self.values == 0 {
            return after(self.feed(env, l, |_, y| self.on(env, &[], y)));
        }
        let r = self.with_values(env, Some(x), l, |vs, l| self.feed(env, l, |_, y| self.on(env, vs, y)));
        after(r.and_then(|r| r))
    }

    /// `f` on `x`, through the junction and the `@convert` the call's cell holds where it is not
    /// `plain`.
    #[inline]
    fn feed(&self, env: &Run, x: Last, f: impl Fn(Option<&Value>, Last) -> Result<Value, Error>) -> Result<Value, Error> {
        match self.plain {
            true => f(None, x),
            false => joined(env, self.site.cell.joint().expect("the joint of a site fed through one"), x, &f),
        }
    }

    /// The call on the value `x` of its last parameter, its arguments reading
    /// `read`, else `x`.
    #[inline]
    fn call(&self, env: &Run, read: Option<&Value>, x: Last) -> Result<Value, Error> {
        if let Some(w) = &self.in_place {
            return Ok(Value::Word(w(env, x.get())?));
        }
        match self.values {
            0 => self.on(env, &[], x),
            _ => self.with_values(env, read, x, |vs, x| self.on(env, vs, x))?,
        }
    }

    #[inline]
    fn with_values<'i, R>(&self, env: &Run, x: Option<&Value>, last: Last<'i>, f: impl FnOnce(&[Value], Last<'i>) -> R) -> Result<R, Error> {
        super::eval::values_at(env, &self.b, &self.site, self.values, self.kept, x, last, f)
    }

    /// The built-in run on the values `vs` and `x`.
    fn on(&self, env: &Run, vs: &[Value], x: Last) -> Result<Value, Error> {
        let args = &self.site;
        let dicts = |built: &Option<Arc<[Dict]>>| match built {
            Some(ds) => ds.clone(),
            None => env.call_dicts(args).expect("the dictionaries of a call the check wrote"),
        };
        match &self.how {
            How::Native(f) => f.call(&Call::new(args, vs, env), x),
            How::Where(f, built) => {
                let c = Call::new(args, vs, env);
                env.with_state(Rc::new(WhereDicts(dicts(built))), || f.call(&c, x))
            }
            How::Method(m, operands, built) => {
                let d: &Dict = &dicts(built)[0];
                // A call of an operator writes every operand; a dictionary takes the last as its
                // last parameter.
                match (operands, vs.split_last()) {
                    (true, Some((y, xs))) => d.run(*m, args, xs, Last::Ref(y), env),
                    _ => d.run(*m, args, vs, x, env),
                }
            }
            How::Tail(choose, built, codes) => {
                let built = built.as_ref().map(|b| dicts(b));
                tail_on(env, args, vs, x, &**choose, built, codes)
            }
            How::Case(c, taken, tails) => {
                let n = c.branches.len();
                let x = match taken {
                    Some(e) => env.conv(args.cell.wrap(n), e(env, x.get())?)?,
                    None => x.value(),
                };
                let Value::Sum(t, carried) = &x else {
                    return Err(Error::new("internal error: case takes apart a value of no sum"));
                };
                let bs = &c.branches;
                let i = bs.iter().position(|b| b.tag == Some(*t)).or_else(|| bs.iter().position(|b| b.tag.is_none())).expect("a branch for each tag");
                let run = match tails {
                    Some(t) => &t[i],
                    None => args.code(i),
                };
                match bs[i].form {
                    Form::Carried => run(env, carried.as_deref().cloned().expect("a tag that carries a value")),
                    Form::Bare => run(env, Value::Nothing),
                    Form::Whole => run(env, x.clone()),
                }
            }
            How::Operator(name) => unreachable!("{name} is evaluated in place (fast_word)"),
            How::Missing(name) => unreachable!("{name} is not implemented"),
            How::Declared(name) => Err(Error::new(format!("{name} is declared without code, which a program read to be lowered does not run"))),
        }
    }
}

/// Whether the call `args` of `b` in tail position makes its branches or the arguments of its
/// `@tail` parameters in tail position too: a `case` or a built-in with `@tail` parameters, fed
/// as it is, giving a value, not run in place.
pub(crate) fn tail_builtin(b: &BuiltinRef, args: &Args) -> bool {
    let plain = args.cell.joint().is_none_or(|j| j.plain);
    if !plain || b.sig.gives_nothing() || super::eval::fast(b, args).is_some() {
        return false;
    }
    let written = super::flow::written_last_at(b, args).is_some();
    if !written && super::eval::in_place(b, args).is_some() {
        return false;
    }
    matches!(b.imp, Impl::Case(_)) || b.sig.params.iter().any(|p| p.tail)
}

/// The call `args` of a built-in made by `NativeFn::with_tail` on the values `vs` and `x`, in tail
/// position: the parameter it chooses run by its code there (`codes`), else as `Call::run` runs
/// it.
#[inline(never)]
fn tail_on(env: &Run, args: &Arc<Site>, vs: &[Value], x: Last, choose: &Choose, dicts: Option<Arc<[Dict]>>, codes: &[Option<Code>]) -> Result<Value, Error> {
    let c = Call::new(args, vs, env);
    let (i, v) = match dicts {
        None => choose(&c, x)?,
        Some(ds) => env.with_state(Rc::new(WhereDicts(ds)), || choose(&c, x))?,
    };
    if let Some(e) = failed() {
        return Err(e);
    }
    match codes.get(i) {
        Some(Some(code)) => code(env, v),
        _ => super::eval::run_arg(args, i, v, env),
    }
}

/// The function a call of one that is not `@inline` runs: the definition at its place in the
/// program run (`Def::late`), else the one it was read with.
enum Target {
    Slot(usize, String, String),
    Def(Arc<Def>),
}

impl Target {
    fn new(d: &Arc<Def>) -> Target {
        match d.slot.filter(|_| d.late()) {
            Some(i) => Target::Slot(i, d.name.clone(), d.module.clone()),
            None => Target::Def(d.clone()),
        }
    }

    #[inline]
    fn def<'e>(&'e self, env: &'e Run) -> &'e Arc<Def> {
        match self {
            Target::Slot(i, name, module) => env.passes.def_at(*i, name, module),
            Target::Def(d) => d,
        }
    }
}

/// A call of a function that is not `@inline` as code: fed as the check decided, its last
/// parameter where written and then its value arguments evaluated first.
struct DefCall {
    target: Target,
    site: Arc<Site>,
    plain: bool,
    /// The last parameter written: its position, its code, and the call of the arguments before it.
    last: Option<(usize, Expr, Arc<Site>)>,
    /// In tail position of the body of a def: that def (`Tail::me`), and whether the call passes
    /// on each function parameter as it is (`Tail::through`).
    tail: Option<(usize, bool)>,
}

/// How a call of a def is made once its arguments are evaluated: `Run::run_def`, or
/// `Run::tail_def`.
trait MakeCall: Fn(&Arc<Def>, &Arc<Site>, Option<&[Value]>, Value, Option<&Value>) -> Result<Value, Error> {}
impl<F: Fn(&Arc<Def>, &Arc<Site>, Option<&[Value]>, Value, Option<&Value>) -> Result<Value, Error>> MakeCall for F {}

impl DefCall {
    fn new(d: &Arc<Def>, site: Arc<Site>) -> DefCall {
        let last = written_at(d, &site).map(|k| (k, expr(&site[k], &site.lay), site.part(k)));
        let plain = site.cell.joint().is_none_or(|j| j.plain);
        DefCall { target: Target::new(d), site, plain, last, tail: None }
    }

    /// The call `site` of `d`, the def whose body `t` is in, in tail position there.
    fn tail_of(d: &Arc<Def>, site: Arc<Site>, t: &Tail) -> DefCall {
        let through = t.through(d, &site);
        DefCall { tail: Some((t.me(), through)), ..DefCall::new(d, site) }
    }

    /// What the call gives fed `v`, its arguments reading `handed` where the value an
    /// application was handed is theirs.
    #[inline(always)]
    fn run(&self, env: &Run, v: Last, handed: Option<&Value>) -> Result<Value, Error> {
        let d = self.target.def(env);
        let Some((k, last, own)) = &self.last else {
            return self.feed(env, v, |read, x| env.run_def(d, &self.site, None, x.value(), read.or(handed)));
        };
        let v = v.get();
        let l = last(env, v)?;
        super::eval::arg_values(env, &d.sig.params, &self.site, *k, handed.unwrap_or(v), |vals| match self.plain {
            true => env.run_def(d, own, Some(vals), l, handed),
            false => self.feed(env, Last::Own(l), |read, x| env.run_def(d, own, Some(vals), x.value(), read.or(handed))),
        })?
    }

    /// `run` in tail position: where the call is of the def whose body runs, that body's run
    /// makes it in place (`Run::tail_def`).
    fn tail(&self, env: &Run, v: Last, handed: Option<&Value>) -> Result<Value, Error> {
        let d = self.target.def(env);
        match self.tail {
            Some((me, through)) if Arc::as_ptr(d) as usize == me && d.out.is_none() => {
                self.make(env, d, v, handed, |d, site, vals, x, read| env.tail_def(d, site, vals, x, read, through))
            }
            _ => self.make(env, d, v, handed, |d, site, vals, x, read| env.run_def(d, site, vals, x, read)),
        }
    }

    /// `run`, the call made by `call`.
    fn make(&self, env: &Run, d: &Arc<Def>, v: Last, handed: Option<&Value>, call: impl MakeCall) -> Result<Value, Error> {
        let Some((k, last, own)) = &self.last else {
            return self.feed(env, v, |read, x| call(d, &self.site, None, x.value(), read.or(handed)));
        };
        let v = v.get();
        let l = last(env, v)?;
        super::eval::arg_values(env, &d.sig.params, &self.site, *k, handed.unwrap_or(v), |vals| match self.plain {
            true => call(d, own, Some(vals), l, handed),
            false => self.feed(env, Last::Own(l), |read, x| call(d, own, Some(vals), x.value(), read.or(handed))),
        })?
    }

    /// The call whose arguments are the parameters of an application in order, the last
    /// written, run on the values `more` and `last` that fill them (`ApplyCode::direct`).
    fn run_given(&self, env: &Run, more: Vec<Value>, last: Value, handed: Option<&Value>) -> Result<Value, Error> {
        let d = self.target.def(env);
        let (_, _, own) = self.last.as_ref().expect("a call with its last parameter written");
        let mut vals = more;
        for (i, v) in vals.iter_mut().enumerate() {
            if super::eval::value_param(&d.sig.params, i).is_some() {
                *v = env.conv(self.site.cell.wrap(i), std::mem::replace(v, Value::Nothing))?;
            }
        }
        self.feed(env, Last::Own(last), |read, x| env.run_def(d, own, Some(&vals), x.value(), read.or(handed)))
    }

    #[inline]
    fn feed(&self, env: &Run, x: Last, f: impl Fn(Option<&Value>, Last) -> Result<Value, Error>) -> Result<Value, Error> {
        match self.plain {
            true => f(None, x),
            false => joined(env, self.site.cell.joint().expect("the joint of a site fed through one"), x, &f),
        }
    }
}

/// A call of a function that is not `@inline` and gives a tuple or a function value, read as
/// a value: its body's value in a run of its own, fed what it reads.
struct TupleDef {
    target: Target,
    site: Arc<Site>,
    /// In tail position of the body of a def, that def (`Tail::me`).
    tail: Option<usize>,
}

impl TupleDef {
    fn new(d: &Arc<Def>, site: Arc<Site>) -> TupleDef {
        TupleDef { target: Target::new(d), site, tail: None }
    }

    fn run(&self, env: &Run, set: &Value, handed: Option<&Value>) -> Result<Value, Error> {
        let d = self.target.def(env);
        if self.tail.is_some_and(|me| Arc::as_ptr(d) as usize == me) {
            return env.tail_tuple_def(d, &self.site, set, handed);
        }
        let run = env.call_env(d, &self.site, set, handed);
        // `bind_args` records the error of an argument; the body's code does not look for it.
        failed().map_or(Ok(()), Err)?;
        env.deeper(|| d.name.clone(), || d.frame().scope(|| d.value_code()(&run, set)))
    }
}

/// A call of an `@inline` function as code, made once for the arguments it is written with: its
/// copy of the body (`defs::Call::body`) runs in the caller's run, its parameters read from a
/// frame of those arguments (`Run::in_frame`), or put in place where that is the same
/// (`defs::Call::direct`).
pub(crate) struct InlineCall {
    c: Arc<super::defs::Call>,
    site: Arc<Site>,
    /// It gives nothing: a step of it passes on the value it is given.
    nothing: bool,
    plain: bool,
    written: Option<Written>,
    /// The number of arguments the body runs with.
    given: usize,
    /// Made where it first runs.
    whole: OnceLock<Whole>,
}

/// The last parameter of an `@inline` call written.
struct Written {
    at: usize,
    code: Expr,
    /// The call is fed before it is evaluated (an operator's, `eval::infix`).
    infix: bool,
    /// The call of the arguments before it.
    own: Arc<Site>,
    /// Those of them for value parameters are values already (`eval::values_done`); else the
    /// call evaluates them first.
    done: bool,
}

/// How an `@inline` call runs on the value it is fed, its arguments given.
enum Whole {
    /// The last parameter, written among the others, left to the value it is fed.
    LastGiven(Box<Whole>),
    /// Steps in the caller's sequence, in a frame of the function's call where it has one.
    Steps(Option<Arc<Def>>, Vec<Code>),
    /// A body that gives a value: its first steps, then the value of its last.
    Value(Option<Arc<Def>>, Vec<Code>, Expr),
    Failed(String),
}

/// What the frame of an `@inline` call holds besides its arguments: the values of the value
/// arguments where the call evaluated them first, and the value the call is given for the
/// parameter after them.
#[derive(Clone, Copy, Default)]
pub(crate) struct FrameValues<'v> {
    pub(crate) vals: Option<&'v [Value]>,
    pub(crate) extra: Option<&'v Value>,
}

impl InlineCall {
    pub(crate) fn new(c: &Arc<super::defs::Call>, site: Arc<Site>) -> InlineCall {
        let d = &c.def;
        let written = written_at(d, &site).map(|k| Written {
            at: k,
            code: expr(&site[k], &site.lay),
            infix: super::eval::infix(d),
            own: site.part(k),
            done: super::eval::values_done(&d.sig.params, &site[..k]),
        });
        let given = written.as_ref().map_or(site.len(), |w| w.at);
        let plain = site.cell.joint().is_none_or(|j| j.plain);
        InlineCall { c: c.clone(), nothing: d.sig.gives_nothing(), plain, written, given, whole: OnceLock::new(), site }
    }

    /// The call `site` of `c` in tail position of the body of `t`'s def, fed as it is: its body
    /// made there, in tail position too.
    fn tail(c: &Arc<super::defs::Call>, site: Arc<Site>, t: &Tail) -> Option<InlineCall> {
        let call = InlineCall::new(c, site);
        if !call.plain {
            return None;
        }
        let (direct, at) = match &call.written {
            None => (Some(&call.site[..]), &call.site),
            Some(w) => (w.done.then_some(&call.site[..w.at]), &w.own),
        };
        let w = whole(&call.c, call.given, direct, &call.site.lay, Some((t, at)));
        let _ = call.whole.set(w);
        Some(call)
    }

    /// How it runs given its arguments, `direct` those it may put in place.
    #[inline]
    fn body(&self, direct: Option<&[Pipe]>) -> &Whole {
        self.whole.get_or_init(|| whole(&self.c, self.given, direct, &self.site.lay, None))
    }

    /// The step of the call on `v`.
    #[inline]
    pub(crate) fn step(&self, env: &Run, v: Value, handed: Option<&Value>) -> Result<Value, Error> {
        match self.nothing {
            true => {
                self.call(env, Last::Ref(&v), handed)?;
                Ok(v)
            }
            false => self.call(env, Last::Own(v), handed),
        }
    }

    /// What the call gives fed `v`, its arguments reading `handed` where the value an
    /// application was handed is theirs.
    pub(crate) fn call(&self, env: &Run, v: Last, handed: Option<&Value>) -> Result<Value, Error> {
        let site = &self.site;
        let Some(w) = &self.written else {
            return self.feed(env, v, |read, x| self.body(Some(site)).run(env, site, x.value(), read.or(handed), FrameValues::default()));
        };
        // An operator's operands read the value before the `@convert` that made the one it is fed.
        let written = |v: &Value, read: &Value, fed: bool| -> Result<Value, Error> {
            let l = (w.code)(env, v)?;
            let body = self.body(w.done.then_some(&site[..w.at]));
            let run = |given: FrameValues| match fed {
                true => self.feed(env, Last::Own(l), |r, x| body.run(env, &w.own, x.value(), r.or(handed), given)),
                false => body.run(env, &w.own, l, handed, given),
            };
            match w.done {
                true => run(FrameValues::default()),
                false => super::eval::arg_values(env, &self.c.def.sig.params, site, w.at, read, |vals| run(FrameValues { vals: Some(vals), extra: None }))?,
            }
        };
        match w.infix && !self.nothing {
            true => self.feed(env, v, |read, x| written(x.get(), read.or(handed).unwrap_or(x.get()), false)),
            false => written(v.get(), handed.unwrap_or(v.get()), !w.infix),
        }
    }

    /// The call run on `x`: the run of a `@junction` or `@convert` the check chose.
    pub(crate) fn whole(&self, env: &Run, x: Value) -> Result<Value, Error> {
        self.body(Some(&self.site)).run(env, &self.site, x, None, FrameValues::default())
    }

    #[inline]
    fn feed(&self, env: &Run, x: Last, f: impl Fn(Option<&Value>, Last) -> Result<Value, Error>) -> Result<Value, Error> {
        match self.plain {
            true => f(None, x),
            false => joined(env, self.site.cell.joint().expect("the joint of a site fed through one"), x, &f),
        }
    }
}

/// How the call `c` runs given `n` arguments, those in `direct` where it may put them in place;
/// in tail position of the body of a def where `tail` gives it, with the call as it runs (`site`).
fn whole(c: &Arc<super::defs::Call>, n: usize, direct: Option<&[Pipe]>, lay: &Lay, tail: Option<(&Tail, &Arc<Site>)>) -> Whole {
    let d = &c.def;
    if n + 1 == d.params.len() && !d.step() {
        let all = vec![super::ast::given_value(); n + 1];
        return match c.with_args(&all) {
            Ok(c) => Whole::LastGiven(Box::new(whole(&Arc::new(c), n + 1, None, lay, tail))),
            Err(e) => Whole::Failed(e),
        };
    }
    let direct = direct.and_then(|a| c.direct(a));
    let frame = direct.is_none().then(|| d.clone());
    let body = direct.unwrap_or(&c.body);
    // In a frame, the parameters the body reads are the call's.
    let inner;
    let tail = match tail {
        Some((t, site)) if direct.is_none() => {
            inner = Tail { inline: Some(InlineAt { def: d.clone(), site: site.clone(), outer: t }), ..t.clone() };
            Some(&inner)
        }
        t => t.map(|(t, _)| t),
    };
    if d.expr || d.gives().is_some() {
        let (binds, last) = match &**body {
            Pipe::Seq(ps) if direct.is_none() && d.has_names() => ps.split_last().map(|(l, b)| (b, l)).expect("a body"),
            b => (&[][..], b),
        };
        let given = match (d.expr, tail) {
            (true, None) => expr(last, lay),
            (false, None) => tuple(last, lay),
            (true, Some(t)) => tail_expr(last, lay, t),
            (false, Some(t)) => tail_tuple(last, lay, t),
        };
        return Whole::Value(frame, binds.iter().map(|q| node(q, lay)).collect(), given);
    }
    let ps = match &**body {
        Pipe::Seq(ps) => &ps[..],
        b => std::slice::from_ref(b),
    };
    let steps = ps.iter().enumerate().map(|(i, q)| match tail {
        Some(t) if i + 1 == ps.len() => tail_node(q, lay, t),
        _ => node(q, lay),
    });
    Whole::Steps(frame, steps.collect())
}

impl Whole {
    /// The run on `x` of the call `site`, its parameters reading `read` where it was handed one
    /// and taking what `given` holds.
    fn run(&self, env: &Run, site: &Arc<Site>, x: Value, read: Option<&Value>, given: FrameValues) -> Result<Value, Error> {
        match self {
            Whole::LastGiven(w) => w.run(env, site, Value::Nothing, None, FrameValues { extra: Some(&x), ..given }),
            Whole::Steps(None, codes) => codes.iter().try_fold(x, |v, c| c(env, v)),
            Whole::Steps(Some(d), codes) => env.in_frame(d, site, read, given, || codes.iter().try_fold(x, |v, c| c(env, v))),
            Whole::Value(frame, binds, last) => {
                let run = || -> Result<Value, Error> {
                    for b in binds {
                        b(env, x.clone())?;
                    }
                    last(env, &x)
                };
                let out = match frame {
                    None => scoped(run),
                    Some(d) => env.in_frame(d, site, read, given, || scoped(run)),
                };
                failed().map_or(out, Err)
            }
            Whole::Failed(e) => Err(Error::new(e.clone())),
        }
    }
}

/// An application as code: a call with parameters left, the previous step's
/// output given for them where it takes it, or a function value given arguments.
struct ApplyCode {
    a: Arc<Apply>,
    feed: Feed,
    head: ApplyHead,
    /// Where the call is of a function that is not `@inline` and has no function parameter,
    /// written with its parameters in order, the last written: that call, run on the values
    /// that fill them, and whether its arguments read the value the application is handed.
    direct: Option<(DefCall, bool)>,
    /// `Apply::applied_param`.
    param: Option<usize>,
}

enum ApplyHead {
    /// The function value of the call with its parameters left.
    Call(Arc<Lambda>),
    /// The code of the function value applied and of the arguments written for it.
    Value(Expr, Vec<Expr>),
}

impl ApplyCode {
    fn new(a: &Arc<Apply>, lay: &Lay) -> ApplyCode {
        let head = match &a.head {
            Head::Call { .. } => ApplyHead::Call(Arc::new(Lambda::new(Pipe::Apply(a.clone()), lay))),
            Head::Value(f, args) => ApplyHead::Value(closure(f, lay), args.iter().map(|(q, t)| arg(q, ArgKind::of(t), lay)).collect()),
        };
        let direct = match &a.head {
            Head::Call { call: Pipe::App(Fun::Def(c), args), .. }
                if a.takes_previous
                    && !c.def.inline
                    && !c.def.sig.gives_nothing()
                    && !matches!(a.result, Ty::Tuple(_) | Ty::Fn(..))
                    && !args.cell.unfilled()
                    && !c.def.params.iter().any(|p| matches!(p.ty, Ty::Fn(..)))
                    && args.len() == a.holes.len()
                    && written_at(&c.def, args) == Some(args.len() - 1)
                    && args.iter().enumerate().all(|(k, q)| matches!(q, Pipe::Var(Slot::Given(j)) if *j == k)) =>
            {
                Some((DefCall::new(&c.def, Site::new(args, lay)), args.cell.reads_handed()))
            }
            _ => None,
        };
        ApplyCode { a: a.clone(), feed: Feed::new(&a.feed), head, direct, param: a.applied_param() }
    }

    fn step(&self, env: &Run, v: Value) -> Result<Value, Error> {
        match self.a.takes_previous {
            true => self.feed.run(env, Last::Own(v), &|read, x| self.whole(env, x.value(), read)),
            false => self.whole(env, v, None),
        }
    }

    /// The application on `v`, its arguments reading `read`, the value before the `@convert`
    /// that made `v`, else `v`.
    fn whole(&self, env: &Run, v: Value, read: Option<&Value>) -> Result<Value, Error> {
        let a = &self.a;
        match &self.head {
            ApplyHead::Call(l) => {
                if !a.takes_previous {
                    return Ok(Value::Fn(env.scope(|s| Closure::over(l, s))));
                }
                let read = read.cloned().unwrap_or_else(|| v.clone());
                let (more, last) = super::eval::spread(a.holes.len(), v);
                if more.len() + 1 < a.holes.len() {
                    return apply_fn(env, &env.scope(|s| Closure::over(l, s)), more, Some(last), Some(read));
                }
                if let Some((call, reads)) = &self.direct {
                    let handed = reads.then_some(&read);
                    return env.deeper(|| a.name(), || after(call.run_given(env, more, last, handed)));
                }
                let given = more.into_iter().chain([last]).map(Some).collect();
                let lex = env.scope(|s| Closure::lex_over(l, s, given));
                complete(env, l, lex, Some(read), None)
            }
            ApplyHead::Value(f, args) => {
                let Head::Value(head, _) = &a.head else { unreachable!("an application of a function value") };
                let param = self.param;
                let c = match param {
                    Some(_) => None,
                    None => match f(env, &Value::Nothing)? {
                        Value::Fn(c) => Some(c),
                        _ => unreachable!("a function value applied"),
                    },
                };
                let read = read.unwrap_or(&v);
                let mut vals = Vec::with_capacity(args.len() + a.holes.len());
                for (k, x) in args.iter().enumerate() {
                    vals.push(env.made(&a.feed, k, x(env, read)?)?);
                }
                let last = match a.takes_previous {
                    true => {
                        let (more, last) = super::eval::spread(a.holes.len(), v);
                        vals.extend(more);
                        Some(last)
                    }
                    false => None,
                };
                let Some(c) = c else {
                    let x = vals.pop().or(last).expect("an argument");
                    return env.deeper(|| super::ast::show(head), || env.run_param(param.expect("a parameter"), Last::Own(x)));
                };
                env.deeper(|| super::ast::show(head), || apply_fn(env, &c, vals, last, None))
            }
        }
    }
}

/// A function value's term, made where it is written: what it reads of the run it is written
/// in, and its code, compiled where it first runs.
pub(crate) struct Lambda {
    pub(crate) pipe: Pipe,
    /// The layout of the frame of the run it is written in, which its closures' frames keep.
    pub(crate) lay: Lay,
    /// What it reads of the run it is written in, found once (`Captures`).
    captures: OnceLock<Captures>,
    /// For a call with parameters left (`Head::Call`), how many.
    holes: Option<usize>,
    step: CodeSlot,
    expr: OnceLock<Expr>,
    result: OnceLock<Handed>,
    /// Where it is a call, that call as code runs it.
    inner: OnceLock<Arc<Site>>,
}

impl Lambda {
    pub(crate) fn new(pipe: Pipe, lay: &Lay) -> Lambda {
        let holes = match &pipe {
            Pipe::Apply(a) if matches!(a.head, Head::Call { .. }) => Some(a.holes.len()),
            _ => None,
        };
        Lambda { pipe, lay: lay.clone(), captures: OnceLock::new(), holes, step: CodeSlot::default(), expr: OnceLock::new(), result: OnceLock::new(), inner: OnceLock::new() }
    }

    /// The call it is, as code runs it.
    pub(crate) fn inner(&self) -> Option<&Arc<Site>> {
        match &self.pipe {
            Pipe::App(_, args) => Some(self.inner.get_or_init(|| Site::new(args, &self.lay))),
            _ => None,
        }
    }

    #[inline]
    fn captures(&self) -> &Captures {
        self.captures.get_or_init(|| Captures::of(&self.pipe, &self.lay))
    }

    /// The slots of the local variables of the run it is written in that it reads, in order.
    #[inline]
    pub(crate) fn captured(&self) -> &[usize] {
        &self.captures().slots
    }

    /// It reads parameters of the call that run is.
    #[inline]
    pub(crate) fn reads_params(&self) -> bool {
        self.captures().params
    }

    #[inline]
    pub(crate) fn holes(&self) -> Option<usize> {
        self.holes
    }

    /// It binds a local variable, its own or one it copied.
    #[inline]
    pub(crate) fn binds(&self) -> bool {
        self.captures().binds
    }

    /// It reads no local variable or parameter of the run it is written in (`fun::closed`).
    #[inline]
    pub(crate) fn closed(&self) -> bool {
        self.captured().is_empty() && !self.reads_params()
    }

    #[inline]
    pub(crate) fn step(&self) -> &Code {
        self.step.get(|| node(&self.pipe, &self.lay))
    }

    #[inline]
    fn expr(&self) -> &Expr {
        self.expr.get_or_init(|| expr(&self.pipe, &self.lay))
    }

    /// For a call with parameters left, the code of the call once each is given.
    #[inline]
    fn result(&self) -> &Handed {
        self.result.get_or_init(|| {
            let Pipe::Apply(a) = &self.pipe else { unreachable!("a call with parameters left") };
            let Head::Call { call, .. } = &a.head else { unreachable!("a call with parameters left") };
            handed(call, &a.result, &self.lay)
        })
    }
}

/// What a function value's term reads of the run it is written in, which a closure of it copies:
/// the local variables it reads and does not bind itself, and whether it reads parameters.
struct Captures {
    slots: Box<[usize]>,
    params: bool,
    binds: bool,
}

impl Captures {
    fn of(p: &Pipe, lay: &Lay) -> Captures {
        let (mut names, mut params) = (Vec::new(), Vec::new());
        super::eval::reads(p, &mut names, &mut params);
        let mut slots: Vec<usize> = names.iter().map(|n| lay.slot(n)).collect();
        slots.sort_unstable();
        slots.dedup();
        let binds = super::defs::any(p, true, &mut |q| matches!(q, Pipe::Bind(Slot::Local(..), ..) | Pipe::Unpack(..)));
        Captures { slots: slots.into(), params: !params.is_empty(), binds }
    }
}

/// The code of the call `call` of a function value of result type `result` once each of its
/// parameters is given.
fn handed(call: &Pipe, result: &Ty, lay: &Lay) -> Handed {
    let values = matches!(result, Ty::Tuple(_) | Ty::Fn(..));
    let reads = !flows_not(call) && matches!(call, Pipe::App(_, args) if args.cell.reads_handed());
    match call {
        Pipe::App(Fun::Builtin(b), args) if reads && super::eval::fast(b, args).is_none() => {
            let c = Built::new(b, Site::new(args, lay));
            match (values, b.sig.gives_nothing()) {
                (false, true) => handed_code!(|env, h, set| {
                    c.fed(env, Last::Ref(&set), h)?;
                    after(Ok(set))
                }),
                (true, true) => handed_code!(|env, h, set| after(scoped(|| {
                    c.fed(env, Last::Ref(&set), h)?;
                    Ok(set)
                }))),
                (false, false) => handed_code!(|env, h, set| after(c.fed(env, Last::Own(set), h))),
                (true, false) => handed_code!(|env, h, set| after(c.fed(env, Last::Ref(&set), h))),
            }
        }
        Pipe::App(Fun::Def(c), args) if reads && c.def.inline => {
            let call = InlineCall::new(c, Site::new(args, lay));
            match values {
                false => handed_code!(|env, h, set| after(call.step(env, set, h))),
                true => handed_code!(|env, h, set| after(call.call(env, Last::Ref(&set), h))),
            }
        }
        Pipe::App(Fun::Def(c), args) if reads && (!values || written_at(&c.def, args).is_some()) => {
            let (call, nothing) = (DefCall::new(&c.def, Site::new(args, lay)), c.def.sig.gives_nothing());
            match (values, nothing) {
                (false, true) => handed_code!(|env, h, set| {
                    call.run(env, Last::Ref(&set), h)?;
                    after(Ok(set))
                }),
                (false, false) => handed_code!(|env, h, set| after(call.run(env, Last::Own(set), h))),
                (true, _) => handed_code!(|env, h, set| after(call.run(env, Last::Ref(&set), h))),
            }
        }
        Pipe::App(Fun::Def(c), args) if reads => {
            let call = TupleDef::new(&c.def, Site::new(args, lay));
            handed_code!(|env, h, set| after(call.run(env, &set, h)))
        }
        call if values => {
            let t = tuple(call, lay);
            handed_code!(|env, _h, set| after(t(env, &set)))
        }
        call => {
            let c = node(call, lay);
            handed_code!(|env, _h, set| after(c(env, set)))
        }
    }
}

/// The closure `c` applied to `last`, its last parameter: what it gives, or the function of
/// the parameters still left.
pub(crate) fn run_closure(env: &Run, c: &Closure, last: Last) -> Result<Value, Error> {
    super::exec::old_path("compile::run_closure");
    match &c.body {
        FnBody::Step(id) if c.out.is_none() => env.junction_step(*id, last),
        FnBody::Term(l) if l.holes.is_some() => apply_fn(env, c, Vec::new(), Some(last.value()), None),
        _ => run_term(env, c, last),
    }
}

/// The closure `c`, which is not a call with parameters left, applied to `last` in its run,
/// one call deeper, its result made by its `@convert`.
fn run_term(env: &Run, c: &Closure, last: Last) -> Result<Value, Error> {
    let r = env.deeper(|| c.name(), || match &c.body {
        FnBody::Step(id) => env.junction_step(*id, last),
        FnBody::Term(l) => env.within(c.lex.fresh(l.binds()), || match last {
            Last::Ref(v) => l.expr()(env, v),
            Last::Own(v) => l.step()(env, v),
        }),
        FnBody::Ir(f) => f.call(env, last.value(), None),
    })?;
    env.conv(c.out.as_deref(), r)
}

/// The closure `c` given `args` for its first parameters left and `last` for its last: the
/// function of the parameters still left, or what it gives, the arguments of a call it applies
/// reading `read`, the value an application was handed, else its last parameter's.
pub(crate) fn apply_fn(env: &Run, c: &Closure, args: Vec<Value>, last: Option<Value>, read: Option<Value>) -> Result<Value, Error> {
    let l = match &c.body {
        FnBody::Term(l) if l.holes.is_some() => l,
        _ => {
            return match args.into_iter().chain(last).next() {
                Some(v) => run_term(env, c, Last::Own(v)),
                None => Ok(Value::Fn(c.clone())),
            };
        }
    };
    let mut given = c.lex.given.clone();
    for v in args {
        let k = given.iter().position(Option::is_none).expect("a parameter left");
        given[k] = Some(v);
    }
    if let Some(v) = last {
        let k = given.iter().rposition(Option::is_none).expect("a parameter left");
        given[k] = Some(v);
    }
    let lex = c.lex.giving(given, l.binds());
    if lex.given.iter().any(Option::is_none) {
        return Ok(Value::Fn(Closure { body: c.body.clone(), lex, out: c.out.clone() }));
    }
    complete(env, l, lex, read, c.out.as_deref())
}

/// The call of the function value of `l` once `lex` gives each of its parameters, its result
/// made by `out`; the arguments of the call it applies read `read`, else its last parameter's.
fn complete(env: &Run, l: &Lambda, lex: Rc<Lex>, read: Option<Value>, out: Option<&RoleCall>) -> Result<Value, Error> {
    let Pipe::Apply(a) = &l.pipe else { unreachable!("a call with parameters left") };
    let Head::Call { call, on_set, .. } = &a.head else { unreachable!("a call with parameters left") };
    let code = l.result();
    let set = match (on_set, lex.given.last()) {
        (true, Some(Some(v))) => v.clone(),
        _ => Value::Nothing,
    };
    let handed = match call {
        Pipe::App(_, args) if args.cell.reads_handed() => read.or_else(|| lex.given.last().cloned().flatten()),
        _ => None,
    };
    let r = env.deeper(|| a.name(), || env.within(lex, || code(env, handed.as_ref(), set)))?;
    env.conv(out, r)
}

/// `f` on `x` through the junction and the `@convert` of `j`: on each value the
/// junction fills, made by the `@convert`, with the value before it, which the site's arguments
/// read.
pub(crate) fn joined(env: &Run, j: &Joint, x: Last, f: &dyn Fn(Option<&Value>, Last) -> Result<Value, Error>) -> Result<Value, Error> {
    super::exec::old_path("compile::joined");
    let fill = |x: Last| match &j.convert {
        None => f(None, x),
        Some(c) => {
            let x = x.value();
            let made = env.convert(c, x.clone())?;
            f(Some(&x), Last::Own(made))
        }
    };
    match &j.junction {
        Some(r) if !j.applies => junction(env, r, x, &fill),
        _ => fill(x),
    }
}

/// The run of the `@junction` `r` on `x`, its step `step`: the built-in its body is one call of
/// given `step` as its first argument; else its call in a run whose first argument given is the
/// function value of `step`, which calls it by its number while the run lasts.
pub(crate) fn junction(env: &Run, r: &RoleCall, x: Last, step: &dyn Fn(Last) -> Result<Value, Error>) -> Result<Value, Error> {
    if let Some(f) = r.direct.as_ref().and_then(|b| native(b, &r.args)) {
        return f.call(&Call::of_step(r.site(), env, step), x);
    }
    let link = StepLink::new(step, env.steps);
    let hook = Closure { body: FnBody::Step(link.id), lex: Lex::new(None), out: None };
    let dicts = env.dicts();
    let lex = Lex::with(Default::default(), None, vec![Some(Value::Fn(hook))], dicts);
    let run = env.junction_run(lex, &link);
    r.code()(&run, r, x.value())
}

/// The code of the call of the `@junction` or `@convert` `r` on a value: the built-in its body
/// is one call of, else its body's function; a junction's one call deeper.
pub(crate) fn role(r: &RoleCall) -> RoleCode {
    super::exec::old_path("compile::role");
    let count = Counted::new(Kind::Code);
    let junction = r.def.role.as_ref().is_some_and(|s| s.role == Role::Junction);
    let site = r.site().clone();
    match &r.direct {
        Some(b) => {
            let c = Built::new(b, site);
            Arc::new(move |env, _r, v| {
                let _ = &count;
                c.fed(env, Last::Own(v), None)
            })
        }
        None if r.call.def.inline => {
            let call = InlineCall::new(&r.call, site);
            Arc::new(move |env, r, v| {
                let _ = &count;
                match junction {
                    true => env.deeper(|| r.def.name.clone(), || call.whole(env, v)),
                    false => call.whole(env, v),
                }
            })
        }
        None => {
            let t = Target::new(&r.call.def);
            Arc::new(move |env, r, v| {
                let _ = &count;
                match junction {
                    true => env.deeper(|| r.def.name.clone(), || env.run_def(t.def(env), &site, None, v, None)),
                    false => env.run_def(t.def(env), &site, None, v, None),
                }
            })
        }
    }
}

/// The native code of `b` where its call `args` evaluates no argument first.
fn native<'b>(b: &'b BuiltinRef, args: &Args) -> Option<&'b NativeFn> {
    match &b.imp {
        Impl::Native(f) if b.values_end(args.len()) == 0 => Some(f),
        _ => None,
    }
}

/// The word code of the call `args` that runs in place as `f` says.
fn fast_word(f: Fast, args: &Args, lay: &Lay) -> Word {
    match f {
        Fast::Op(o) => operator(o, args.iter().map(|a| word(a, lay)).collect()),
        _ => {
            let (x, y) = (expr(&args[0], lay), expr(&args[1], lay));
            Arc::new(move |env, set| Ok(x(env, set)?.same(&y(env, set)?) as u64))
        }
    }
}

/// The word code of the operator `o` on its operands `ws`: `&&` and `||` evaluate each only
/// while the result is open.
fn operator(o: Operator, ws: Vec<Word>) -> Word {
    match (o, &ws[..]) {
        (Operator::Not, [x]) => {
            let x = x.clone();
            Arc::new(move |env, set| Ok((x(env, set)? == 0) as u64))
        }
        (Operator::And, _) => Arc::new(move |env, set| {
            for w in &ws {
                if w(env, set)? == 0 {
                    return Ok(0);
                }
            }
            Ok(1)
        }),
        (Operator::Or, _) => Arc::new(move |env, set| {
            for w in &ws {
                if w(env, set)? != 0 {
                    return Ok(1);
                }
            }
            Ok(0)
        }),
        (o, [x, y]) => {
            let (x, y) = (x.clone(), y.clone());
            Arc::new(move |env, set| Ok(o.words(x(env, set)?, y(env, set)?)))
        }
        _ => unreachable!("{o:?} applied to {} operands", ws.len()),
    }
}

/// The code of the body of `d` (`Def::body_code`): where it calls `d` in tail position, that
/// call is made in place of the run of the body, which runs again in the run of that call
/// (`Run::next_round`), all of it one scope, so that the assignments of each round stay for the
/// next and all end with it (`vars::leaving_for_tail_call`).
pub(crate) fn body(d: &Def) -> Code {
    super::exec::old_path("compile::body");
    let lay = &d.frame().lay;
    let Some(c) = in_tail(d, |t| tail_node(&d.body, lay, t)) else { return node(&d.body, lay) };
    code!(|env, v| scoped(|| {
        let mut r = c(env, v);
        loop {
            match (r.is_ok(), env.next_round()) {
                (true, Some((run, x))) => r = c(&run, x),
                _ => return r,
            }
        }
    }))
}

/// `body` for the tuple or function value the body of `d` gives (`Def::value_code`).
pub(crate) fn value(d: &Def) -> Expr {
    super::exec::old_path("compile::value");
    let lay = &d.frame().lay;
    let Some(c) = in_tail(d, |t| tail_tuple(&d.body, lay, t)) else { return tuple(&d.body, lay) };
    expr_code!(|env, set| scoped(|| {
        let mut r = c(env, set);
        loop {
            match (r.is_ok(), env.next_round()) {
                (true, Some((run, x))) => r = c(&run, &x),
                _ => return r,
            }
        }
    }))
}

/// What `make` gives for the body of `d` in tail position, where it calls `d` there.
fn in_tail<T>(d: &Def, make: impl FnOnce(&Tail) -> T) -> Option<T> {
    if d.inline || !calls_itself(&d.body, d) {
        return None;
    }
    let made = std::cell::Cell::new(false);
    let c = make(&Tail { def: d, made: &made, inline: None });
    made.get().then_some(c)
}

/// Whether `p` may call `d` in tail position (`tail_node`).
pub(crate) fn calls_itself(p: &Pipe, d: &Def) -> bool {
    match p {
        Pipe::Seq(ps) => ps.last().is_some_and(|q| calls_itself(q, d)),
        Pipe::Choice(c) => matches!(c.pick().map(|k| c.reading(k)), Some(Ok(q)) if calls_itself(q, d)),
        Pipe::App(Fun::Def(c), args) if c.def.inline => calls_itself(&c.body, d) || args.iter().any(|a| calls_itself(a, d)),
        Pipe::App(Fun::Def(c), _) => c.def.name == d.name && c.def.module == d.module,
        Pipe::App(Fun::Builtin(b), args) => {
            let tail = matches!(b.imp, Impl::Case(_)) || b.sig.params.iter().any(|p| p.tail);
            tail && args.iter().any(|a| calls_itself(a, d))
        }
        _ => false,
    }
}

/// Where code in tail position of the body of a `def` is: the `def`, whether a call of itself
/// there was made (`made`), and where the parameters the code reads are those of an `@inline`
/// call it is in the body of, that call.
#[derive(Clone)]
pub(crate) struct Tail<'t> {
    def: &'t Def,
    made: &'t std::cell::Cell<bool>,
    inline: Option<InlineAt<'t>>,
}

/// An `@inline` call run in a frame (`whole`), whose body is in tail position: its function, the
/// call as it runs, and where the call is written.
#[derive(Clone)]
struct InlineAt<'t> {
    def: Arc<Def>,
    site: Arc<Site>,
    outer: &'t Tail<'t>,
}

impl Tail<'_> {
    /// The def, by its address, which a call's target is compared with as it runs.
    fn me(&self) -> usize {
        std::ptr::from_ref(self.def) as usize
    }

    /// Whether a call of `d` is one of the def by name, and so may be of the def as it runs; a
    /// call of it is then made.
    fn is_self(&self, d: &Def) -> bool {
        let is = is_self_call(d, self.def);
        if is {
            self.made.set(true);
        }
        is
    }

    /// Whether the call `site` of `d` passes on each function parameter of the def as it is,
    /// the parameters of the def being those the code reads.
    fn through(&self, d: &Def, site: &Site) -> bool {
        self.inline.is_none() && passes_through(d, &site.args, site.len())
    }

    /// Where the parameter `i` read with `cell` is a function parameter of the `@inline` call the
    /// code is in, written there, fed as it is and with a call of the def, that call: its
    /// argument is in tail position.
    fn param_arg(&self, i: usize, cell: &Cell) -> Option<&InlineAt<'_>> {
        let at = self.inline.as_ref()?;
        let fun = at.def.params.get(i).is_some_and(|p| matches!(p.ty, Ty::Fn(..)));
        let plain = cell.joint().is_none_or(|j| j.plain);
        let tail = i < at.site.len() && at.site.cell.wrap(i).is_none() && calls_itself(&at.site[i], self.def);
        (fun && plain && tail).then_some(at)
    }
}

/// Whether a call of `d` is one of `me` by name, which a late call resolves to `me` itself
/// where `me` is the definition its name has.
pub(crate) fn is_self_call(d: &Def, me: &Def) -> bool {
    !d.inline && d.name == me.name && d.module == me.module
}

/// Whether the call of `d` whose first `n` arguments are `args` passes each function parameter
/// of the function it is written in on as it is, at its own place and fed as it is.
pub(crate) fn passes_through(d: &Def, args: &Args, n: usize) -> bool {
    d.params.iter().enumerate().filter(|(_, p)| matches!(p.ty, Ty::Fn(..))).all(|(i, _)| {
        i < n && args.cell.wrap(i).is_none() && matches!(&args[i], Pipe::Var(Slot::Param(j, _, cell)) if *j == i && cell.joint().is_none_or(|j| j.plain))
    })
}

/// `node` for the step `p` in tail position of the body of `t`'s def: a call of that def there
/// is made in place of the body's run (`DefCall::tail`); so are the steps in tail position of
/// a sequence, of the branches of a `case`, of the arguments of the `@tail` parameters of a
/// built-in, of the body of an `@inline` call and of the arguments of its function parameters.
fn tail_node(p: &Pipe, lay: &Lay, t: &Tail) -> Code {
    if flows_not(p) {
        return node(p, lay);
    }
    match p {
        Pipe::Seq(ps) if let Some((last, first)) = ps.split_last() => {
            let mut codes: Vec<Code> = first.iter().map(|q| node(q, lay)).collect();
            codes.push(tail_node(last, lay, t));
            match ps.iter().any(may_bind) {
                true => code!(|env, v| scoped(|| codes.iter().try_fold(v, |v, c| c(env, v)))),
                false => code!(|env, v| codes.iter().try_fold(v, |v, c| c(env, v))),
            }
        }
        Pipe::Choice(c) => match c.pick().map(|k| c.reading(k)) {
            Some(Ok(q)) => tail_node(q, lay, t),
            _ => node(p, lay),
        },
        Pipe::App(Fun::Builtin(b), args) => match Built::tail(b, args, lay, t) {
            Some(c) => code!(|env, v| c.fed(env, Last::Own(v), None)),
            None => node(p, lay),
        },
        Pipe::App(Fun::Def(c), args) if c.def.inline => match InlineCall::tail(c, Site::new(args, lay), t) {
            Some(call) => code!(|env, v| call.step(env, v, None)),
            None => node(p, lay),
        },
        Pipe::App(Fun::Def(c), args) if args.cell.joint().is_none_or(|j| j.plain) && t.is_self(&c.def) => {
            let call = DefCall::tail_of(&c.def, Site::new(args, lay), t);
            match c.def.sig.gives_nothing() {
                true => code!(|env, v| {
                    call.tail(env, Last::Ref(&v), None)?;
                    Ok(v)
                }),
                false => code!(|env, v| call.tail(env, Last::Own(v), None)),
            }
        }
        Pipe::Var(Slot::Param(i, _, cell)) if let Some(at) = t.param_arg(*i, cell) => {
            let c = tail_node(&at.site[*i], &at.site.lay, at.outer);
            code!(|env, v| env.in_caller(|| c(env, v)))
        }
        p => node(p, lay),
    }
}

/// `expr` for the expression `e` in tail position of the body of `t`'s def (`tail_node`).
fn tail_expr(e: &Pipe, lay: &Lay, t: &Tail) -> Expr {
    if flows_not(e) {
        return expr(e, lay);
    }
    match e {
        Pipe::App(Fun::Builtin(b), args) => match Built::tail(b, args, lay, t) {
            Some(c) => expr_code!(|env, set| c.fed(env, Last::Ref(set), None)),
            None => expr(e, lay),
        },
        Pipe::App(Fun::Def(c), args) if c.def.inline && !c.def.sig.gives_nothing() => match InlineCall::tail(c, Site::new(args, lay), t) {
            Some(call) => expr_code!(|env, set| call.call(env, Last::Ref(set), None)),
            None => expr(e, lay),
        },
        Pipe::App(Fun::Def(c), args) if !c.def.sig.gives_nothing() && args.cell.joint().is_none_or(|j| j.plain) && t.is_self(&c.def) => {
            let call = DefCall::tail_of(&c.def, Site::new(args, lay), t);
            expr_code!(|env, set| call.tail(env, Last::Ref(set), None))
        }
        Pipe::Seq(ps) if let Some((last, first)) = ps.split_last() => {
            let mut codes: Vec<Code> = first.iter().map(|q| node(q, lay)).collect();
            codes.push(tail_node(last, lay, t));
            let scope = ps.iter().any(may_bind);
            expr_code!(|env, set| {
                let run = || codes.iter().try_fold(set.clone(), |v, c| c(env, v));
                if scope { scoped(run) } else { run() }
            })
        }
        Pipe::Choice(_) | Pipe::Var(Slot::Param(..)) => {
            let c = tail_node(e, lay, t);
            match may_bind(e) {
                true => expr_code!(|env, set| scoped(|| c(env, set.clone()))),
                false => expr_code!(|env, set| c(env, set.clone())),
            }
        }
        e => expr(e, lay),
    }
}

/// `tuple` for `p` in tail position of the body of `t`'s def (`tail_node`).
fn tail_tuple(p: &Pipe, lay: &Lay, t: &Tail) -> Expr {
    if flows_not(p) {
        return tuple(p, lay);
    }
    match p {
        Pipe::App(Fun::Def(c), args) if c.def.inline => match InlineCall::tail(c, Site::new(args, lay), t) {
            Some(call) => expr_code!(|env, set| call.call(env, Last::Ref(set), None)),
            None => tuple(p, lay),
        },
        Pipe::App(Fun::Def(c), args) if written_at(&c.def, args).is_some() => match args.cell.joint().is_none_or(|j| j.plain) && t.is_self(&c.def) {
            true => {
                let call = DefCall::tail_of(&c.def, Site::new(args, lay), t);
                expr_code!(|env, set| call.tail(env, Last::Ref(set), None))
            }
            false => tuple(p, lay),
        },
        Pipe::App(Fun::Def(c), args) => match t.is_self(&c.def) {
            true => {
                let call = TupleDef { tail: Some(t.me()), ..TupleDef::new(&c.def, Site::new(args, lay)) };
                expr_code!(|env, set| call.run(env, set, None))
            }
            false => tuple(p, lay),
        },
        Pipe::Seq(_) => {
            let c = tail_node(p, lay, t);
            expr_code!(|env, set| c(env, set.clone()))
        }
        Pipe::Tuple(..) | Pipe::Var(Slot::Local(..) | Slot::Given(_)) => tuple(p, lay),
        p => tail_expr(p, lay, t),
    }
}

/// Whether running `p` as a step of a sequence may bind a global variable in that sequence's
/// scope: an assignment there, in the body of an `@inline` call, or in a function, junction or
/// conversion written elsewhere that it runs.
pub(crate) fn may_bind(p: &Pipe) -> bool {
    super::defs::any(p, true, &mut |q| match q {
        Pipe::Bind(Slot::Global(_), ..) | Pipe::Apply(_) | Pipe::FnValue(_) => true,
        Pipe::Var(Slot::Param(..) | Slot::Given(_) | Slot::Local(_, Holds::Fn(..))) => true,
        Pipe::App(_, args) => args.cell.joint().is_some_and(|j| !j.plain),
        _ => false,
    })
}

/// The code of the term an object holds, made the first time it runs; copies and comparisons
/// of the object do not look at it.
pub(crate) struct Made<T>(OnceLock<T>);

/// The code of a step an object holds.
pub(crate) type CodeSlot = Made<Code>;
/// The code of an expression an object holds.
pub(crate) type ExprSlot = Made<Expr>;

impl<T> Made<T> {
    #[inline]
    pub(crate) fn get(&self, make: impl FnOnce() -> T) -> &T {
        self.0.get_or_init(make)
    }
}

impl<T> Default for Made<T> {
    fn default() -> Made<T> {
        Made(OnceLock::new())
    }
}

impl<T> Clone for Made<T> {
    fn clone(&self) -> Made<T> {
        Made::default()
    }
}

impl<T> PartialEq for Made<T> {
    fn eq(&self, _: &Made<T>) -> bool {
        true
    }
}

impl<T> std::fmt::Debug for Made<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str("Made")
    }
}

/// The local variables of the code that runs in one frame, by the slot each takes there: a
/// `def`'s body, a sequence of top-level statements, a junction's or a method's run. The bodies
/// of `@inline` calls and the function values written in that code number theirs here too, so a
/// closure's copy of the slots it reads keeps them where its code reads them.
pub(crate) struct Layout {
    slots: std::sync::Mutex<super::hash::FastMap<String, usize>>,
    width: std::sync::atomic::AtomicUsize,
}

pub(crate) type Lay = Arc<Layout>;

impl Layout {
    pub(crate) fn new() -> Lay {
        Arc::new(Layout { slots: Default::default(), width: Default::default() })
    }

    /// The slot of the local variable `n`, a new one where it has none yet.
    pub(crate) fn slot(&self, n: &str) -> usize {
        let mut slots = self.slots.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(s) = slots.get(n) {
            return *s;
        }
        let s = slots.len();
        slots.insert(n.to_string(), s);
        self.width.store(s + 1, std::sync::atomic::Ordering::Relaxed);
        s
    }

    /// The slot of the local variable `n`, where it has one.
    pub(crate) fn find(&self, n: &str) -> Option<usize> {
        self.slots.lock().unwrap_or_else(|e| e.into_inner()).get(n).copied()
    }

    /// How many slots it has given.
    #[inline]
    pub(crate) fn width(&self) -> usize {
        self.width.load(std::sync::atomic::Ordering::Relaxed)
    }
}

impl PartialEq for Layout {
    fn eq(&self, _: &Layout) -> bool {
        true
    }
}

impl std::fmt::Debug for Layout {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str("Layout")
    }
}

/// The layout of the frame of a call of a `def` that is not `@inline`, and the slots its
/// parameters and its last parameter take there.
pub(crate) struct DefFrame {
    pub(crate) lay: Lay,
    pub(crate) params: Box<[usize]>,
    /// The slots of the value parameters, `None` for function parameters.
    pub(crate) values: Box<[Option<usize>]>,
    pub(crate) last: Option<usize>,
    /// The slot of the last parameter where a call that leaves it out is given its value: it
    /// takes no step's value and is a value parameter.
    pub(crate) next: Option<usize>,
    /// A call has a frame: it has a function parameter, or the body reads a parameter by its
    /// argument (`Slot::Param`).
    pub(crate) fns: bool,
    /// A call that leaves out its last parameter is given the value it is fed for it: the body
    /// takes no step's value, and that parameter takes no value of a type a step passes on.
    pub(crate) fills: bool,
    /// That parameter is a function parameter.
    pub(crate) fns_last: bool,
    /// The body may bind a global variable in the call's scope (`may_bind`).
    binds: bool,
}

impl DefFrame {
    pub(crate) fn of(d: &Def) -> DefFrame {
        let lay = Layout::new();
        let params: Box<[usize]> = d.params.iter().map(|p| lay.slot(&p.name)).collect();
        let values = d.params.iter().zip(&params).map(|(p, s)| (!matches!(p.ty, Ty::Fn(..))).then_some(*s)).collect();
        let last = d.last.as_ref().map(|g| lay.slot(g));
        let next = params.last().copied().filter(|_| !d.step() && d.params.last().is_some_and(|p| !matches!(p.ty, Ty::Fn(..))));
        let fns = d.params.iter().any(|p| matches!(p.ty, Ty::Fn(..))) || super::defs::any(&d.body, false, &mut |q| matches!(q, Pipe::Var(Slot::Param(..))));
        let fills = !d.step() && d.params.last().is_some_and(|p| !p.ty.is_value());
        let fns_last = d.params.last().is_some_and(|p| matches!(p.ty, Ty::Fn(..)));
        // A sequence scopes itself where it needs to (`node`).
        let binds = !matches!(*d.body, Pipe::Seq(_)) && may_bind(&d.body);
        DefFrame { lay, params, values, last, next, fns, fills, fns_last, binds }
    }

    /// The body may bind a global variable in the call's scope.
    pub(crate) fn binds(&self) -> bool {
        self.binds
    }

    /// `f` as the scope of the call.
    #[inline]
    pub(crate) fn scope<R>(&self, f: impl FnOnce() -> R) -> R {
        match self.binds {
            true => scoped(f),
            false => f(),
        }
    }
}
