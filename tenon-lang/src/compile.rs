//! Checked terms made into code: a step's code takes the value it is given and gives its value,
//! an expression's reads a value and gives one, a word expression's gives a word. The object
//! that holds a term holds its code (`CodeSlot`, `ArgCode`, `Lambda`), compiled where it first
//! runs. An error a nested run recorded (`eval::fail`) is looked for after each call of a
//! built-in and where a native call runs code again.

use super::ast::{Apply, Args, Cell, Fast, Fun, Head, Holds, Joint, Lit, Pipe, RoleCall, Slot};
use super::builtins::{BuiltinRef, Impl, NativeFn};
use super::call::Call;
use super::defs::{Def, Role};
use super::error::Error;
use super::eval::{Closure, Run, FnBody, Last, Lex, StepLink, Value, failed, flows_not, no_word, read_here, scoped, written_at};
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
}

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
            let c = Built::new(b, args, lay);
            match b.sig.gives_nothing() {
                true => code!(|env, v| {
                    c.fed(env, Last::Ref(&v), None)?;
                    Ok(v)
                }),
                false => code!(|env, v| c.fed(env, Last::Own(v), None)),
            }
        }
        Pipe::App(Fun::Def(c), args) if c.def.inline => {
            let (call, args) = (args.laid(lay).inline_call(c).clone(), args.clone());
            code!(|env, v| call.step(env, &args, v, None))
        }
        Pipe::App(Fun::Def(c), args) => {
            let call = DefCall::new(&c.def, args, lay);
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
                let lex = env.lex.borrow();
                let mut regs = lex.regs.borrow_mut();
                for (s, val) in at.iter().zip(vs.iter()) {
                    if let Some(s) = s {
                        regs.set(*s, val.clone());
                    }
                }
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
                Holds::Fn(t, _) if t.reads_given() && !super::ast::is_given(e) => {
                    let (l, cell) = (captured(e, lay), cell.clone());
                    code!(|env, v| {
                        let c = Closure::over(&l, &env.lex.borrow());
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
            let c = Built::new(b, args, lay);
            expr_code!(|env, set| c.fed(env, Last::Ref(set), None))
        }
        Pipe::App(Fun::Def(c), args) if c.def.inline && !c.def.sig.gives_nothing() => {
            let (call, args) = (args.laid(lay).inline_call(c).clone(), args.clone());
            expr_code!(|env, set| call.call(env, &args, Last::Ref(set), None))
        }
        Pipe::App(Fun::Def(c), args) if !c.def.inline && !c.def.sig.gives_nothing() => {
            let call = DefCall::new(&c.def, args, lay);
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
        e => {
            let c = node(e, lay);
            expr_code!(|env, set| scoped(|| c(env, set.clone())))
        }
    }
}

/// The code of the tuple or function value `p` gives: a tuple, a variable that holds one, a
/// call of a function that gives one, or steps that end in one.
pub(crate) fn tuple(p: &Pipe, lay: &Lay) -> Expr {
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
                    Position::Function(l) => Value::Fn(Closure { out: cell.wrap_arc(i), ..Closure::over(l, &env.lex.borrow()) }),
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
            let (call, args) = (args.laid(lay).inline_call(c).clone(), args.clone());
            expr_code!(|env, set| call.call(env, &args, Last::Ref(set), None))
        }
        Pipe::App(Fun::Def(c), args) if written_at(&c.def, args).is_some() => {
            let call = DefCall::new(&c.def, args, lay);
            expr_code!(|env, set| call.run(env, Last::Ref(set), None))
        }
        Pipe::App(Fun::Def(c), args) => {
            let call = TupleDef::new(&c.def, args, lay);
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
            expr_code!(|env, _set| Ok(Value::Fn(Closure::over(&l, &env.lex.borrow()))))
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
            expr_code!(|env, _set| Ok(Value::Fn(Closure::over(&l, &env.lex.borrow()))))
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
    expr_code!(|env, _set| Ok(Value::Fn(Closure::over(&l, &env.lex.borrow()))))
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
    args: Args,
    how: How,
    /// Fed as it is, without a junction or a `@convert`.
    plain: bool,
    /// The arguments it evaluates, up to the last (`Builtin::values_end`).
    values: usize,
    /// Its number among the calls whose values a run may keep (`eval::Kept`).
    site: Option<u64>,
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
    /// A `case`, and the code of the value it takes apart where written.
    Case(Arc<Cases>, Option<Expr>),
    Operator(&'static str),
    Missing(&'static str),
}

impl Built {
    fn new(b: &BuiltinRef, args: &Args, lay: &Lay) -> Built {
        args.laid(lay);
        let built = || args.cell.dicts().and_then(|d| d.built.clone());
        let how = match &b.imp {
            Impl::Native(f) | Impl::Unstructural(f) if b.constrained => How::Where(f.clone(), built()),
            Impl::Native(f) | Impl::Unstructural(f) => How::Native(f.clone()),
            Impl::Method(m) => How::Method(*m, b.sig.last.is_none(), built()),
            Impl::Case(c) => {
                let n = c.branches.len();
                How::Case(c.clone(), (c.nothing && args.len() > n).then(|| expr(&args[n], lay)))
            }
            Impl::Operator(_) => How::Operator(b.name),
            Impl::Missing => How::Missing(b.name),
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
            args: args.clone(),
            how,
            plain: args.cell.joint().is_none_or(|j| j.plain),
            values,
            site: (values > 0 && super::eval::may_keep(b, args, values)).then(|| SITES.fetch_add(1, std::sync::atomic::Ordering::Relaxed)),
            last,
            in_place,
        }
    }

    /// What the call gives fed `x`, its arguments reading `handed` where the value an
    /// application was handed is theirs.
    #[inline]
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
            false => joined(env, self.args.cell.joint().expect("the joint of a site fed through one"), x, &f),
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
        super::eval::values_at(env, &self.b, &self.args, self.values, self.site, x, last, f)
    }

    /// The built-in run on the values `vs` and `x`.
    fn on(&self, env: &Run, vs: &[Value], x: Last) -> Result<Value, Error> {
        let args = &self.args;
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
            How::Case(c, taken) => {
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
                let run = args.code(i);
                match bs[i].form {
                    Form::Carried => run(env, carried.as_deref().cloned().expect("a tag that carries a value")),
                    Form::Bare => run(env, Value::Nothing),
                    Form::Whole => run(env, x.clone()),
                }
            }
            How::Operator(name) => unreachable!("{name} is evaluated in place (fast_word)"),
            How::Missing(name) => unreachable!("{name} is not implemented"),
        }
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
    args: Args,
    plain: bool,
    /// The position of the last parameter written and its code.
    last: Option<(usize, Expr)>,
}

impl DefCall {
    fn new(d: &Arc<Def>, args: &Args, lay: &Lay) -> DefCall {
        args.laid(lay);
        let last = written_at(d, args).map(|k| (k, expr(&args[k], lay)));
        let plain = args.cell.joint().is_none_or(|j| j.plain);
        DefCall { target: Target::new(d), args: args.clone(), plain, last }
    }

    /// What the call gives fed `v`, its arguments reading `handed` where the value an
    /// application was handed is theirs.
    fn run(&self, env: &Run, v: Last, handed: Option<&Value>) -> Result<Value, Error> {
        let d = self.target.def(env);
        let Some((k, last)) = &self.last else {
            return self.feed(env, v, |read, x| env.run_def(d, &self.args, x.value(), read.or(handed)));
        };
        let v = v.get();
        let l = Last::Own(last(env, v)?);
        let (own, lex) = read_here(env, &d.sig.params, &self.args[..*k], &self.args, handed.unwrap_or(v))?;
        env.within_given(lex, || self.feed(env, l, |read, x| env.run_def(d, &own, x.value(), read.or(handed))))
    }

    #[inline]
    fn feed(&self, env: &Run, x: Last, f: impl Fn(Option<&Value>, Last) -> Result<Value, Error>) -> Result<Value, Error> {
        match self.plain {
            true => f(None, x),
            false => joined(env, self.args.cell.joint().expect("the joint of a site fed through one"), x, &f),
        }
    }
}

/// A call of a function that is not `@inline` and gives a tuple or a function value, read as
/// a value: its body's value in a run of its own, fed what it reads.
struct TupleDef {
    target: Target,
    args: Args,
}

impl TupleDef {
    fn new(d: &Arc<Def>, args: &Args, lay: &Lay) -> TupleDef {
        TupleDef { target: Target::new(d), args: args.laid(lay).clone() }
    }

    fn run(&self, env: &Run, set: &Value, handed: Option<&Value>) -> Result<Value, Error> {
        let d = self.target.def(env);
        env.deeper(|| d.name.clone(), || {
            let run = env.call_env(d, &self.args, set, handed);
            // `bind_args` records the error of an argument; the body's code does not look for it.
            failed().map_or(Ok(()), Err)?;
            scoped(|| d.value_code()(&run, set))
        })
    }
}

/// A call of an `@inline` function as code, made once for the arguments it is written with: its
/// copy of the body (`defs::Call::body`) runs in the caller's run, its parameters read from a
/// frame of those arguments (`Run::in_frame`), or put in place where that is the same
/// (`defs::Call::direct`).
pub(crate) struct InlineCall {
    c: Arc<super::defs::Call>,
    /// The layout of the frame its body runs in, the caller's.
    lay: Lay,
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
    /// The arguments before it where they are values already (`eval::values_done`), else the
    /// parameters they are evaluated for.
    own: Result<Args, Vec<super::types::Param>>,
}

/// How an `@inline` call runs on the value it is fed, its arguments given.
enum Whole {
    /// The last parameter, written among the others, left to the value it is fed
    /// (`Run::last_given`).
    LastGiven(Box<Whole>),
    /// Steps in the caller's sequence, in a frame of the function's call where it has one.
    Steps(Option<Arc<Def>>, Vec<Code>),
    /// A body that gives a value: its first steps, then the value of its last.
    Value(Option<Arc<Def>>, Vec<Code>, Expr),
    Failed(String),
}

impl InlineCall {
    pub(crate) fn new(c: &Arc<super::defs::Call>, args: &Args) -> InlineCall {
        let (d, lay) = (&c.def, args.lay());
        let written = written_at(d, args).map(|k| Written {
            at: k,
            code: expr(&args[k], lay),
            infix: super::eval::infix(d),
            own: match super::eval::values_done(&d.sig.params, &args[..k]) {
                true => Ok(Args::part(args[..k].to_vec(), args)),
                false => Err(d.sig.params.clone()),
            },
        });
        let given = written.as_ref().map_or(args.len(), |w| w.at);
        let plain = args.cell.joint().is_none_or(|j| j.plain);
        InlineCall { c: c.clone(), lay: lay.clone(), nothing: d.sig.gives_nothing(), plain, written, given, whole: OnceLock::new() }
    }

    /// How it runs given its arguments, `direct` those it may put in place.
    #[inline]
    fn body(&self, direct: Option<&[Pipe]>) -> &Whole {
        self.whole.get_or_init(|| whole(&self.c, self.given, direct, &self.lay))
    }

    /// The step of the call with `args` on `v`.
    #[inline]
    pub(crate) fn step(&self, env: &Run, args: &Args, v: Value, handed: Option<&Value>) -> Result<Value, Error> {
        match self.nothing {
            true => {
                self.call(env, args, Last::Ref(&v), handed)?;
                Ok(v)
            }
            false => self.call(env, args, Last::Own(v), handed),
        }
    }

    /// What the call with `args` gives fed `v`, its
    /// arguments reading `handed` where the value an application was handed is theirs.
    pub(crate) fn call(&self, env: &Run, args: &Args, v: Last, handed: Option<&Value>) -> Result<Value, Error> {
        let Some(w) = &self.written else {
            return self.feed(env, args, v, |read, x| self.body(Some(args)).run(env, args, x.value(), read.or(handed)));
        };
        // An operator's operands read the value before the `@convert` that made the one it is fed.
        let written = |v: &Value, read: &Value, fed: bool| -> Result<Value, Error> {
            let l = (w.code)(env, v)?;
            let body = self.body(w.own.as_ref().ok().map(|a| &a[..]));
            let run = |own: &Args| match fed {
                true => self.feed(env, args, Last::Own(l), |r, x| body.run(env, own, x.value(), r.or(handed))),
                false => body.run(env, own, l, handed),
            };
            match &w.own {
                Ok(own) => run(own),
                Err(params) => {
                    let (own, lex) = read_here(env, params, &args[..w.at], args, read)?;
                    env.within_given(lex, || run(&own))
                }
            }
        };
        match w.infix && !self.nothing {
            true => self.feed(env, args, v, |read, x| written(x.get(), read.or(handed).unwrap_or(x.get()), false)),
            false => written(v.get(), handed.unwrap_or(v.get()), !w.infix),
        }
    }

    /// The call run on `x` with `args` given: the run of a `@junction` or
    /// `@convert` the check chose.
    pub(crate) fn whole(&self, env: &Run, args: &Args, x: Value) -> Result<Value, Error> {
        self.body(Some(args)).run(env, args, x, None)
    }

    #[inline]
    fn feed(&self, env: &Run, args: &Args, x: Last, f: impl Fn(Option<&Value>, Last) -> Result<Value, Error>) -> Result<Value, Error> {
        match self.plain {
            true => f(None, x),
            false => joined(env, args.cell.joint().expect("the joint of a site fed through one"), x, &f),
        }
    }
}

/// How the call `c` runs given `n` arguments, those in `direct` where it may put them in place.
fn whole(c: &Arc<super::defs::Call>, n: usize, direct: Option<&[Pipe]>, lay: &Lay) -> Whole {
    let d = &c.def;
    if n + 1 == d.params.len() && !d.step() {
        let all = vec![super::ast::given_value(); n + 1];
        return match c.with_args(&all) {
            Ok(c) => Whole::LastGiven(Box::new(whole(&Arc::new(c), n + 1, None, lay))),
            Err(e) => Whole::Failed(e),
        };
    }
    let direct = direct.and_then(|a| c.direct(a));
    let frame = direct.is_none().then(|| d.clone());
    let body = direct.unwrap_or(&c.body);
    if d.expr || d.gives().is_some() {
        let (binds, last) = match &**body {
            Pipe::Seq(ps) if direct.is_none() && d.has_names() => ps.split_last().map(|(l, b)| (b, l)).expect("a body"),
            b => (&[][..], b),
        };
        let given = match d.expr {
            true => expr(last, lay),
            false => tuple(last, lay),
        };
        return Whole::Value(frame, binds.iter().map(|q| node(q, lay)).collect(), given);
    }
    let steps = match &**body {
        Pipe::Seq(ps) => ps.iter().map(|q| node(q, lay)).collect(),
        b => vec![node(b, lay)],
    };
    Whole::Steps(frame, steps)
}

impl Whole {
    /// The run on `x` with `args` given, its parameters reading `read` where it was handed one.
    fn run(&self, env: &Run, args: &Args, x: Value, read: Option<&Value>) -> Result<Value, Error> {
        match self {
            Whole::LastGiven(w) => env.last_given(args, x, |all| w.run(env, all, Value::Nothing, None)),
            Whole::Steps(None, codes) => codes.iter().try_fold(x, |v, c| c(env, v)),
            Whole::Steps(Some(d), codes) => env.in_frame(d, args, read, || codes.iter().try_fold(x, |v, c| c(env, v))),
            Whole::Value(frame, binds, given) => {
                let run = || -> Result<Value, Error> {
                    for b in binds {
                        b(env, x.clone())?;
                    }
                    given(env, &x)
                };
                let out = match frame {
                    None => scoped(run),
                    Some(d) => env.in_frame(d, args, read, || scoped(run)),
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
        ApplyCode { a: a.clone(), feed: Feed::new(&a.feed), head }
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
                let c = Closure::over(l, &env.lex.borrow());
                if !a.takes_previous {
                    return Ok(Value::Fn(c));
                }
                let read = read.cloned().unwrap_or_else(|| v.clone());
                let (more, last) = super::eval::spread(a.holes.len(), v);
                apply_fn(env, &c, more, Some(last), Some(read))
            }
            ApplyHead::Value(f, args) => {
                let Value::Fn(c) = f(env, &Value::Nothing)? else { unreachable!("a function value applied") };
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
                let Head::Value(f, _) = &a.head else { unreachable!("an application of a function value") };
                env.deeper(|| super::ast::show(f), || apply_fn(env, &c, vals, last, None))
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
}

impl Lambda {
    pub(crate) fn new(pipe: Pipe, lay: &Lay) -> Lambda {
        let holes = match &pipe {
            Pipe::Apply(a) if matches!(a.head, Head::Call { .. }) => Some(a.holes.len()),
            _ => None,
        };
        Lambda { pipe, lay: lay.clone(), captures: OnceLock::new(), holes, step: CodeSlot::default(), expr: OnceLock::new(), result: OnceLock::new() }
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
}

impl Captures {
    fn of(p: &Pipe, lay: &Lay) -> Captures {
        let (mut names, mut params) = (Vec::new(), Vec::new());
        super::eval::reads(p, &mut names, &mut params);
        let mut slots: Vec<usize> = names.iter().map(|n| lay.slot(n)).collect();
        slots.sort_unstable();
        slots.dedup();
        Captures { slots: slots.into(), params: !params.is_empty() }
    }
}

/// The code of the call `call` of a function value of result type `result` once each of its
/// parameters is given.
fn handed(call: &Pipe, result: &Ty, lay: &Lay) -> Handed {
    let values = matches!(result, Ty::Tuple(_) | Ty::Fn(..));
    let reads = !flows_not(call) && matches!(call, Pipe::App(_, args) if args.cell.reads_handed());
    match call {
        Pipe::App(Fun::Builtin(b), args) if reads && super::eval::fast(b, args).is_none() => {
            let c = Built::new(b, args, lay);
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
            let (call, args) = (args.laid(lay).inline_call(c).clone(), args.clone());
            match values {
                false => handed_code!(|env, h, set| after(call.step(env, &args, set, h))),
                true => handed_code!(|env, h, set| after(call.call(env, &args, Last::Ref(&set), h))),
            }
        }
        Pipe::App(Fun::Def(c), args) if reads && (!values || written_at(&c.def, args).is_some()) => {
            let (call, nothing) = (DefCall::new(&c.def, args, lay), c.def.sig.gives_nothing());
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
            let call = TupleDef::new(&c.def, args, lay);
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
        FnBody::Term(l) => env.within(c.lex.clone(), || match last {
            Last::Ref(v) => l.expr()(env, v),
            Last::Own(v) => l.step()(env, v),
        }),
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
    let lex = c.lex.giving(given);
    if lex.given.iter().any(Option::is_none) {
        return Ok(Value::Fn(Closure { body: c.body.clone(), lex, out: c.out.clone() }));
    }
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
    env.conv(c.out.as_deref(), r)
}

/// `f` on `x` through the junction and the `@convert` of `j`: on each value the
/// junction fills, made by the `@convert`, with the value before it, which the site's arguments
/// read.
pub(crate) fn joined(env: &Run, j: &Joint, x: Last, f: &dyn Fn(Option<&Value>, Last) -> Result<Value, Error>) -> Result<Value, Error> {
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
        return f.call(&Call::of_step(&r.args, env, step), x);
    }
    let link = StepLink::new(step, env.steps);
    let hook = Closure { body: FnBody::Step(link.id), lex: Lex::new(None), out: None };
    let dicts = env.lex.borrow().dicts.clone();
    let lex = Rc::new(Lex { regs: Default::default(), frame: None, given: vec![Some(Value::Fn(hook))], dicts });
    let run = env.junction_run(lex, &link);
    r.code()(&run, r, x.value())
}

/// The code of the call of the `@junction` or `@convert` `r` on a value: the built-in its body
/// is one call of, else its body's function; a junction's one call deeper.
pub(crate) fn role(r: &RoleCall) -> RoleCode {
    let count = Counted::new(Kind::Code);
    let junction = r.def.role.as_ref().is_some_and(|s| s.role == Role::Junction);
    let lay = Layout::new();
    r.args.laid(&lay);
    match &r.direct {
        Some(b) => {
            let c = Built::new(b, &r.args, &lay);
            Arc::new(move |env, _r, v| {
                let _ = &count;
                c.fed(env, Last::Own(v), None)
            })
        }
        None if r.call.def.inline => {
            let call = r.args.inline_call(&r.call).clone();
            Arc::new(move |env, r, v| {
                let _ = &count;
                match junction {
                    true => env.deeper(|| r.def.name.clone(), || call.whole(env, &r.args, v)),
                    false => call.whole(env, &r.args, v),
                }
            })
        }
        None => {
            let t = Target::new(&r.call.def);
            Arc::new(move |env, r, v| {
                let _ = &count;
                match junction {
                    true => env.deeper(|| r.def.name.clone(), || env.run_def(t.def(env), &r.args, v, None)),
                    false => env.run_def(t.def(env), &r.args, v, None),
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

/// Whether running `p` as a step of a sequence may bind a global variable in that sequence's
/// scope: an assignment there, in the body of an `@inline` call, or in a function, junction or
/// conversion written elsewhere that it runs.
fn may_bind(p: &Pipe) -> bool {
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
    pub(crate) last: Option<usize>,
}

impl DefFrame {
    pub(crate) fn of(d: &Def) -> DefFrame {
        let lay = Layout::new();
        let params = d.params.iter().map(|p| lay.slot(&p.name)).collect();
        let last = d.last.as_ref().map(|g| lay.slot(g));
        DefFrame { lay, params, last }
    }
}
