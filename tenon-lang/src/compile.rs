//! Checked terms made into code: a step's code takes the value it is given and gives its value,
//! an expression's reads a value and gives one, a word expression's gives a word. The object
//! that holds a term holds its code (`CodeSlot`, `ArgCode`), compiled where it first runs; the
//! nodes not compiled yet run by the evaluator. An error a nested run recorded (`eval::fail`)
//! is looked for after each call of a built-in and where a native call runs code again.

use super::ast::{Args, Fast, Fun, Holds, Joint, Lit, Pipe, RoleCall, Slot};
use super::builtins::{BuiltinRef, Impl, NativeFn};
use super::call::Call;
use super::error::Error;
use super::defs::Def;
use super::eval::{Env, Last, Value, failed, flows_not, no_word, read_here, scoped, written_at};
use super::live::{Counted, Kind};
use super::std::Operator;
use super::sums::{Cases, Form};
use super::traits::{Dict, WhereDicts};
use super::types::Ty;
use std::rc::Rc;
use std::sync::{Arc, OnceLock};

/// The code of a step: what it gives on the value it is given, in the run `Env`.
pub(crate) type Code = Arc<dyn Fn(&Env, Value) -> Result<Value, Error> + Send + Sync>;
/// The code of an expression: what it gives reading a value in place.
pub(crate) type Expr = Arc<dyn Fn(&Env, &Value) -> Result<Value, Error> + Send + Sync>;
/// The code of an expression of a type carried as a word.
pub(crate) type Word = Arc<dyn Fn(&Env, &Value) -> Result<u64, Error> + Send + Sync>;

/// The code of an argument of a call: as a step, as the value of its parameter, as a condition.
#[derive(Default)]
pub(crate) struct ArgCode {
    pub(crate) step: CodeSlot,
    pub(crate) value: OnceLock<Expr>,
    pub(crate) cond: OnceLock<Word>,
}

/// The code of the step `p`.
pub(crate) fn step(p: &Pipe) -> Code {
    #[cfg(feature = "testing")]
    if old() {
        return interpreted(p.clone());
    }
    node(p)
}

macro_rules! code {
    (|$env:ident, $v:ident| $body:expr) => {{
        let count = Counted::new(Kind::Code);
        Arc::new(move |$env: &Env, $v: Value| {
            let _ = &count;
            $body
        }) as Code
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

fn node(p: &Pipe) -> Code {
    if flows_not(p) {
        return interpreted(p.clone());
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
        Pipe::App(Fun::Builtin(b), args) if let Some(f) = super::eval::fast(b, args) => {
            let w = fast_word(f, args);
            code!(|env, v| Ok(Value::Word(w(env, &v)?)))
        }
        Pipe::App(Fun::Builtin(b), args) => {
            let c = Built::new(b, args);
            match b.sig.gives_nothing() {
                true => code!(|env, v| {
                    c.fed(env, Last::Ref(&v))?;
                    Ok(v)
                }),
                false => code!(|env, v| c.fed(env, Last::Own(v))),
            }
        }
        Pipe::App(Fun::Def(c), args) if c.def.inline => {
            let (call, args) = (args.inline_call(c).clone(), args.clone());
            code!(|env, v| call.step(env, &args, v))
        }
        Pipe::App(Fun::Def(c), args) if let Some(call) = DefCall::new(&c.def, args) => match c.def.sig.gives_nothing() {
            true => code!(|env, v| {
                call.run(env, Last::Ref(&v))?;
                Ok(v)
            }),
            false => code!(|env, v| call.run(env, Last::Own(v))),
        },
        Pipe::Seq(ps) => {
            let codes: Vec<Code> = ps.iter().map(node).collect();
            match ps.iter().any(may_bind) {
                true => code!(|env, v| scoped(|| codes.iter().try_fold(v, |v, c| c(env, v)))),
                false => code!(|env, v| codes.iter().try_fold(v, |v, c| c(env, v))),
            }
        }
        Pipe::Choice(c) => match c.pick().map(|k| c.reading(k)) {
            Some(Ok(q)) => node(q),
            _ => code!(|_env, _v| Err(Error::new("internal error: a reading the check did not pick"))),
        },
        p => interpreted(p.clone()),
    }
}

/// The code of the expression `e`, as `Env::value_of` evaluates it.
fn expr(e: &Pipe) -> Expr {
    let count = Counted::new(Kind::Code);
    if flows_not(e) {
        return evaluated(e.clone());
    }
    match e {
        Pipe::Lit(l) => {
            let l = l.clone();
            Arc::new(move |_, _| {
                let _ = &count;
                Ok(l.value())
            })
        }
        Pipe::Var(Slot::Global(i)) => {
            let i = *i;
            Arc::new(move |_, _| {
                let _ = &count;
                Ok(super::vars::value(i))
            })
        }
        Pipe::App(Fun::Builtin(b), args) if let Some(f) = super::eval::fast(b, args) => {
            let w = fast_word(f, args);
            Arc::new(move |env, set| Ok(Value::Word(w(env, set)?)))
        }
        Pipe::App(Fun::Builtin(b), args) if !b.sig.gives_nothing() => {
            let c = Built::new(b, args);
            Arc::new(move |env, set| {
                let _ = &count;
                c.fed(env, Last::Ref(set))
            })
        }
        Pipe::App(Fun::Def(c), args) if c.def.inline && !c.def.sig.gives_nothing() => {
            let (call, args) = (args.inline_call(c).clone(), args.clone());
            Arc::new(move |env, set| {
                let _ = &count;
                call.call(env, &args, Last::Ref(set))
            })
        }
        Pipe::App(Fun::Def(c), args) if !c.def.sig.gives_nothing() && let Some(call) = DefCall::new(&c.def, args) => Arc::new(move |env, set| {
            let _ = &count;
            call.run(env, Last::Ref(set))
        }),
        Pipe::Seq(ps) => {
            let codes: Vec<Code> = ps.iter().map(node).collect();
            let scope = ps.iter().any(may_bind);
            Arc::new(move |env, set| {
                let _ = &count;
                let run = || codes.iter().try_fold(set.clone(), |v, c| c(env, v));
                if scope { scoped(run) } else { run() }
            })
        }
        e => evaluated(e.clone()),
    }
}

/// The code of the expression `e` of a type carried as a word, as `Env::word` evaluates it.
fn word(e: &Pipe) -> Word {
    let count = Counted::new(Kind::Code);
    match e {
        Pipe::Lit(Lit::Word(n)) => {
            let n = *n;
            Arc::new(move |_, _| {
                let _ = &count;
                Ok(n)
            })
        }
        Pipe::App(Fun::Builtin(b), args) if let Some(f) = super::eval::fast(b, args) => fast_word(f, args),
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
            let (x, e) = (expr(e), e.clone());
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

/// The code of the argument `q` as the value of a parameter of type `t`, as `Env::arg_value`
/// evaluates it.
pub(crate) fn value_arg(q: &Pipe, t: &Ty) -> Expr {
    let count = Counted::new(Kind::Code);
    #[cfg(feature = "testing")]
    if old() {
        let (q, t) = (q.clone(), t.clone());
        return Arc::new(move |env, set| {
            let _ = &count;
            match &q {
                Pipe::Var(Slot::Global(g)) => Ok(super::vars::value(*g)),
                q => env.arg_value(q, &t, set),
            }
        });
    }
    match (t, q) {
        (_, Pipe::Var(Slot::Global(_))) => expr(q),
        (Ty::Foreign(..) | Ty::Sum(_) | Ty::Rec(_) | Ty::Var(_), Pipe::Var(Slot::Given(k))) => {
            let k = *k;
            Arc::new(move |env, _| {
                let _ = &count;
                Ok(env.given(k))
            })
        }
        (Ty::Foreign(..) | Ty::Sum(_) | Ty::Rec(_) | Ty::Var(_), q) => expr(q),
        (Ty::Tuple(_), q) => {
            let q = q.clone();
            Arc::new(move |env, set| {
                let _ = &count;
                env.tuple_value(&q, set)
            })
        }
        (_, q) => {
            let q = q.clone();
            Arc::new(move |env, _| {
                let _ = &count;
                Ok(Value::Fn(env.closure_of(&q)?))
            })
        }
    }
}

/// The code of the argument `q` as a condition, as `Env::word` evaluates it.
pub(crate) fn cond(q: &Pipe) -> Word {
    #[cfg(feature = "testing")]
    if old() {
        let (count, q) = (Counted::new(Kind::Code), q.clone());
        return Arc::new(move |env, set| {
            let _ = &count;
            env.word(&q, set)
        });
    }
    word(q)
}

/// A call of a built-in as code: fed the value of its last parameter as the check decided
/// (`eval::builtin_step`, `Env::value_of`), its last parameter where written evaluated on that
/// value first.
struct Built {
    b: BuiltinRef,
    args: Args,
    run: Run,
    /// Fed as it is, without a junction or a `@convert`.
    plain: bool,
    /// The arguments it evaluates, up to the last (`Builtin::values_end`).
    values: usize,
    keeps: bool,
    last: Option<Expr>,
    in_place: Option<Word>,
}

/// How a built-in runs on the values of its value arguments and of its last parameter
/// (`eval::call_on`).
enum Run {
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
    fn new(b: &BuiltinRef, args: &Args) -> Built {
        let built = || args.cell.dicts().and_then(|d| d.built.clone());
        let run = match &b.imp {
            Impl::Native(f) | Impl::Unstructural(f) if b.constrained => Run::Where(f.clone(), built()),
            Impl::Native(f) | Impl::Unstructural(f) => Run::Native(f.clone()),
            Impl::Method(m) => Run::Method(*m, b.sig.last.is_none(), built()),
            Impl::Case(c) => {
                let n = c.branches.len();
                Run::Case(c.clone(), (c.nothing && args.len() > n).then(|| expr(&args[n])))
            }
            Impl::Operator(_) => Run::Operator(b.name),
            Impl::Missing => Run::Missing(b.name),
        };
        let written = super::flow::written_last_at(b, args).filter(|_| !b.sig.gives_nothing());
        let last = written.map(|k| expr(&args[k]));
        let in_place = match written {
            None => super::eval::in_place(b, args).map(|f| fast_word(f, args)),
            Some(_) => None,
        };
        let values = b.values_end(written.unwrap_or(args.len()));
        Built {
            b: b.clone(),
            args: args.clone(),
            run,
            plain: args.cell.joint().is_none_or(|j| j.plain),
            values,
            keeps: values > 0 && super::eval::may_keep(b, args, values),
            last,
            in_place,
        }
    }

    /// What the call gives fed `x`.
    #[inline]
    fn fed(&self, env: &Env, x: Last) -> Result<Value, Error> {
        let Some(last) = &self.last else {
            return after(self.feed(env, x, |read, y| self.call(env, read, y)));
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
    fn feed(&self, env: &Env, x: Last, f: impl Fn(Option<&Value>, Last) -> Result<Value, Error>) -> Result<Value, Error> {
        match self.plain {
            true => f(None, x),
            false => joined(env, self.args.cell.joint().expect("the joint of a site fed through one"), x, &f),
        }
    }

    /// The call on the value `x` of its last parameter (`eval::call`), its arguments reading
    /// `read`, else `x`.
    #[inline]
    fn call(&self, env: &Env, read: Option<&Value>, x: Last) -> Result<Value, Error> {
        if let Some(w) = &self.in_place {
            return Ok(Value::Word(w(env, x.get())?));
        }
        match self.values {
            0 => self.on(env, &[], x),
            _ => self.with_values(env, read, x, |vs, x| self.on(env, vs, x))?,
        }
    }

    #[inline]
    fn with_values<'i, R>(&self, env: &Env, x: Option<&Value>, last: Last<'i>, f: impl FnOnce(&[Value], Last<'i>) -> R) -> Result<R, Error> {
        super::eval::values_at(env, &self.b, &self.args, self.values, self.keeps, x, last, f)
    }

    /// The built-in run on the values `vs` and `x`.
    fn on(&self, env: &Env, vs: &[Value], x: Last) -> Result<Value, Error> {
        let args = &self.args;
        let dicts = |built: &Option<Arc<[Dict]>>| match built {
            Some(ds) => ds.clone(),
            None => env.call_dicts(args).expect("the dictionaries of a call the check wrote"),
        };
        match &self.run {
            Run::Native(f) => f.call(&Call::new(args, vs, env), x),
            Run::Where(f, built) => {
                let c = Call::new(args, vs, env);
                env.with_state(Rc::new(WhereDicts(dicts(built))), || f.call(&c, x))
            }
            Run::Method(m, operands, built) => {
                let d: &Dict = &dicts(built)[0];
                // A call of an operator writes every operand; a dictionary takes the last as its
                // last parameter.
                match (operands, vs.split_last()) {
                    (true, Some((y, xs))) => d.run(*m, args, xs, Last::Ref(y), env),
                    _ => d.run(*m, args, vs, x, env),
                }
            }
            Run::Case(c, taken) => {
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
            Run::Operator(name) => unreachable!("{name} is evaluated in place (Env::operate)"),
            Run::Missing(name) => unreachable!("{name} is not implemented"),
        }
    }
}

/// A call of a function that is not `@inline` as code: the definition at its place in the
/// program run (`Def::late`) fed as the check decided, its last parameter where written and
/// then its value arguments evaluated first (`Env::def_written`).
struct DefCall {
    slot: usize,
    name: String,
    module: String,
    args: Args,
    plain: bool,
    /// The position of the last parameter written and its code.
    last: Option<(usize, Expr)>,
}

impl DefCall {
    fn new(d: &Def, args: &Args) -> Option<DefCall> {
        let slot = d.slot.filter(|_| d.late())?;
        let last = written_at(d, args).map(|k| (k, expr(&args[k])));
        let plain = args.cell.joint().is_none_or(|j| j.plain);
        Some(DefCall { slot, name: d.name.clone(), module: d.module.clone(), args: args.clone(), plain, last })
    }

    /// What the call gives fed `v`.
    fn run(&self, env: &Env, v: Last) -> Result<Value, Error> {
        let d = env.passes.def_at(self.slot, &self.name, &self.module);
        let Some((k, last)) = &self.last else {
            return self.feed(env, v, |read, x| env.run_def(d, &self.args, x.value(), read));
        };
        let v = v.get();
        let l = Last::Own(last(env, v)?);
        let (own, lex) = read_here(env, &d.sig.params, &self.args[..*k], &self.args, v)?;
        env.within_given(lex, || self.feed(env, l, |read, x| env.run_def(d, &own, x.value(), read)))
    }

    #[inline]
    fn feed(&self, env: &Env, x: Last, f: impl Fn(Option<&Value>, Last) -> Result<Value, Error>) -> Result<Value, Error> {
        match self.plain {
            true => f(None, x),
            false => joined(env, self.args.cell.joint().expect("the joint of a site fed through one"), x, &f),
        }
    }
}

/// A call of an `@inline` function as code, made once for the arguments it is written with: its
/// copy of the body (`defs::Call::body`) runs in the caller's run, its parameters read from a
/// frame of those arguments (`Env::in_frame`), or put in place where that is the same
/// (`defs::Call::direct`).
pub(crate) struct InlineCall {
    c: Arc<super::defs::Call>,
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

/// How an `@inline` call runs on the value it is fed, its arguments given (`Env::def_whole`).
enum Whole {
    /// The last parameter, written among the others, left to the value it is fed
    /// (`Env::last_given`).
    LastGiven(Box<Whole>),
    /// Steps in the caller's sequence, in a frame of the function's call where it has one.
    Steps(Option<Arc<Def>>, Vec<Code>),
    /// A body that gives a value: its first steps, then the value of its last.
    Value(Option<Arc<Def>>, Vec<Code>, Given),
    Failed(String),
}

/// The code of what an `@inline` body that gives a value gives.
enum Given {
    Expr(Expr),
    /// A tuple or a function value, which the evaluator still makes.
    Tuple(Pipe),
}

impl InlineCall {
    pub(crate) fn new(c: &Arc<super::defs::Call>, args: &Args) -> InlineCall {
        let d = &c.def;
        let written = written_at(d, args).map(|k| Written {
            at: k,
            code: expr(&args[k]),
            infix: super::eval::infix(d),
            own: match super::eval::values_done(&d.sig.params, &args[..k]) {
                true => Ok(Args::with_cell(args[..k].to_vec(), args.cell.clone())),
                false => Err(d.sig.params.clone()),
            },
        });
        let given = written.as_ref().map_or(args.len(), |w| w.at);
        let plain = args.cell.joint().is_none_or(|j| j.plain);
        InlineCall { c: c.clone(), nothing: d.sig.gives_nothing(), plain, written, given, whole: OnceLock::new() }
    }

    /// How it runs given its arguments, `direct` those it may put in place.
    #[inline]
    fn body(&self, direct: Option<&[Pipe]>) -> &Whole {
        self.whole.get_or_init(|| whole(&self.c, self.given, direct))
    }

    /// The step of the call with `args` on `v`.
    #[inline]
    pub(crate) fn step(&self, env: &Env, args: &Args, v: Value) -> Result<Value, Error> {
        match self.nothing {
            true => {
                self.call(env, args, Last::Ref(&v))?;
                Ok(v)
            }
            false => self.call(env, args, Last::Own(v)),
        }
    }

    /// What the call with `args` gives fed `v` (`Env::def_written`, `Env::def_whole`).
    pub(crate) fn call(&self, env: &Env, args: &Args, v: Last) -> Result<Value, Error> {
        let Some(w) = &self.written else {
            return self.feed(env, args, v, |read, x| match read {
                Some(r) => super::eval::reading(&args.cell, r.clone(), || self.body(Some(args)).run(env, args, x.value())),
                None => self.body(Some(args)).run(env, args, x.value()),
            });
        };
        // An operator's operands read the value before the `@convert` that made the one it is fed.
        let written = |v: &Value, read: &Value, fed: bool| -> Result<Value, Error> {
            let l = (w.code)(env, v)?;
            let body = self.body(w.own.as_ref().ok().map(|a| &a[..]));
            let run = |own: &Args| match fed {
                true => self.feed(env, args, Last::Own(l), |_, x| body.run(env, own, x.value())),
                false => body.run(env, own, l),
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
            true => self.feed(env, args, v, |read, x| written(x.get(), read.unwrap_or(x.get()), false)),
            false => written(v.get(), v.get(), !w.infix),
        }
    }

    /// The call run on `x` with `args` given (`Env::def_whole`): the run of a `@junction` or
    /// `@convert` the check chose.
    pub(crate) fn whole(&self, env: &Env, args: &Args, x: Value) -> Result<Value, Error> {
        self.body(Some(args)).run(env, args, x)
    }

    #[inline]
    fn feed(&self, env: &Env, args: &Args, x: Last, f: impl Fn(Option<&Value>, Last) -> Result<Value, Error>) -> Result<Value, Error> {
        match self.plain {
            true => f(None, x),
            false => joined(env, args.cell.joint().expect("the joint of a site fed through one"), x, &f),
        }
    }
}

/// How the call `c` runs given `n` arguments, those in `direct` where it may put them in place.
fn whole(c: &Arc<super::defs::Call>, n: usize, direct: Option<&[Pipe]>) -> Whole {
    let d = &c.def;
    if n + 1 == d.params.len() && !d.step() {
        let all = vec![super::ast::given_value(); n + 1];
        return match c.with_args(&all) {
            Ok(c) => Whole::LastGiven(Box::new(whole(&Arc::new(c), n + 1, None))),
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
            true => Given::Expr(expr(last)),
            false => Given::Tuple(last.clone()),
        };
        return Whole::Value(frame, binds.iter().map(node).collect(), given);
    }
    let steps = match &**body {
        Pipe::Seq(ps) => ps.iter().map(node).collect(),
        b => vec![node(b)],
    };
    Whole::Steps(frame, steps)
}

impl Whole {
    fn run(&self, env: &Env, args: &Args, x: Value) -> Result<Value, Error> {
        match self {
            Whole::LastGiven(w) => env.last_given(args, x, |all| w.run(env, all, Value::Nothing)),
            Whole::Steps(None, codes) => codes.iter().try_fold(x, |v, c| c(env, v)),
            Whole::Steps(Some(d), codes) => env.in_frame(d, args, || codes.iter().try_fold(x, |v, c| c(env, v))),
            Whole::Value(frame, binds, given) => {
                let run = || -> Result<Value, Error> {
                    for b in binds {
                        b(env, x.clone())?;
                    }
                    match given {
                        Given::Expr(e) => e(env, &x),
                        Given::Tuple(p) => env.tuple_value(p, &x),
                    }
                };
                let out = match frame {
                    None => scoped(run),
                    Some(d) => env.in_frame(d, args, || scoped(run)),
                };
                failed().map_or(out, Err)
            }
            Whole::Failed(e) => Err(Error::new(e.clone())),
        }
    }
}

/// `f` on `x` through the junction and the `@convert` of `j` (`Env::joined`): on each value the
/// junction fills, made by the `@convert`, with the value before it, which the site's arguments
/// read.
fn joined(env: &Env, j: &Joint, x: Last, f: &dyn Fn(Option<&Value>, Last) -> Result<Value, Error>) -> Result<Value, Error> {
    let fill = |x: Last| match &j.convert {
        None => f(None, x),
        Some(c) => {
            let x = x.value();
            let made = convert(env, c, x.clone())?;
            f(Some(&x), Last::Own(made))
        }
    };
    match &j.junction {
        Some(r) if !j.applies => junction(env, r, x, &fill),
        _ => fill(x),
    }
}

/// The run of the `@junction` `r` on `x`, its step `step`: the built-in its body is one call of
/// given `step` as its first argument, else its body by the evaluator.
fn junction(env: &Env, r: &RoleCall, x: Last, step: &dyn Fn(Last) -> Result<Value, Error>) -> Result<Value, Error> {
    match r.direct.as_ref().and_then(|b| native(b, &r.args)) {
        Some(f) => f.call(&Call::of_step(&r.args, env, step), x),
        None => env.run_junction(r, x, &mut |x| step(x)),
    }
}

/// The value the `@convert` `c` makes of `v` (`Env::convert`).
fn convert(env: &Env, c: &RoleCall, v: Value) -> Result<Value, Error> {
    match c.direct.as_ref().and_then(|b| native(b, &c.args)) {
        Some(f) => f.call(&Call::new(&c.args, &[], env), Last::Own(v)),
        None => env.convert(c, v),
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
fn fast_word(f: Fast, args: &Args) -> Word {
    match f {
        Fast::Op(o) => operator(o, args.iter().map(word).collect()),
        _ => {
            let (x, y) = (expr(&args[0]), expr(&args[1]));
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
        Pipe::Bind(Slot::Global(_), ..) | Pipe::Apply(_) | Pipe::FnValue(_) | Pipe::Step(_) => true,
        Pipe::Var(Slot::Param(..) | Slot::Given(_) | Slot::Local(_, Holds::Fn(..))) => true,
        Pipe::App(_, args) => args.cell.joint().is_some_and(|j| !j.plain),
        _ => false,
    })
}

/// The code that has the evaluator run the step `p`.
fn interpreted(p: Pipe) -> Code {
    let count = Counted::new(Kind::Code);
    Arc::new(move |env, v| {
        let _ = &count;
        super::eval::step(&p, v, env)
    })
}

/// The code that has the evaluator evaluate the expression `e`.
fn evaluated(e: Pipe) -> Expr {
    let count = Counted::new(Kind::Code);
    Arc::new(move |env, set| {
        let _ = &count;
        env.value_of(&e, set)
    })
}

/// The code of the term an object holds, made the first time it runs; copies and comparisons
/// of the object do not look at it.
#[derive(Default)]
pub(crate) struct CodeSlot(OnceLock<Code>);

impl CodeSlot {
    #[inline]
    pub(crate) fn get(&self, make: impl FnOnce() -> Code) -> &Code {
        self.0.get_or_init(make)
    }
}

impl Clone for CodeSlot {
    fn clone(&self) -> CodeSlot {
        CodeSlot::default()
    }
}

impl PartialEq for CodeSlot {
    fn eq(&self, _: &CodeSlot) -> bool {
        true
    }
}

impl std::fmt::Debug for CodeSlot {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str("CodeSlot")
    }
}

/// Whether every term runs by the evaluator (`set_old`).
#[inline]
pub(crate) fn interprets() -> bool {
    #[cfg(feature = "testing")]
    return old();
    #[cfg(not(feature = "testing"))]
    false
}

#[cfg(feature = "testing")]
static OLD: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Whether the code made runs every term by the evaluator: the other way the language files
/// run, to be compared (`testing::lang_files`).
#[cfg(feature = "testing")]
fn old() -> bool {
    OLD.load(std::sync::atomic::Ordering::Relaxed)
}

#[cfg(feature = "testing")]
pub(crate) fn set_old(on: bool) {
    OLD.store(on, std::sync::atomic::Ordering::Relaxed);
}
