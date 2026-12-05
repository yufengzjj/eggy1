//! A function argument of a native call, as a handle a library runs on values: as a run of its
//! own, or at once where its body is a call of a built-in (`NativeCall`).

use super::ast::{self, Cell, Holds, Pipe, Slot};
use super::builtins::Builtin;
use super::call::Call;
use super::compile::{Lambda, Site};
use super::defs::Def;
use super::error::Error;
use super::eval::{Closure, FnBody, Held, Kept, Last, Lex, Run, Shared, StepLink, Value, scoped};
use super::exec::{FnRef, IrFun};
use super::program::Compiled;
use std::any::Any;
use std::cell::OnceCell;
use std::rc::Rc;
use std::sync::Arc;

/// A function argument, resolved where the call that gives it runs.
pub struct Fun<'a> {
    id: Option<u64>,
    passes: &'a Compiled,
    body: Body<'a>,
    /// The run it is written in; `None` for the body of a function without parameters, which
    /// is a run of its own.
    lex: Option<Rc<Lex>>,
    /// The cell of the call of a function without parameters, which says how its body is fed.
    cell: Option<Cell>,
    /// The steps of the junctions whose runs it is made in, which its runs are in too.
    steps: Option<&'a StepLink<'a>>,
    /// What its runs share with the run it is made in.
    shared: Held<'a, Shared>,
    /// The built-in its body calls where `native` gives one, and that call as code runs it.
    native: Option<(&'static Builtin, Arc<Site>)>,
    /// The function arguments of that call, made on first use.
    funs: OnceCell<Box<[Fun<'a>]>>,
    /// The run its value arguments are evaluated in, made on first use.
    run: OnceCell<Run<'a>>,
    /// Their values, kept from one call at once to the next (`Kept`), made on first use.
    kept: OnceCell<Kept>,
}

/// What a `Fun` runs.
enum Body<'a> {
    /// A function without parameters of `Fun::passes`, and its body as a pipeline on the value
    /// it is given.
    Def(&'a Def, &'a Pipe),
    /// The term of a function value.
    Lambda(Arc<Lambda>),
    /// The argument at a position of a call.
    Arg(Arc<Site>, usize),
    /// A function value applied whole: a call with parameters left, the previous step's output
    /// the last (`ast::Apply`), and the arguments it was given so far; or a junction's step.
    Partial(Closure),
    /// The step a junction's call is given.
    Step(super::call::Step<'a>),
    /// A function the code of the IR runs (`exec`).
    Ir(IrFun<'a>),
}

impl Body<'_> {
    /// The call its body is, as code runs it.
    fn inner(&self) -> Option<&Arc<Site>> {
        match self {
            Body::Def(d, _) => d.pipeline_site(),
            Body::Lambda(l) => l.inner(),
            Body::Arg(site, i) => site.inner(*i),
            Body::Partial(Closure { body: FnBody::Term(l), .. }) => l.inner(),
            Body::Partial(_) | Body::Step(_) | Body::Ir(..) => None,
        }
    }

    fn pipe(&self) -> Option<&Pipe> {
        Some(match self {
            Body::Def(_, p) => p,
            Body::Lambda(l) => &l.pipe,
            Body::Arg(args, i) => &args[*i],
            Body::Partial(c) => return c.pipe(),
            Body::Step(_) | Body::Ir(..) => return None,
        })
    }
}

/// Where a function argument's term is written: an argument of a call, or a function value's.
enum At {
    Arg(Arc<Site>, usize),
    Lambda(Arc<Lambda>),
}

impl At {
    fn pipe(&self) -> &Pipe {
        match self {
            At::Arg(args, i) => &args[*i],
            At::Lambda(l) => &l.pipe,
        }
    }

    /// The slot of the local variable it is.
    fn var(&self) -> Option<usize> {
        match self {
            At::Arg(args, i) => args.fun_arg(*i).var,
            At::Lambda(l) => match &l.pipe {
                Pipe::Var(Slot::Local(n, _)) => Some(l.lay.slot(n)),
                _ => None,
            },
        }
    }
}

impl<'a> Fun<'a> {
    fn of_body(
        id: Option<u64>,
        passes: &'a Compiled,
        body: Body<'a>,
        lex: Option<Rc<Lex>>,
        cell: Option<Cell>,
        steps: Option<&'a StepLink<'a>>,
        shared: &Held<'a, Shared>,
    ) -> Fun<'a> {
        let native = match body.pipe() {
            Some(Pipe::App(ast::Fun::Builtin(b), args))
                if super::flow::written_last_at(b, args).is_none()
                    && !super::check::reads_beside(args, &b.sig.params) =>
            {
                b.as_static().zip(body.inner().cloned())
            }
            _ => None,
        };
        let (funs, run, kept) = Default::default();
        Fun { id, passes, body, lex, cell, steps, shared: shared.clone(), native, funs, run, kept }
    }

    /// The function written at `at` in the run `lex`: a parameter's argument or a function
    /// variable's closure, as written where they come from, and a function without parameters
    /// by the definition a call runs.
    fn new(at: At, lex: Option<Rc<Lex>>, passes: &'a Compiled, steps: Option<&'a StepLink<'a>>, shared: &Held<'a, Shared>) -> Fun<'a> {
        super::exec::old_path("Fun::new");
        let (mut at, mut lex) = (at, lex);
        loop {
            (at, lex) = match at.pipe() {
                Pipe::Var(Slot::Param(i, _, _)) => {
                    let f = lex.as_ref().and_then(|l| l.frame.clone());
                    let f = f.expect("a parameter outside the body of its function");
                    match f.extra.clone().filter(|_| *i == f.site.len()) {
                        Some(Value::Fn(c)) => match &c.body {
                            FnBody::Term(l) if !matches!(l.pipe, Pipe::Apply(_)) => (At::Lambda(l.clone()), Some(c.lex.clone())),
                            _ => return Fun::of_body(None, passes, Body::Partial(c), None, None, steps, shared),
                        },
                        _ => (At::Arg(f.site.clone(), *i), Some(f.caller.clone())),
                    }
                }
                p @ Pipe::Var(x @ (Slot::Local(_, Holds::Fn(..)) | Slot::Given(_))) => {
                    let c = match (x, lex.as_ref()) {
                        (Slot::Local(..), Some(l)) => at.var().and_then(|s| l.regs().borrow().get(s).cloned()),
                        (Slot::Given(k), Some(l)) => l.given.get(*k).cloned().flatten(),
                        _ => None,
                    };
                    let Some(Value::Fn(c)) = c else {
                        unreachable!("{p:?} holds no function value")
                    };
                    match &c.body {
                        FnBody::Term(l) if !matches!(l.pipe, Pipe::Apply(_)) => (At::Lambda(l.clone()), Some(c.lex.clone())),
                        _ => return Fun::of_body(None, passes, Body::Partial(c), None, None, steps, shared),
                    }
                }
                Pipe::Apply(_) => {
                    let At::Arg(args, i) = &at else { unreachable!("a function value's call with parameters left is applied whole") };
                    let l = args.fun_arg(*i).lambda.clone().expect("the function value of a call with parameters left");
                    let c = Closure::over(&l, &lex.as_ref().expect("a call written in a run").scope());
                    return Fun::of_body(None, passes, Body::Partial(c), None, None, steps, shared);
                }
                Pipe::App(ast::Fun::Def(c), args) if let Some(i) = c.def.slot.filter(|_| c.def.late()) => {
                    let d = passes.def_at(i, &c.def.name, &c.def.module);
                    if !d.bare() {
                        break;
                    }
                    // Fed as it is, it is the definition wherever it is written.
                    let plain = args.cell.joint().is_none_or(|j| j.plain);
                    let id = passes.ids.of(if plain { d.serial.0 } else { args.cell.serial() });
                    return Fun::of_body(Some(id), passes, Body::Def(d, &d.pipeline), None, Some(args.cell.clone()), steps, shared);
                }
                _ => break,
            };
        }
        let bare = lex.as_ref().is_none_or(|l| l.frame.is_none() && l.regs().borrow().is_empty());
        let (id, body) = match at {
            At::Arg(args, i) => {
                let closed = bare || args.fun_arg(i).closed;
                (closed.then(|| node(&args[i], Some((args.cell.serial(), i)))).flatten(), Body::Arg(args, i))
            }
            At::Lambda(l) => ((bare || l.closed()).then(|| node(&l.pipe, None)).flatten(), Body::Lambda(l)),
        };
        Fun::of_body(id.map(|n| passes.ids.of(n)), passes, body, lex, None, steps, shared)
    }

    /// The function `f` the code of the IR runs, in the run `env`.
    pub(crate) fn ir(f: FnRef<'a>, env: &'a Run<'a>) -> Fun<'a> {
        let (funs, run, kept) = Default::default();
        let shared = env.cx.shared.lend();
        Fun { id: f.id(), passes: env.passes, body: Body::Ir(IrFun::new(f)), lex: None, cell: None, steps: None, shared, native: None, funs, run, kept }
    }

    /// The function `f` the code of the IR runs, in runs of its own.
    pub(crate) fn ir_own(f: FnRef<'a>, passes: &'a Compiled) -> Fun<'a> {
        let (funs, run, kept) = Default::default();
        let shared = Held::Own(Shared::new(super::run::DEFAULT_MAX_DEPTH));
        Fun { id: f.id(), passes, body: Body::Ir(IrFun::new(f)), lex: None, cell: None, steps: None, shared, native: None, funs, run, kept }
    }

    /// The function argument `i` of the call `call`.
    pub(crate) fn of(call: &Call<'a>, i: usize) -> Fun<'a> {
        if let Some(f) = call.ir_fun(i) {
            return f;
        }
        let env = call.env();
        if let Some(s) = call.step(i) {
            return Fun::of_body(None, env.passes, Body::Step(s), None, None, env.steps, &env.cx.shared.lend());
        }
        let lex = env.lex_rc();
        Fun::new(At::Arg(call.site().expect("a call of written arguments").clone(), i), Some(lex), env.passes, env.steps, &env.cx.shared.lend())
    }

    /// Tells functions apart in memo keys: no two functions that may give different results
    /// have the same one in a process, and a node unchanged keeps its own; `None` for one that
    /// reads variables of the run it is written in, whose results are not memoized.
    #[inline]
    pub fn id(&self) -> Option<u64> {
        self.id
    }

    /// The function's name, or the term written, for errors.
    pub fn name(&self) -> String {
        match &self.body {
            Body::Def(d, _) => d.name.clone(),
            Body::Lambda(l) => ast::show(&l.pipe),
            Body::Arg(args, i) => ast::show(&args[*i]),
            Body::Partial(c) => c.name(),
            Body::Step(_) => "step".into(),
            Body::Ir(f) => f.name(),
        }
    }

    /// What it gives for `x`, as a run of its own, one call deeper.
    pub fn call(&self, x: Value) -> Result<Value, Error> {
        if let Some(e) = super::eval::failed() {
            return Err(e);
        }
        let env = self.own_run();
        scoped(|| env.deeper(|| self.name(), || self.body_on(x, &env)))
    }

    /// `call` with `state` the innermost state of its type in that run.
    pub fn call_with<T: Any>(&self, x: Value, state: Rc<T>) -> Result<Value, Error> {
        if let Some(e) = super::eval::failed() {
            return Err(e);
        }
        let env = self.own_run();
        env.with_state(state, || scoped(|| env.deeper(|| self.name(), || self.body_on(x, &env))))
    }

    /// A run of its own, with no states.
    fn own_run(&self) -> Run<'_> {
        Run::nested(self.passes, self.steps, self.shared.lend())
    }

    fn body_on(&self, x: Value, env: &Run) -> Result<Value, Error> {
        let code = match &self.body {
            Body::Partial(c) => return super::compile::run_closure(env, c, Last::Own(x)),
            Body::Step(s) => return s(Last::Own(x)),
            Body::Ir(f) => return f.call(env, x),
            Body::Def(d, _) => d.pipeline_code(),
            Body::Lambda(l) => l.step(),
            Body::Arg(args, i) => args.code(*i),
        };
        match &self.lex {
            None if let Some(j) = self.cell.as_ref().and_then(|c| c.joint()).filter(|j| !j.plain) => {
                super::compile::joined(env, j, Last::Own(x), &|_, x| code(env, x.value()))
            }
            None => code(env, x),
            Some(l) => {
                let binds = matches!(&self.body, Body::Lambda(f) if f.binds());
                env.within(l.fresh(binds), || code(env, x))
            }
        }
    }

    /// Its body as a call of a built-in that leaves the last parameter to the previous step's
    /// output and whose value arguments do not read that output.
    #[inline]
    pub fn native(&self) -> Option<NativeCall<'_>> {
        if let Body::Ir(f) = &self.body {
            return f.native(self.passes).map(|(builtin, junction)| NativeCall { builtin, junction, fun: self });
        }
        self.native.as_ref().map(|(builtin, site)| NativeCall { builtin, junction: site.cell.junction(), fun: self })
    }

    /// The error a nested run of the run under way recorded and could not return.
    pub fn failed(&self) -> Option<Error> {
        super::eval::failed()
    }
}

impl Compiled {
    /// The function of full name `full` the program defines without parameters besides its
    /// last, as a function argument handle; `None` where it defines none.
    pub fn function(&self, full: &str) -> Option<Fun<'_>> {
        let d = self.defs.iter().find(|d| d.full() == full && d.params.is_empty())?;
        if super::exec::chosen(self) {
            return super::exec::function_of(self, d).ok();
        }
        let shared = Held::Own(Shared::new(super::run::DEFAULT_MAX_DEPTH));
        let l = Lambda::new(super::defs::Call::bare(d), &super::compile::Layout::new());
        Some(Fun::new(At::Lambda(Arc::new(l)), None, self, None, &shared))
    }
}

/// The numbers `Fun::id` gives are multiples of this, the bits below it telling apart the
/// functions of one node.
const STEP: u64 = 64;
/// The bit of the copy of a node fed whole (`Pipe::fed_whole`).
pub(crate) const FED: u64 = 1;
/// The bits below `STEP` past those of the node itself: an argument with no cell of its own is
/// told apart by its position in its call, the first `STEP - FIRST_PLACE` positions.
const FIRST_PLACE: u64 = 2;

static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(STEP);

/// A number no other call of it in the process gives.
pub(crate) fn serial() -> u64 {
    NEXT.fetch_add(STEP, std::sync::atomic::Ordering::Relaxed)
}

/// The next `serial`: those of the nodes and definitions made since are past it.
pub(crate) fn serial_now() -> u64 {
    NEXT.load(std::sync::atomic::Ordering::Relaxed)
}

/// A `serial`, which equality does not look at.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Serial(pub(crate) u64);

impl Serial {
    pub(crate) fn new() -> Serial {
        Serial(serial())
    }
}

impl PartialEq for Serial {
    fn eq(&self, _: &Serial) -> bool {
        true
    }
}

/// The number the function the node `p` is takes: its cell's, or its position in its call
/// (`place`) where it has none.
pub(crate) fn node(p: &Pipe, place: Option<(u64, usize)>) -> Option<u64> {
    match p {
        Pipe::App(_, args) => Some(args.cell.serial()),
        Pipe::Tuple(_, c) | Pipe::Bind(_, _, c) => Some(c.serial()),
        _ => place.filter(|(_, i)| (*i as u64) < STEP - FIRST_PLACE).map(|(s, i)| (s & !(STEP - 1)) + FIRST_PLACE + i as u64),
    }
}

/// How a program tells its function arguments apart (`Fun::id`).
#[derive(Debug, Default)]
pub(crate) struct Ids {
    /// `serial_now` when the program was last read: the nodes numbered past it were made by
    /// its runs, for them alone.
    pub(crate) born: u64,
    /// It replaced a function of the library or prelude it starts with, so the nodes it shares
    /// with other programs may be other functions here.
    pub(crate) redefines: bool,
    /// For such a program, the number of its own each shared node's stands for.
    own: std::sync::Mutex<super::hash::FastMap<u64, u64>>,
}

impl Ids {
    /// The number of the function numbered `n` as a node of `serial` and its low bits.
    pub(crate) fn of(&self, n: u64) -> u64 {
        let (node, low) = (n & !(STEP - 1), n & (STEP - 1));
        if !self.redefines || node >= self.born {
            return n;
        }
        let mut own = self.own.lock().unwrap_or_else(|e| e.into_inner());
        *own.entry(node).or_insert_with(serial) | low
    }
}

impl Clone for Ids {
    fn clone(&self) -> Ids {
        Ids { born: self.born, redefines: self.redefines, own: Default::default() }
    }
}

impl PartialEq for Ids {
    fn eq(&self, _: &Ids) -> bool {
        true
    }
}

/// Whether `p` reads no local variable or parameter of the run it is written in.
pub(crate) fn closed(p: &Pipe) -> bool {
    let (mut names, mut params) = (Vec::new(), Vec::new());
    super::eval::reads(p, &mut names, &mut params);
    names.is_empty() && params.is_empty()
}

/// The body of a `Fun` that is a call of a built-in (`Fun::native`).
pub struct NativeCall<'f> {
    builtin: &'static Builtin,
    junction: Option<&'f Def>,
    fun: &'f (dyn Values + 'f),
}

/// The values of a `Fun`'s call of a built-in, whatever the lifetime of the run it is made in.
trait Values {
    fn values(&self, f: &mut dyn FnMut(&[Value], &[Fun<'_>])) -> Result<(), Error>;
}

impl<'f> NativeCall<'f> {
    /// The built-in called.
    #[inline]
    pub fn builtin(&self) -> &'static Builtin {
        self.builtin
    }

    /// The `@junction` definition the check chose for the call, where it chose one.
    pub fn junction(&self) -> Option<&Def> {
        self.junction
    }

    /// `f` on the values of the call's value arguments and its function arguments, one call
    /// deeper.
    #[inline]
    pub fn with_values<R>(&self, f: impl FnOnce(&[Value], &[Fun<'_>]) -> R) -> Result<R, Error> {
        let (mut f, mut out) = (Some(f), None);
        self.fun.values(&mut |vs, funs| out = f.take().map(|f| f(vs, funs)))?;
        Ok(out.expect("the values of the call"))
    }
}

impl<'a> Values for Fun<'a> {
    fn values(&self, f: &mut dyn FnMut(&[Value], &[Fun<'_>])) -> Result<(), Error> {
        let fun = self;
        if let Body::Ir(i) = &fun.body {
            return fun.shared.deeper(
                || fun.name(),
                || {
                    let run = fun.run.get_or_init(|| Run::nested(fun.passes, None, fun.shared.clone()));
                    i.with_native(run, f)
                },
            );
        }
        let Some((b, args)) = fun.native.as_ref() else { unreachable!("a call of a built-in") };
        fun.shared.deeper(
            || fun.name(),
            || {
                let run = fun.run.get_or_init(|| {
                    let run = Run::nested(fun.passes, fun.steps, fun.shared.clone());
                    if let Some(l) = &fun.lex {
                        run.lex.replace(Some(l.clone()));
                    }
                    run
                });
                let funs = fun.funs.get_or_init(|| {
                    let step = |i: usize| b.sig.param(i).is_some_and(|p| p.ty.is_step());
                    let funs = (0..args.len()).filter(|i| step(*i));
                    funs.map(|i| Fun::new(At::Arg(args.clone(), i), fun.lex.clone(), fun.passes, fun.steps, &fun.shared)).collect()
                });
                let kept = fun.kept.get_or_init(|| Kept::new(run, b, args, args.len()));
                let nothing = &Value::Nothing;
                let last = Last::Ref(nothing);
                super::eval::with_kept_values(run, b, args, kept, Some(nothing), last, |vs, _| f(vs, funs))
            },
        )
    }
}
