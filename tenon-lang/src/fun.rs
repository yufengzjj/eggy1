//! A function argument of a native call, as a handle a library runs on values: as a run of its
//! own, or at once where its body is a call of a built-in (`NativeCall`).

use super::ast::{self, Args, Cell, Holds, Pipe, Slot};
use super::builtins::Builtin;
use super::call::Call;
use super::defs::Def;
use super::error::Error;
use super::eval::{Closure, Env, Kept, Last, Lex, Value, apply_arg, deeper, fed, scoped};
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
    /// The built-in its body calls where `native` gives one.
    native: Option<&'static Builtin>,
    /// The function arguments of that call, made on first use.
    funs: OnceCell<Box<[Fun<'a>]>>,
    /// The run its value arguments are evaluated in, made on first use.
    run: OnceCell<Env<'a>>,
    /// Their values, kept from one call at once to the next (`Kept`), made on first use.
    kept: OnceCell<Kept>,
}

/// What a `Fun` runs.
enum Body<'a> {
    /// A function without parameters of `Fun::passes`, and its body as a pipeline on the value
    /// it is given.
    Def(&'a Def, &'a Pipe),
    /// A term as written, and the function without parameters it is the body of, if any.
    Term(Pipe, Option<Arc<Def>>),
    /// The argument at a position of a call.
    Arg(Args, usize),
    /// A call with parameters left, the previous step's output the last (`ast::Apply`), and the
    /// arguments it was given so far.
    Partial(Closure),
    /// The step a junction's call is given.
    Step(super::call::Step<'a>),
}

impl Body<'_> {
    fn pipe(&self) -> Option<&Pipe> {
        Some(match self {
            Body::Def(_, p) => p,
            Body::Term(p, _) => p,
            Body::Arg(args, i) => &args[*i],
            Body::Partial(c) => &c.body,
            Body::Step(_) => return None,
        })
    }
}

impl<'a> Fun<'a> {
    fn of_body(
        id: Option<u64>,
        passes: &'a Compiled,
        body: Body<'a>,
        lex: Option<Rc<Lex>>,
        cell: Option<Cell>,
    ) -> Fun<'a> {
        let native = match body.pipe() {
            Some(Pipe::App(ast::Fun::Builtin(b), args))
                if super::flow::written_last_at(b, args).is_none()
                    && !super::check::reads_beside(args, &b.sig.params) =>
            {
                b.as_static()
            }
            _ => None,
        };
        let (funs, run, kept) = Default::default();
        Fun { id, passes, body, lex, cell, native, funs, run, kept }
    }

    /// The function `arg` written in the run `lex`, the argument at `site` (the call's
    /// arguments, the position): a parameter's argument or a function variable's closure, as
    /// written where they come from, and a function without parameters by the definition a
    /// call runs.
    fn new(arg: &Pipe, lex: Option<&Rc<Lex>>, passes: &'a Compiled, site: Option<(Args, usize)>) -> Fun<'a> {
        let (mut p, mut lex, mut site) = (arg.clone(), lex.cloned(), site);
        loop {
            (p, lex, site) = match &p {
                Pipe::Var(Slot::Param(i, _, _)) => {
                    let f = lex.as_ref().and_then(|l| l.frame.clone());
                    let f = f.expect("a parameter outside the body of its function");
                    (f.args[*i].clone(), Some(f.caller.clone()), Some((f.args.clone(), *i)))
                }
                Pipe::Var(x @ (Slot::Local(_, Holds::Fn(..)) | Slot::Given(_))) => {
                    let c = match (x, lex.as_ref()) {
                        (Slot::Local(n, _), Some(l)) => l.regs.borrow().get(n).cloned(),
                        (Slot::Given(k), Some(l)) => l.given.get(*k).cloned().flatten(),
                        _ => None,
                    };
                    let Some(Value::Fn(c)) = c else {
                        unreachable!("{p:?} holds no function value")
                    };
                    if matches!(*c.body, Pipe::Apply(_)) {
                        return Fun::of_body(None, passes, Body::Partial(c), None, None);
                    }
                    ((*c.body).clone(), Some(c.lex.clone()), None)
                }
                Pipe::Apply(a) => {
                    let l = lex.as_ref().expect("a call written in a run");
                    let c = super::eval::partial_closure(a, l);
                    return Fun::of_body(None, passes, Body::Partial(c), None, None);
                }
                Pipe::App(ast::Fun::Def(c), args) if c.def.late() => {
                    let d = c.latest_def(&passes.defs);
                    if !d.bare() {
                        break;
                    }
                    // Fed as it is, it is the definition wherever it is written.
                    let plain = args.cell.joint().is_none_or(|j| j.plain);
                    let id = passes.ids.of(if plain { d.serial.0 } else { args.cell.serial() });
                    let own = passes.defs.get(d.slot.unwrap_or(usize::MAX));
                    let own = own.filter(|e| Arc::ptr_eq(e, d));
                    let body = match own {
                        Some(d) => Body::Def(d, &d.pipeline),
                        None => Body::Term((*d.pipeline).clone(), Some(d.clone())),
                    };
                    return Fun::of_body(Some(id), passes, body, None, Some(args.cell.clone()));
                }
                _ => break,
            };
        }
        let bare = lex.as_ref().is_none_or(|l| l.frame.is_none() && l.regs.borrow().is_empty());
        // A junction's step is made for one run of the junction.
        let place = site.as_ref().map(|(a, i)| (a.cell.serial(), *i));
        let id = (!matches!(p, Pipe::Step(_)) && (bare || closed(&p))).then(|| node(&p, place)).flatten();
        let body = match site {
            Some((args, i)) => Body::Arg(args, i),
            None => Body::Term(p, None),
        };
        Fun::of_body(id.map(|n| passes.ids.of(n)), passes, body, lex, None)
    }

    /// The function argument `i` of the call `call`.
    pub fn of(call: &Call<'a>, i: usize) -> Fun<'a> {
        let env = call.env();
        if let Some(s) = call.step(i) {
            return Fun::of_body(None, env.passes, Body::Step(s), None, None);
        }
        let args = call.args();
        Fun::new(&args[i], Some(&env.lex.borrow()), env.passes, Some((args.clone(), i)))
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
            Body::Term(_, Some(d)) => d.name.clone(),
            Body::Term(p, None) => ast::show(p),
            Body::Arg(args, i) => ast::show(&args[*i]),
            Body::Partial(c) => ast::show(&c.body),
            Body::Step(_) => "step".into(),
        }
    }

    /// What it gives for `x`, as a run of its own, one call deeper.
    pub fn call(&self, x: Value) -> Result<Value, Error> {
        if let Some(e) = super::eval::failed() {
            return Err(e);
        }
        let env = Env::new(self.passes);
        scoped(|| deeper(|| self.name(), || self.body_on(x, &env)))
    }

    /// `call` with `state` the innermost state of its type in that run.
    pub fn call_with<T: Any>(&self, x: Value, state: Rc<T>) -> Result<Value, Error> {
        if let Some(e) = super::eval::failed() {
            return Err(e);
        }
        let env = Env::new(self.passes);
        env.with_state(state, || scoped(|| deeper(|| self.name(), || self.body_on(x, &env))))
    }

    fn body_on(&self, x: Value, env: &Env) -> Result<Value, Error> {
        let code = match &self.body {
            Body::Partial(c) => return env.run_closure(c, Last::Own(x)),
            Body::Step(s) => return s(Last::Own(x)),
            Body::Def(d, _) => Some(d.pipeline_code()),
            Body::Term(_, Some(d)) => Some(d.pipeline_code()),
            Body::Arg(args, i) => Some(args.code(*i)),
            Body::Term(_, None) => None,
        };
        let p = self.body.pipe().expect("a term");
        let run = |x: Value| match code {
            Some(c) => c(env, x),
            None => apply_arg(p, x, env),
        };
        match &self.lex {
            None if let Some(c) = self.cell.as_ref().filter(|c| c.joint().is_some_and(|j| !j.plain)) => {
                fed(env, c, Last::Own(x), |x| run(x.value()))
            }
            None => run(x),
            Some(l) => {
                let outer = env.lex.replace(l.clone());
                let out = run(x);
                env.lex.replace(outer);
                out
            }
        }
    }

    /// Its body as a call of a built-in that leaves the last parameter to the previous step's
    /// output and whose value arguments do not read that output.
    #[inline]
    pub fn native(&self) -> Option<NativeCall<'_, 'a>> {
        self.native.map(|builtin| NativeCall { builtin, fun: self })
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
        Some(Fun::new(&super::defs::Call::bare(d), None, self, None))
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
fn node(p: &Pipe, place: Option<(u64, usize)>) -> Option<u64> {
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
    fn of(&self, n: u64) -> u64 {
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
pub struct NativeCall<'f, 'a> {
    builtin: &'static Builtin,
    fun: &'f Fun<'a>,
}

impl<'f, 'a> NativeCall<'f, 'a> {
    /// The built-in called.
    #[inline]
    pub fn builtin(&self) -> &'static Builtin {
        self.builtin
    }

    /// The `@junction` definition the check chose for the call, where it chose one.
    pub fn junction(&self) -> Option<&Def> {
        call_args(self.fun.body.pipe()).cell.junction()
    }

    /// `f` on the values of the call's value arguments and its function arguments, one call
    /// deeper.
    #[inline]
    pub fn with_values<R>(
        &self,
        f: impl FnOnce(&[Value], &'f [Fun<'a>]) -> R,
    ) -> Result<R, Error> {
        let (fun, b) = (self.fun, self.builtin);
        let args = call_args(fun.body.pipe());
        deeper(
            || fun.name(),
            || {
                let run = fun.run.get_or_init(|| {
                    let run = Env::new(fun.passes);
                    if let Some(l) = &fun.lex {
                        run.lex.replace(l.clone());
                    }
                    run
                });
                let funs = fun.funs.get_or_init(|| {
                    let lex = fun.lex.as_ref();
                    let step = |i: usize| b.sig.param(i).is_some_and(|p| p.ty.is_step());
                    let funs = args.iter().enumerate().filter(|(i, _)| step(*i));
                    funs.map(|(i, a)| Fun::new(a, lex, fun.passes, Some((args.clone(), i)))).collect()
                });
                let kept = fun.kept.get_or_init(|| Kept::new(run, b, args, args.len()));
                let nothing = &Value::Nothing;
                let last = Last::Ref(nothing);
                super::eval::with_kept_values(run, b, args, kept, Some(nothing), last, |vs, _| {
                    f(vs, funs)
                })
            },
        )
    }
}

fn call_args(p: Option<&Pipe>) -> &Args {
    match p {
        Some(Pipe::App(_, args)) => args,
        _ => unreachable!("a call"),
    }
}
