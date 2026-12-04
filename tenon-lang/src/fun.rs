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
    /// A call with parameters left, the previous step's output the last (`ast::Apply`), and the
    /// arguments it was given so far.
    Partial(Closure),
}

impl Body<'_> {
    fn pipe(&self) -> &Pipe {
        match self {
            Body::Def(_, p) => p,
            Body::Term(p, _) => p,
            Body::Partial(c) => &c.body,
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
    ) -> Fun<'a> {
        let native = match body.pipe() {
            Pipe::App(ast::Fun::Builtin(b), args)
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

    /// The function `arg` written in the run `lex`: a parameter's argument or a function
    /// variable's closure, as written where they come from, and a function without
    /// parameters by the definition a call runs.
    fn new(arg: &Pipe, lex: Option<&Rc<Lex>>, passes: &'a Compiled) -> Fun<'a> {
        let (mut at, mut p, mut lex) = (arg as *const Pipe as u64, arg.clone(), lex.cloned());
        loop {
            (at, p, lex) = match &p {
                Pipe::Var(Slot::Param(i, _, _)) => {
                    let f = lex.as_ref().and_then(|l| l.frame.clone());
                    let f = f.expect("a parameter outside the body of its function");
                    (&f.args[*i] as *const Pipe as u64, f.args[*i].clone(), Some(f.caller.clone()))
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
                    (Arc::as_ptr(&c.body) as u64, (*c.body).clone(), Some(c.lex.clone()))
                }
                Pipe::Apply(a) => {
                    let l = lex.as_ref().expect("a call written in a run");
                    let c = super::eval::partial_closure(a, l);
                    return Fun::of_body(None, passes, Body::Partial(c), None, None);
                }
                Pipe::App(ast::Fun::Def(c), args) if c.def.late() => {
                    let d = c.latest_def(&passes.defs);
                    if !d.bare() {
                        at ^= (Arc::as_ptr(d) as u64).rotate_left(32);
                        break;
                    }
                    let id = Some(Arc::as_ptr(d) as u64);
                    let own = passes.defs.get(d.slot.unwrap_or(usize::MAX));
                    let own = own.filter(|e| Arc::ptr_eq(e, d));
                    let body = match own {
                        Some(d) => Body::Def(d, &d.pipeline),
                        None => Body::Term((*d.pipeline).clone(), Some(d.clone())),
                    };
                    return Fun::of_body(id, passes, body, None, Some(args.cell.clone()));
                }
                _ => break,
            };
        }
        let bare = lex.as_ref().is_none_or(|l| l.frame.is_none() && l.regs.borrow().is_empty());
        // A junction's step is made for one run of the junction: its address is no lasting key.
        let id = (!matches!(p, Pipe::Step(_)) && (bare || closed(&p))).then_some(at);
        Fun::of_body(id, passes, Body::Term(p, None), lex, None)
    }

    /// The function argument `i` of the call `call`.
    pub fn of(call: &Call<'a>, i: usize) -> Fun<'a> {
        let env = call.env();
        Fun::new(&call.args()[i], Some(&env.lex.borrow()), env.passes)
    }

    /// Tells functions apart in memo keys: the definition run, or the term written; `None` for
    /// one that reads variables of the run it is written in, whose results are not memoized.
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
            Body::Partial(c) => ast::show(&c.body),
        }
    }

    /// What it gives for `x`, as a run of its own, one call deeper.
    pub fn call(&self, x: Value) -> Result<Value, Error> {
        let env = Env::new(self.passes);
        scoped(|| deeper(|| self.name(), || self.body_on(x, &env)))
    }

    /// `call` with `state` the innermost state of its type in that run.
    pub fn call_with<T: Any>(&self, x: Value, state: Rc<T>) -> Result<Value, Error> {
        let env = Env::new(self.passes);
        env.with_state(state, || scoped(|| deeper(|| self.name(), || self.body_on(x, &env))))
    }

    fn body_on(&self, x: Value, env: &Env) -> Result<Value, Error> {
        if let Body::Partial(c) = &self.body {
            return env.run_closure(c, Last::Own(x));
        }
        let p = self.body.pipe();
        match &self.lex {
            None if let Some(c) = self.cell.as_ref().filter(|c| c.joint().is_some_and(|j| !j.plain)) => {
                fed(env, c, Last::Own(x), |x| apply_arg(p, x.value(), env))
            }
            None => apply_arg(p, x, env),
            Some(l) => {
                let outer = env.lex.replace(l.clone());
                let out = apply_arg(p, x, env);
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
        Some(Fun::new(&super::defs::Call::bare(d), None, self))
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
                    funs.map(|(_, a)| Fun::new(a, lex, fun.passes)).collect()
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

fn call_args(p: &Pipe) -> &Args {
    match p {
        Pipe::App(_, args) => args,
        _ => unreachable!("a call"),
    }
}
