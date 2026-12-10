//! A function argument of a native call, as a handle a library runs on values: as a run of its
//! own, or at once where its body is a call of a built-in (`NativeCall`).

use crate::sema::ast::Pipe;
use super::builtins::Builtin;
use crate::sema::defs::Def;
use crate::error::Error;
use crate::interp::eval::{Held, Run, Shared, Value, scoped};
use crate::interp::exec::{FnRef, IrFun};
use crate::sema::program::Compiled;
use std::any::Any;
use std::cell::OnceCell;
use std::rc::Rc;
use std::sync::Arc;

/// A function argument, resolved where the call that gives it runs.
pub struct Fun<'a> {
    id: Option<u64>,
    passes: &'a Compiled,
    body: IrFun<'a>,
    /// What its runs share with the run it is made in.
    shared: Held<'a, Shared>,
    /// The run its value arguments are evaluated in, made on first use.
    run: OnceCell<Run<'a>>,
}

impl<'a> Fun<'a> {
    /// The function `f` the code of the IR runs, in the run `env`.
    pub(crate) fn ir(f: FnRef<'a>, env: &'a Run<'a>) -> Fun<'a> {
        Fun { id: f.id(), passes: env.passes, body: IrFun::new(f), shared: env.cx.shared.lend(), run: OnceCell::new() }
    }

    /// The function `f` the code of the IR runs, in runs of its own.
    pub(crate) fn ir_own(f: FnRef<'a>, passes: &'a Compiled, literals: std::rc::Rc<[crate::interp::eval::Value]>) -> Fun<'a> {
        let shared = Held::Own(Shared::new(crate::interp::run::DEFAULT_MAX_DEPTH, literals));
        Fun { id: f.id(), passes, body: IrFun::new(f), shared, run: OnceCell::new() }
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
        self.body.name()
    }

    /// What it gives for `x`, as a run of its own, one call deeper.
    pub fn call(&self, x: Value) -> Result<Value, Error> {
        if let Some(e) = crate::interp::eval::failed() {
            return Err(e);
        }
        let env = self.own_run();
        scoped(|| env.deeper(|| self.name(), || self.body.call(&env, x)))
    }

    /// `call` with `state` the innermost state of its type in that run.
    pub fn call_with<T: Any>(&self, x: Value, state: Rc<T>) -> Result<Value, Error> {
        if let Some(e) = crate::interp::eval::failed() {
            return Err(e);
        }
        let env = self.own_run();
        env.with_state(state, || scoped(|| env.deeper(|| self.name(), || self.body.call(&env, x))))
    }

    /// A run of its own, with no states.
    fn own_run(&self) -> Run<'_> {
        Run::nested(self.passes, self.shared.lend())
    }

    /// Its body as a call of a built-in that leaves the last parameter to the previous step's
    /// output and whose value arguments do not read that output.
    #[inline]
    pub fn native(&self) -> Option<NativeCall<'_>> {
        self.body.native(self.passes).map(|(builtin, junction)| NativeCall { builtin, junction, fun: Source::Of(self) })
    }

    /// `native`, the call holding the function.
    pub(crate) fn into_native(self) -> Option<NativeCall<'a>> {
        let (builtin, junction) = self.body.native(self.passes)?;
        Some(NativeCall { builtin, junction, fun: Source::Own(Box::new(self)) })
    }

    /// The error a nested run of the run under way recorded and could not return.
    pub fn failed(&self) -> Option<Error> {
        crate::interp::eval::failed()
    }
}

impl Compiled {
    /// The function of full name `full` the program defines without parameters besides its
    /// last, as a function argument handle; `None` where it defines none.
    pub fn function(&self, full: &str) -> Option<Fun<'_>> {
        let full = crate::sym::Full::find(full)?;
        let d = self.defs.iter().find(|d| d.full() == full && d.params.is_empty())?;
        crate::interp::exec::function_of(self, d).ok()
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
    own: std::sync::Mutex<crate::hash::FastMap<u64, u64>>,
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
pub(crate) fn closed(p: &Pipe, found: &mut crate::sema::ast::Facts<()>) -> bool {
    crate::interp::eval::reads_none(p, &mut Vec::new(), found)
}

/// The body of a `Fun` that is a call of a built-in (`Fun::native`).
pub struct NativeCall<'f> {
    builtin: &'static Builtin,
    junction: Option<Arc<Def>>,
    fun: Source<'f>,
}

/// The `Fun` a `NativeCall` is of: borrowed, or its own.
enum Source<'f> {
    Of(&'f (dyn Values + 'f)),
    Own(Box<Fun<'f>>),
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
        self.junction.as_deref()
    }

    /// `f` on the values of the call's value arguments and its function arguments, one call
    /// deeper.
    #[inline]
    pub fn with_values<R>(&self, f: impl FnOnce(&[Value], &[Fun<'_>]) -> R) -> Result<R, Error> {
        let (mut f, mut out) = (Some(f), None);
        let fun: &dyn Values = match &self.fun {
            Source::Of(f) => *f,
            Source::Own(f) => &**f,
        };
        fun.values(&mut |vs, funs| out = f.take().map(|f| f(vs, funs)))?;
        Ok(out.expect("the values of the call"))
    }
}

impl<'a> Values for Fun<'a> {
    fn values(&self, f: &mut dyn FnMut(&[Value], &[Fun<'_>])) -> Result<(), Error> {
        self.shared.deeper(
            || self.name(),
            || {
                let run = self.run.get_or_init(|| Run::nested(self.passes, self.shared.clone()));
                self.body.with_native(run, f)
            },
        )
    }
}
