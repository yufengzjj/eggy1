//! What a native function is given besides its last parameter: the call's arguments, the values
//! of its value arguments and the run it is in.

use super::compile::Site;
use super::error::Error;
use super::eval::{Run, Last, Value, run_arg};
use super::rep::Arg;
use super::traits::{Dict, WhereDicts};
use std::any::Any;
use std::rc::Rc;
use std::sync::Arc;

/// The step a junction's call is given as its first argument: the code of the site, fed
/// each value the junction fills.
pub(crate) type Step<'c> = &'c (dyn Fn(Last) -> Result<Value, Error> + 'c);

/// A call of a native function, made on the stack for each call.
pub struct Call<'c> {
    args: &'c Arc<Site>,
    values: &'c [Value],
    env: &'c Run<'c>,
    step: Option<Step<'c>>,
}

impl<'c> Call<'c> {
    #[inline]
    pub(crate) fn new(args: &'c Arc<Site>, values: &'c [Value], env: &'c Run<'c>) -> Call<'c> {
        Call { args, values, env, step: None }
    }

    /// The call `args` of a junction's built-in, `step` its first argument.
    #[inline]
    pub(crate) fn of_step(args: &'c Arc<Site>, env: &'c Run<'c>, step: Step<'c>) -> Call<'c> {
        Call { args, values: &[], env, step: Some(step) }
    }

    /// The step argument `i` is, where it is the step of a junction.
    #[inline]
    pub(crate) fn step(&self, i: usize) -> Option<Step<'c>> {
        self.step.filter(|_| i == 0)
    }

    /// The arguments as written, function arguments among them, as code runs them.
    #[inline]
    pub(crate) fn args(&self) -> &'c Arc<Site> {
        self.args
    }

    /// The values of the value arguments, `Value::Nothing` in the places of the others.
    #[inline]
    pub fn values(&self) -> &'c [Value] {
        self.values
    }

    /// The value of the value argument `i`.
    #[inline]
    pub fn value(&self, i: usize) -> &'c Value {
        &self.values[i]
    }

    /// The value argument `i` read as the type of its parameter.
    #[inline]
    pub fn arg<A: Arg>(&self, i: usize) -> A::Of<'c> {
        A::arg(&self.values[i])
    }

    #[inline]
    pub(crate) fn env(&self) -> &'c Run<'c> {
        self.env
    }

    /// How many arguments the call writes.
    #[inline]
    pub fn arg_count(&self) -> usize {
        self.args.len()
    }

    /// `f` as a scope: the assignments it makes end with it.
    pub fn scoped<R>(&self, f: impl FnOnce() -> R) -> R {
        super::eval::scoped(f)
    }

    /// The function argument `i` applied to `v`, its result made the value its parameter takes.
    #[inline]
    pub fn run(&self, i: usize, v: Value) -> Result<Value, Error> {
        if let Some(e) = super::eval::failed() {
            return Err(e);
        }
        match self.step(i) {
            Some(s) => s(Last::Own(v)),
            None => run_arg(self.args, i, v, self.env),
        }
    }

    /// Whether the condition argument `i` is not 0 for `v`; false where it fails, which the
    /// run then gives.
    #[inline]
    pub fn holds(&self, i: usize, v: &Value) -> bool {
        let n = match self.step(i) {
            Some(s) => s(Last::Ref(v)).and_then(|w| match w {
                Value::Word(n) => Ok(n),
                w => Err(super::eval::no_word_of("step", &w)),
            }),
            None => self.args.cond_code(i)(self.env, v),
        };
        n.unwrap_or_else(|e| {
            super::eval::fail(&e);
            0
        }) != 0
    }

    /// The innermost state of type `T` (`Run::with_state`).
    #[inline]
    pub fn state<T: Any>(&self) -> Option<Rc<T>> {
        self.env.state::<T>()
    }

    /// `f` with `v` as the innermost state of its type, for this run and the runs it starts.
    #[inline]
    pub fn with_state<T: Any, R>(&self, v: Rc<T>, f: impl FnOnce() -> R) -> R {
        self.env.with_state(v, f)
    }

    /// The dictionaries of the constraints of the function called, in the order of its
    /// declaration's `where`.
    pub(crate) fn dicts(&self) -> Arc<[Dict]> {
        self.env.state::<WhereDicts>().map_or_else(|| Arc::from([]), |w| w.0.clone())
    }

    /// The error a nested run of the run under way recorded and could not return.
    pub fn failed(&self) -> Option<Error> {
        super::eval::failed()
    }

    /// A number that tells the run the call is in from the other runs under way.
    #[inline]
    pub fn run_id(&self) -> usize {
        self.env as *const Run as usize
    }
}
