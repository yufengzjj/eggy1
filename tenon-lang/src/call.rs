//! What a native function is given besides its last parameter: the call's arguments, the values
//! of its value arguments and the run it is in.

use super::compile::Site;
use super::error::Error;
use super::eval::{Run, Last, Value, run_arg};
use super::traits::{Dict, WhereDicts};
use std::sync::Arc;

/// The step a junction's call is given as its first argument: the code of the site, fed
/// each value the junction fills.
pub(crate) type Step<'c> = &'c (dyn Fn(Last) -> Result<Value, Error> + 'c);

/// A call of a native function, made on the stack for each call.
pub struct Call<'c> {
    args: Args<'c>,
    values: &'c [Value],
    env: &'c Run<'c>,
    step: Option<Step<'c>>,
}

/// Where a call's function arguments come from: the arguments as written, which code runs, or
/// the closures the IR's code made of them (`exec`).
#[derive(Clone, Copy)]
enum Args<'c> {
    Site(&'c Arc<Site>),
    Ir(&'c dyn IrArgs),
}

/// The function arguments of a call the code of the IR makes, by their place among the
/// arguments.
pub(crate) trait IrArgs {
    fn len(&self) -> usize;
    /// The function argument `i` applied to `v`.
    fn run(&self, i: usize, v: Value) -> Result<Value, Error>;
    /// What the function argument `i` is written as, for errors.
    fn name(&self, i: usize) -> String;
}

impl<'c> Call<'c> {
    #[inline]
    pub(crate) fn new(args: &'c Arc<Site>, values: &'c [Value], env: &'c Run<'c>) -> Call<'c> {
        Call { args: Args::Site(args), values, env, step: None }
    }

    /// The call whose function arguments `args` gives, the values of the others `values`.
    #[inline]
    pub(crate) fn of_ir(args: &'c dyn IrArgs, values: &'c [Value], env: &'c Run<'c>) -> Call<'c> {
        Call { args: Args::Ir(args), values, env, step: None }
    }

    /// The call `args` of a junction's built-in, `step` its first argument.
    #[inline]
    pub(crate) fn of_step(args: &'c Arc<Site>, env: &'c Run<'c>, step: Step<'c>) -> Call<'c> {
        Call { args: Args::Site(args), values: &[], env, step: Some(step) }
    }

    /// The step argument `i` is, where it is the step of a junction.
    #[inline]
    pub(crate) fn step(&self, i: usize) -> Option<Step<'c>> {
        self.step.filter(|_| i == 0)
    }

    /// The arguments as written, function arguments among them, as code runs them; none for a
    /// call the code of the IR makes.
    #[inline]
    pub(crate) fn site(&self) -> Option<&'c Arc<Site>> {
        match self.args {
            Args::Site(s) => Some(s),
            Args::Ir(_) => None,
        }
    }

    /// What the function argument `i` of a call the code of the IR makes is written as.
    #[inline]
    pub(crate) fn ir_name(&self, i: usize) -> Option<String> {
        match self.args {
            Args::Site(_) => None,
            Args::Ir(a) => Some(a.name(i)),
        }
    }

    /// The values of the value arguments, `Value::Nothing` in the places of the others.
    #[inline]
    pub(crate) fn values(&self) -> &'c [Value] {
        self.values
    }

    /// The value of the value argument `i`.
    #[inline]
    pub(crate) fn value(&self, i: usize) -> &'c Value {
        &self.values[i]
    }

    #[inline]
    pub(crate) fn env(&self) -> &'c Run<'c> {
        self.env
    }

    /// How many arguments the call writes.
    #[inline]
    pub(crate) fn arg_count(&self) -> usize {
        match self.args {
            Args::Site(s) => s.len(),
            Args::Ir(a) => a.len(),
        }
    }

    /// The context of the run the call is in.
    #[inline]
    pub(crate) fn cx(&self) -> &'c super::eval::Cx<'c> {
        &self.env.cx
    }

    /// The function argument `i` applied to `v`, its result made the value its parameter takes.
    #[inline]
    pub(crate) fn run(&self, i: usize, v: Value) -> Result<Value, Error> {
        if let Some(e) = super::eval::failed() {
            return Err(e);
        }
        match (self.step(i), self.args) {
            (Some(s), _) => s(Last::Own(v)),
            (None, Args::Site(s)) => run_arg(s, i, v, self.env),
            (None, Args::Ir(a)) => a.run(i, v),
        }
    }

    /// Whether the condition argument `i` is not 0 for `v`; false where it fails, which the
    /// run then gives.
    #[inline(always)]
    pub(crate) fn holds(&self, i: usize, v: &Value) -> bool {
        self.test(i, v).unwrap_or_else(|e| {
            super::eval::fail(&e);
            false
        })
    }

    /// Whether the condition argument `i` is not 0 for `v`.
    #[inline(always)]
    pub(crate) fn test(&self, i: usize, v: &Value) -> Result<bool, Error> {
        let word = |w: Value| match w {
            Value::Word(n) => Ok(n),
            w => Err(super::eval::no_word_of("step", &w)),
        };
        let n = match (self.step(i), self.args) {
            (Some(s), _) => s(Last::Ref(v)).and_then(word),
            (None, Args::Site(s)) => s.cond_code(i)(self.env, v),
            (None, Args::Ir(a)) => a.run(i, v.clone()).and_then(word),
        };
        n.map(|n| n != 0)
    }

    /// The dictionaries of the constraints of the function called, in the order of its
    /// declaration's `where`.
    pub(crate) fn dicts(&self) -> Arc<[Dict]> {
        self.env.state::<WhereDicts>().map_or_else(|| Arc::from([]), |w| w.0.clone())
    }

    /// The error a nested run of the run under way recorded and could not return.
    pub(crate) fn failed(&self) -> Option<Error> {
        super::eval::failed()
    }
}
