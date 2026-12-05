//! What a native function is given besides its last parameter: the call's arguments, the values
//! of its value arguments and the run it is in.

use super::error::Error;
use super::eval::{Run, Value};
use super::traits::{Dict, WhereDicts};
use std::sync::Arc;

/// A call of a native function, made on the stack for each call.
pub struct Call<'c> {
    args: &'c dyn IrArgs,
    values: &'c [Value],
    env: &'c Run<'c>,
}

/// The function arguments of a call, by their place among the arguments.
pub(crate) trait IrArgs {
    fn len(&self) -> usize;
    /// The function argument `i` applied to `v`.
    fn run(&self, i: usize, v: Value) -> Result<Value, Error>;
    /// The function argument `i` as a handle.
    fn fun(&self, i: usize) -> super::fun::Fun<'_>;
}

impl<'c> Call<'c> {
    /// The call whose function arguments `args` gives, the values of the others `values`.
    #[inline]
    pub(crate) fn of_ir(args: &'c dyn IrArgs, values: &'c [Value], env: &'c Run<'c>) -> Call<'c> {
        Call { args, values, env }
    }

    /// The function argument `i` as a handle.
    #[inline]
    pub(crate) fn fun(&self, i: usize) -> super::fun::Fun<'c> {
        self.args.fun(i)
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
        self.args.len()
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
        self.args.run(i, v)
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
        self.args.run(i, v.clone()).and_then(word).map(|n| n != 0)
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
