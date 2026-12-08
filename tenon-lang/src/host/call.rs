//! What a native function is given besides its last parameter: the call's arguments, the values
//! of its value arguments and the run it is in.

use crate::error::Error;
use crate::interp::eval::{Run, Value};
use crate::types::traits::{Dict, WhereDicts};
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
    /// Whether the condition argument `i` is not 0 for `v`.
    #[inline]
    fn test(&self, i: usize, v: &Value) -> Result<bool, Error> {
        nonzero(self.run(i, v.clone())?)
    }
    /// The function argument `i` as a handle.
    fn fun(&self, i: usize) -> super::fun::Fun<'_>;
}

/// Whether the value a condition gave is a number other than 0.
#[inline]
pub(crate) fn nonzero(v: Value) -> Result<bool, Error> {
    match v {
        Value::Word(n) => {
            std::mem::forget(v);
            Ok(n != 0)
        }
        w => Err(crate::interp::eval::no_word_of("step", &w)),
    }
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

    /// How many arguments the call writes.
    #[inline]
    pub(crate) fn arg_count(&self) -> usize {
        self.args.len()
    }

    /// The context of the run the call is in.
    #[inline]
    pub(crate) fn cx(&self) -> &'c crate::interp::eval::Cx<'c> {
        &self.env.cx
    }

    /// The function argument `i` applied to `v`, its result made the value its parameter takes.
    #[inline(always)]
    pub(crate) fn run(&self, i: usize, v: Value) -> Result<Value, Error> {
        if let Some(e) = crate::interp::eval::failed() {
            return Err(e);
        }
        self.args.run(i, v)
    }

    /// Whether the condition argument `i` is not 0 for `v`.
    #[inline(always)]
    pub(crate) fn test(&self, i: usize, v: &Value) -> Result<bool, Error> {
        self.args.test(i, v)
    }

    /// The dictionaries of the constraints of the function called, in the order of its
    /// declaration's `where`.
    pub(crate) fn dicts(&self) -> Arc<[Dict]> {
        self.env.state::<WhereDicts>().map_or_else(|| Arc::from([]), |w| w.0.clone())
    }
}
