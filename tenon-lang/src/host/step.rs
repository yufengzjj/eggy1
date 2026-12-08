//! The function parameters of typed host functions: `Step` (a function from one value to
//! another), `Cond` (a condition on a value) and `TailParam` (a `@tail` parameter, which the
//! result `Tail` has called), and `RunStep`, `RunCond`, which a call's function argument is to
//! them in a run in process.

use crate::error::Error;
use crate::interp::eval::Cx;
use super::fun::NativeCall;
use super::rep::Data;
use std::marker::PhantomData;

/// A function a host function is given: `call` runs it on `x` in the run of `cx`, the context
/// the host function was given.
pub trait Step<A, B> {
    fn call(&self, cx: &Cx, x: A) -> Result<B, Error>;
    /// Tells functions apart in memo keys (`Fun::id`).
    fn id(&self, cx: &Cx) -> Option<u64>;
    /// Its name, or the term written, for errors.
    fn name(&self, cx: &Cx) -> String;
    /// Its body as a call of a built-in, where the code that runs it has one (`Fun::native`).
    fn native<'x>(&self, _: &'x Cx<'x>) -> Option<NativeCall<'x>> {
        None
    }
}

/// A condition a host function is given: whether it holds for `x`; an error where it fails.
pub trait Cond<A> {
    fn holds(&self, cx: &Cx, x: &A) -> Result<bool, Error>;
    fn id(&self, cx: &Cx) -> Option<u64>;
    fn name(&self, cx: &Cx) -> String;
}

impl<A, B, S: Step<A, B> + ?Sized> Step<A, B> for &S {
    #[inline(always)]
    fn call(&self, cx: &Cx, x: A) -> Result<B, Error> {
        (**self).call(cx, x)
    }

    fn id(&self, cx: &Cx) -> Option<u64> {
        (**self).id(cx)
    }

    fn name(&self, cx: &Cx) -> String {
        (**self).name(cx)
    }

    fn native<'x>(&self, cx: &'x Cx<'x>) -> Option<NativeCall<'x>> {
        (**self).native(cx)
    }
}

impl<A, C: Cond<A> + ?Sized> Cond<A> for &C {
    #[inline(always)]
    fn holds(&self, cx: &Cx, x: &A) -> Result<bool, Error> {
        (**self).holds(cx, x)
    }

    fn id(&self, cx: &Cx) -> Option<u64> {
        (**self).id(cx)
    }

    fn name(&self, cx: &Cx) -> String {
        (**self).name(cx)
    }
}

/// The function argument at a position of the call whose context it is given, as a `Step`: the
/// type a host function generic in its steps is registered at (`typed!(map::<Value, Value,
/// RunStep<Value, Value>>)`).
pub struct RunStep<A, B> {
    i: usize,
    _ab: PhantomData<fn(A) -> B>,
}

impl<A, B> RunStep<A, B> {
    #[inline]
    pub(crate) fn new(i: usize) -> RunStep<A, B> {
        RunStep { i, _ab: PhantomData }
    }
}

impl<A: Data, B: Data> Step<A, B> for RunStep<A, B> {
    #[inline(always)]
    fn call(&self, cx: &Cx, x: A) -> Result<B, Error> {
        cx.call().run(self.i, x.make()).map(B::read)
    }

    fn id(&self, cx: &Cx) -> Option<u64> {
        cx.call().fun(self.i).id()
    }

    fn name(&self, cx: &Cx) -> String {
        cx.call().fun(self.i).name()
    }

    fn native<'x>(&self, cx: &'x Cx<'x>) -> Option<NativeCall<'x>> {
        cx.call().fun(self.i).into_native()
    }
}

/// The condition argument at a position of the call whose context it is given, as a `Cond`.
pub struct RunCond<A> {
    i: usize,
    _a: PhantomData<fn(&A)>,
}

impl<A> RunCond<A> {
    #[inline]
    pub(crate) fn new(i: usize) -> RunCond<A> {
        RunCond { i, _a: PhantomData }
    }
}

impl<A: Data> Cond<A> for RunCond<A> {
    #[inline(always)]
    fn holds(&self, cx: &Cx, x: &A) -> Result<bool, Error> {
        x.with_value(|v| cx.call().test(self.i, v))
    }

    fn id(&self, cx: &Cx) -> Option<u64> {
        cx.call().fun(self.i).id()
    }

    fn name(&self, cx: &Cx) -> String {
        cx.call().fun(self.i).name()
    }
}

/// A `@tail` parameter of a host function: `on(x)` is the result that has it called on `x`
/// (`Tail`).
pub struct TailParam<A> {
    i: usize,
    _a: std::marker::PhantomData<fn(A)>,
}

impl<A> Clone for TailParam<A> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<A> Copy for TailParam<A> {}

impl<A> TailParam<A> {
    #[inline]
    pub(crate) fn new(i: usize) -> TailParam<A> {
        TailParam { i, _a: std::marker::PhantomData }
    }

    /// The result that has this parameter called on `x`.
    #[inline]
    pub fn on(self, x: A) -> Tail<A> {
        Tail { param: self.i, x }
    }
}

/// What a host function whose declaration has `@tail` parameters gives: one of them
/// (`TailParam::on`) and the value to call it on. The code that called the host function makes
/// that call, so a call of it in tail position is a tail call too.
pub struct Tail<A> {
    pub(crate) param: usize,
    pub(crate) x: A,
}
