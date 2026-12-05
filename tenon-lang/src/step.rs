//! The function parameters of typed host functions: `Step` (a function from one value to
//! another), `Cond` (a condition on a value) and `TailParam` (a `@tail` parameter, which the
//! result `Tail` has called), and `ArgStep`, `ArgCond`, which a call's function argument is to
//! them.

use super::call::Call;
use super::error::Error;
use super::eval::Cx;
use super::fun::{Fun, NativeCall};
use super::rep::Data;
use std::cell::OnceCell;

/// A function a host function is given: `call` runs it on `x` in the run of `cx`.
pub trait Step<A, B> {
    fn call(&self, cx: &Cx, x: A) -> Result<B, Error>;
    /// Tells functions apart in memo keys (`Fun::id`).
    fn id(&self) -> Option<u64>;
    /// Its name, or the term written, for errors.
    fn name(&self) -> String;
    /// Its body as a call of a built-in, where the code that runs it has one (`Fun::native`).
    fn native(&self) -> Option<NativeCall<'_>> {
        None
    }
}

/// A condition a host function is given: whether it holds for `x`; an error where it fails.
pub trait Cond<A> {
    fn holds(&self, cx: &Cx, x: &A) -> Result<bool, Error>;
    fn id(&self) -> Option<u64>;
    fn name(&self) -> String;
}

/// The function argument at a position of a call, as a `Step`.
pub struct ArgStep<'c> {
    call: &'c Call<'c>,
    i: usize,
    fun: OnceCell<Fun<'c>>,
}

impl<'c> ArgStep<'c> {
    #[inline]
    pub(crate) fn new(call: &'c Call<'c>, i: usize) -> ArgStep<'c> {
        ArgStep { call, i, fun: OnceCell::new() }
    }

    fn fun(&self) -> &Fun<'c> {
        self.fun.get_or_init(|| Fun::of(self.call, self.i))
    }
}

impl<A: Data, B: Data> Step<A, B> for ArgStep<'_> {
    #[inline(always)]
    fn call(&self, _: &Cx, x: A) -> Result<B, Error> {
        self.call.run(self.i, x.make()).map(B::read)
    }

    fn id(&self) -> Option<u64> {
        self.call.site()?;
        self.fun().id()
    }

    fn name(&self) -> String {
        match self.call.ir_name(self.i) {
            Some(n) => n,
            None => self.fun().name(),
        }
    }

    fn native(&self) -> Option<NativeCall<'_>> {
        self.call.site()?;
        self.fun().native()
    }
}

/// The condition argument at a position of a call, as a `Cond`.
pub struct ArgCond<'c> {
    call: &'c Call<'c>,
    i: usize,
}

impl<'c> ArgCond<'c> {
    #[inline]
    pub(crate) fn new(call: &'c Call<'c>, i: usize) -> ArgCond<'c> {
        ArgCond { call, i }
    }
}

impl<A: Data> Cond<A> for ArgCond<'_> {
    #[inline(always)]
    fn holds(&self, _: &Cx, x: &A) -> Result<bool, Error> {
        x.with_value(|v| self.call.test(self.i, v))
    }

    fn id(&self) -> Option<u64> {
        self.call.site()?;
        Fun::of(self.call, self.i).id()
    }

    fn name(&self) -> String {
        match self.call.ir_name(self.i) {
            Some(n) => n,
            None => Fun::of(self.call, self.i).name(),
        }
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
