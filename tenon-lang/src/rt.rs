//! What code compiled to Rust needs of the runtime: the run, the nesting of calls, texts,
//! words, `@tail` results, function arguments and values, host calls, and the scopes of global
//! variables.

use super::error::Error;
use crate::interp::eval::Cx;
use crate::interp::run::Options;
use crate::host::step::{Cond, Step, Tail, TailParam};
use super::sym::Sym;
use std::rc::Rc;
use std::sync::Arc;

pub use crate::interp::eval::{on_new_stack, stack_low};

/// `f` as a program's run: its output going where `options` say, the calls no deeper than
/// its `max_depth`.
pub fn run<R>(options: &Options, f: impl FnOnce(&Cx) -> Result<R, Error>) -> Result<R, Error> {
    crate::interp::eval::with_output(options.output.clone(), || {
        crate::interp::eval::clear_failed();
        f(&Cx::new(options.max_depth))
    })
}

/// `f` one call of `name` deeper; past the run's limit the error that ends it.
#[inline]
pub fn deeper<R>(cx: &Cx, name: &str, f: impl FnOnce() -> Result<R, Error>) -> Result<R, Error> {
    cx.shared.deeper(|| name.to_string(), f)
}

#[inline]
pub fn text(s: &str) -> Arc<str> {
    Arc::from(s)
}

/// The `@tail` parameter at position `i` of a call.
#[inline]
pub fn tail_param<A>(i: usize) -> TailParam<A> {
    TailParam::new(i)
}

/// The position of the `@tail` parameter a host function chose and the value to call it on.
#[inline]
pub fn tail_parts<A>(t: Tail<A>) -> (usize, A) {
    (t.param, t.x)
}

/// A Rust type a number is passed as, and back: an integer by `as`, so a word past its width is
/// cut to it and a signed one is sign-extended; a condition true where the word is not 0, and 1
/// or 0.
pub trait Word: Sized {
    fn from_word(n: u64) -> Self;
    fn word(self) -> u64;
}

impl Word for bool {
    #[inline]
    fn from_word(n: u64) -> bool {
        n != 0
    }
    #[inline]
    fn word(self) -> u64 {
        self as u64
    }
}

macro_rules! int_words {
    ($($t:ty),*) => {$(
        impl Word for $t {
            #[inline(always)]
            fn from_word(n: u64) -> $t {
                n as $t
            }
            #[inline(always)]
            fn word(self) -> u64 {
                self as u64
            }
        }
    )*};
}

int_words!(u64, usize, isize, u8, u16, u32, i8, i16, i32, i64);

/// A Rust type a float is passed as.
pub trait Float: Sized {
    fn from_float(x: f64) -> Self;
    fn float(self) -> f64;
}

impl Float for f64 {
    #[inline]
    fn from_float(x: f64) -> f64 {
        x
    }
    #[inline]
    fn float(self) -> f64 {
        self
    }
}

impl Float for f32 {
    #[inline]
    fn from_float(x: f64) -> f32 {
        x as f32
    }
    #[inline]
    fn float(self) -> f64 {
        self as f64
    }
}

/// A function a compiled `def` takes or a function value is: called on `x` in the run of
/// `cx`; `freeze` gives the function value of it, copying what it reads now; `name` is its
/// term as written, which the error past the depth's limit names; `id` tells it apart in
/// memo keys (`Step::id`).
pub trait Func<A, B> {
    fn call(&self, cx: &Cx, x: A) -> Result<B, Error>;
    fn freeze(&self) -> FnVal<A, B>;
    fn name(&self) -> &'static str;
    fn id(&self) -> Option<u64>;
}

/// A function value: a function of the run's context and its parameters (a tuple where it
/// takes several), its name and its number (`Func::id`).
pub struct FnVal<A, B>(Rc<FnCode<A, B>>, &'static str, Option<u64>);

/// The code of a function value.
type FnCode<A, B> = dyn Fn(&Cx, A) -> Result<B, Error>;

impl<A, B> FnVal<A, B> {
    #[inline]
    pub fn new(name: &'static str, id: Option<u64>, f: impl Fn(&Cx, A) -> Result<B, Error> + 'static) -> FnVal<A, B> {
        FnVal(Rc::new(f), name, id)
    }
}

impl<A, B> Clone for FnVal<A, B> {
    #[inline]
    fn clone(&self) -> Self {
        FnVal(self.0.clone(), self.1, self.2)
    }
}

impl<A, B> PartialEq for FnVal<A, B> {
    fn eq(&self, o: &Self) -> bool {
        Rc::ptr_eq(&self.0, &o.0)
    }
}

impl<A, B> Func<A, B> for FnVal<A, B> {
    #[inline]
    fn call(&self, cx: &Cx, x: A) -> Result<B, Error> {
        (self.0)(cx, x)
    }
    #[inline]
    fn freeze(&self) -> FnVal<A, B> {
        self.clone()
    }
    #[inline]
    fn name(&self) -> &'static str {
        self.1
    }
    #[inline]
    fn id(&self) -> Option<u64> {
        self.2
    }
}

/// A function argument run in the run it is written in: its name, its number, its code
/// (`call`) and the maker of its function value (`freeze`).
pub struct Frozen<F, G>(pub &'static str, pub Option<u64>, pub F, pub G);

impl<A, B, F: Fn(&Cx, A) -> Result<B, Error>, G: Fn() -> FnVal<A, B>> Func<A, B> for Frozen<F, G> {
    #[inline]
    fn call(&self, cx: &Cx, x: A) -> Result<B, Error> {
        (self.2)(cx, x)
    }
    #[inline]
    fn freeze(&self) -> FnVal<A, B> {
        (self.3)()
    }
    #[inline]
    fn name(&self) -> &'static str {
        self.0
    }
    #[inline]
    fn id(&self) -> Option<u64> {
        self.1
    }
}

/// The function parameter of a `def` that calls itself in tail position giving it new
/// arguments: the caller's argument, or one such a call made, which keeps what it reads.
pub enum FnArg<'a, F: ?Sized, A, B> {
    Given(&'a F),
    Made(FnVal<A, B>),
}

impl<A, B, F: Func<A, B> + ?Sized> Func<A, B> for FnArg<'_, F, A, B> {
    #[inline]
    fn call(&self, cx: &Cx, x: A) -> Result<B, Error> {
        match self {
            FnArg::Given(f) => f.call(cx, x),
            FnArg::Made(f) => f.call(cx, x),
        }
    }
    fn freeze(&self) -> FnVal<A, B> {
        match self {
            FnArg::Given(f) => f.freeze(),
            FnArg::Made(f) => f.clone(),
        }
    }
    fn name(&self) -> &'static str {
        match self {
            FnArg::Given(f) => f.name(),
            FnArg::Made(f) => f.name(),
        }
    }
    fn id(&self) -> Option<u64> {
        match self {
            FnArg::Given(f) => f.id(),
            FnArg::Made(f) => f.id(),
        }
    }
}

/// A function of the run's context as a `Step`, and its number (`Step::id`).
pub struct StepFn<F>(pub F, pub Option<u64>);

impl<A, B, F: Fn(&Cx, A) -> Result<B, Error>> Step<A, B> for StepFn<F> {
    #[inline]
    fn call(&self, cx: &Cx, x: A) -> Result<B, Error> {
        (self.0)(cx, x)
    }
    fn id(&self, _: &Cx) -> Option<u64> {
        self.1
    }
    fn name(&self, _: &Cx) -> String {
        "step".into()
    }
}

/// A step that gives a word is also a condition: it holds where the word is not 0. The host
/// function's parameter type picks which one a call passes.
impl<A: Clone, B: Word, F: Fn(&Cx, A) -> Result<B, Error>> Cond<A> for StepFn<F> {
    #[inline]
    fn holds(&self, cx: &Cx, x: &A) -> Result<bool, Error> {
        Ok((self.0)(cx, x.clone())?.word() != 0)
    }
    fn id(&self, _: &Cx) -> Option<u64> {
        self.1
    }
    fn name(&self, _: &Cx) -> String {
        "condition".into()
    }
}

/// The call of a host function `f` on `args` (a tuple), its context given first where it
/// takes one (`WithCx`), else left out (`NoCx`).
#[inline(always)]
pub fn host<M, Args, F: Host<M, Args>>(cx: &Cx, f: F, args: Args) -> F::Out {
    f.host(cx, args)
}

/// A function of Rust callable on a tuple of arguments, with or without the context first.
pub trait Host<M, Args> {
    type Out;
    fn host(&self, cx: &Cx, args: Args) -> Self::Out;
}

pub struct WithCx;
pub struct NoCx;

macro_rules! hosts {
    ($(($($a:ident $k:tt),*)),*) => {$(
        impl<F, R, $($a),*> Host<WithCx, ($($a,)*)> for F where F: Fn(&Cx, $($a),*) -> R {
            type Out = R;
            #[inline(always)]
            #[allow(unused_variables)]
            fn host(&self, cx: &Cx, args: ($($a,)*)) -> R {
                self(cx, $(args.$k),*)
            }
        }
        impl<F, R, $($a),*> Host<NoCx, ($($a,)*)> for F where F: Fn($($a),*) -> R {
            type Out = R;
            #[inline(always)]
            #[allow(unused_variables)]
            fn host(&self, _: &Cx, args: ($($a,)*)) -> R {
                self($(args.$k),*)
            }
        }
    )*};
}

hosts!(
    (),
    (A0 0),
    (A0 0, A1 1),
    (A0 0, A1 1, A2 2),
    (A0 0, A1 1, A2 2, A3 3),
    (A0 0, A1 1, A2 2, A3 3, A4 4),
    (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5),
    (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6),
    (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7),
    (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8),
    (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9),
    (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9, A10 10),
    (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9, A10 10, A11 11),
    (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9, A10 10, A11 11, A12 12),
    (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9, A10 10, A11 11, A12 12, A13 13),
    (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9, A10 10, A11 11, A12 12, A13 13, A14 14),
    (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9, A10 10, A11 11, A12 12, A13 13, A14 14, A15 15),
    (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9, A10 10, A11 11, A12 12, A13 13, A14 14, A15 15, A16 16),
    (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9, A10 10, A11 11, A12 12, A13 13, A14 14, A15 15, A16 16, A17 17),
    (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9, A10 10, A11 11, A12 12, A13 13, A14 14, A15 15, A16 16, A17 17, A18 18),
    (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9, A10 10, A11 11, A12 12, A13 13, A14 14, A15 15, A16 16, A17 17, A18 18, A19 19)
);

/// Structural equality of compiled values, as `==` compares where the check finds it
/// structural: a foreign value by `Foreign::same`, a function value never equal.
pub trait Same {
    fn same(&self, o: &Self) -> bool;
}

impl<T: crate::host::value::Foreign> Same for T {
    #[inline]
    fn same(&self, o: &T) -> bool {
        crate::host::value::Foreign::same(self, o)
    }
}

impl Same for u64 {
    #[inline]
    fn same(&self, o: &u64) -> bool {
        self == o
    }
}

macro_rules! same_eq {
    ($($t:ty),*) => {$(
        impl Same for $t {
            #[inline]
            fn same(&self, o: &$t) -> bool {
                self == o
            }
        }
    )*};
}

same_eq!(u8, u16, u32, i8, i16, i32, i64);

/// As IEEE 754 compares: `NaN` equal to nothing, `0.0` to `-0.0`.
impl Same for f64 {
    #[inline]
    fn same(&self, o: &f64) -> bool {
        self == o
    }
}

/// As IEEE 754 compares.
impl Same for f32 {
    #[inline]
    fn same(&self, o: &f32) -> bool {
        self == o
    }
}

impl Same for Arc<str> {
    #[inline]
    fn same(&self, o: &Arc<str>) -> bool {
        self == o
    }
}

impl Same for () {
    #[inline]
    fn same(&self, _: &()) -> bool {
        true
    }
}

impl<T: Same> Same for Vec<T> {
    fn same(&self, o: &Vec<T>) -> bool {
        self.len() == o.len() && self.iter().zip(o).all(|(a, b)| a.same(b))
    }
}

impl<T: Same> Same for Option<T> {
    fn same(&self, o: &Option<T>) -> bool {
        match (self, o) {
            (Some(a), Some(b)) => a.same(b),
            (a, b) => a.is_none() && b.is_none(),
        }
    }
}

impl<T: Same> Same for Rc<T> {
    #[inline]
    fn same(&self, o: &Rc<T>) -> bool {
        (**self).same(o)
    }
}

impl<T: Same> Same for Carried<T> {
    fn same(&self, o: &Carried<T>) -> bool {
        if stack_low() {
            return on_new_stack(|| self.same(o));
        }
        (**self).same(o)
    }
}

impl<A, B> Same for FnVal<A, B> {
    fn same(&self, _: &FnVal<A, B>) -> bool {
        false
    }
}

macro_rules! same_tuples {
    ($(($($a:ident $k:tt),*)),*) => {$(
        impl<$($a: Same),*> Same for ($($a,)*) {
            fn same(&self, o: &Self) -> bool {
                $(self.$k.same(&o.$k))&&*
            }
        }
    )*};
}

same_tuples!(
    (A0 0, A1 1),
    (A0 0, A1 1, A2 2),
    (A0 0, A1 1, A2 2, A3 3),
    (A0 0, A1 1, A2 2, A3 3, A4 4),
    (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5),
    (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6),
    (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7),
    (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8),
    (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9),
    (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9, A10 10),
    (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9, A10 10, A11 11)
);

/// A host function's result, `wrap(r).ok(NAME)`: a `Result` with the language's `Error` as it
/// is, with another error `E: Display` the error `NAME: E` (`NAME` the function's full name),
/// any other value `Ok`. The three are told apart by method lookup (`Fallible` by value,
/// `Plain` by `&mut`), so the value sits in an `Option` the last takes it out of.
pub struct Wrap<T>(Option<T>);

#[inline(always)]
pub fn wrap<T>(r: T) -> Wrap<T> {
    Wrap(Some(r))
}

impl<T> Wrap<Result<T, Error>> {
    #[inline(always)]
    pub fn ok(self, _: &str) -> Result<T, Error> {
        self.0.unwrap()
    }
}

/// `Wrap::ok` for a `Result` with an error of the library's own.
pub trait Fallible {
    type T;
    fn ok(self, name: &str) -> Result<Self::T, Error>;
}

impl<T, E: std::fmt::Display> Fallible for Wrap<Result<T, E>> {
    type T = T;
    #[inline(always)]
    fn ok(self, name: &str) -> Result<T, Error> {
        self.0.unwrap().map_err(|e| failed(name, &e))
    }
}

#[cold]
#[inline(never)]
fn failed(name: &str, e: &dyn std::fmt::Display) -> Error {
    Error::new(format!("{name}: {e}"))
}

/// `Wrap::ok` for a result that is no `Result`.
pub trait Plain {
    type T;
    fn ok(self, name: &str) -> Result<Self::T, Error>;
}

impl<T> Plain for &mut Wrap<T> {
    type T = T;
    #[inline(always)]
    fn ok(self, _: &str) -> Result<T, Error> {
        Ok(self.0.take().unwrap())
    }
}

/// A value parameter of a host function made of the compiled value `x` of type `T`: the
/// value, a reference to it, a number as the Rust number type the function takes, a text as
/// `&str`, `String`, `&String`, `Box<str>`, `Cow<str>`, `&Path`, `PathBuf`, `&[u8]` or
/// `Vec<u8>`, a list as a slice, an option of a reference, and the lists and options of those.
/// `s` is a temporary of the call's statement that a reference made of a copy borrows
/// (`&String`, `&[String]`); `()` for the others.
pub trait Pass<'a, T>: Sized {
    type Store: Default;
    fn pass(x: &'a T, s: &'a mut Self::Store) -> Self;
}

impl<'a, T: Clone> Pass<'a, T> for T {
    type Store = ();
    #[inline(always)]
    fn pass(x: &'a T, _: &'a mut ()) -> T {
        x.clone()
    }
}

impl<'a, T> Pass<'a, T> for &'a T {
    type Store = ();
    #[inline(always)]
    fn pass(x: &'a T, _: &'a mut ()) -> &'a T {
        x
    }
}

macro_rules! pass {
    ($($from:ty => $to:ty, |$x:ident| $e:expr;)*) => {$(
        impl<'a> Pass<'a, $from> for $to {
            type Store = ();
            #[inline(always)]
            fn pass($x: &'a $from, _: &'a mut ()) -> $to {
                $e
            }
        }
    )*};
}

macro_rules! pass_words {
    ($($t:ty),*) => {$(
        pass! {
            u64 => $t, |x| <$t as Word>::from_word(*x);
            Option<u64> => Option<$t>, |x| x.map(<$t as Word>::from_word);
            Vec<u64> => Vec<$t>, |x| x.iter().map(|n| <$t as Word>::from_word(*n)).collect();
        }
        impl<'a> Pass<'a, Vec<u64>> for &'a [$t] {
            type Store = Vec<$t>;
            #[inline(always)]
            fn pass(x: &'a Vec<u64>, s: &'a mut Vec<$t>) -> &'a [$t] {
                *s = x.iter().map(|n| <$t as Word>::from_word(*n)).collect();
                s
            }
        }
    )*};
}

pass_words!(usize, isize, u32, bool);

pass! {
    Arc<str> => &'a str, |x| x;
    Arc<str> => String, |x| x.to_string();
    Arc<str> => Box<str>, |x| x.as_ref().into();
    Arc<str> => std::borrow::Cow<'a, str>, |x| std::borrow::Cow::Borrowed(x);
    Arc<str> => &'a std::path::Path, |x| std::path::Path::new(&**x);
    Arc<str> => std::path::PathBuf, |x| std::path::PathBuf::from(&**x);
    Arc<str> => &'a [u8], |x| x.as_bytes();
    Arc<str> => Vec<u8>, |x| x.as_bytes().to_vec();
    Option<Arc<str>> => Option<&'a str>, |x| x.as_deref();
    Option<Arc<str>> => Option<String>, |x| x.as_ref().map(|t| t.to_string());
    Option<Arc<str>> => Option<&'a std::path::Path>, |x| x.as_deref().map(std::path::Path::new);
    Option<Arc<str>> => Option<std::path::PathBuf>, |x| x.as_deref().map(std::path::PathBuf::from);
    Vec<Arc<str>> => Vec<&'a str>, |x| x.iter().map(|t| &**t).collect();
    Vec<Arc<str>> => Vec<String>, |x| x.iter().map(|t| t.to_string()).collect();
    Vec<Arc<str>> => Vec<std::path::PathBuf>, |x| x.iter().map(|t| std::path::PathBuf::from(&**t)).collect();
}

impl<'a> Pass<'a, Arc<str>> for &'a String {
    type Store = Option<String>;
    #[inline(always)]
    fn pass(x: &'a Arc<str>, s: &'a mut Option<String>) -> &'a String {
        s.insert(x.to_string())
    }
}

impl<'a> Pass<'a, Vec<Arc<str>>> for &'a [String] {
    type Store = Vec<String>;
    #[inline(always)]
    fn pass(x: &'a Vec<Arc<str>>, s: &'a mut Vec<String>) -> &'a [String] {
        *s = x.iter().map(|t| t.to_string()).collect();
        s
    }
}

impl<'a> Pass<'a, Vec<Arc<str>>> for &'a [&'a str] {
    type Store = Vec<&'a str>;
    #[inline(always)]
    fn pass(x: &'a Vec<Arc<str>>, s: &'a mut Vec<&'a str>) -> &'a [&'a str] {
        *s = x.iter().map(|t| &**t).collect();
        s
    }
}

impl<'a, T> Pass<'a, Vec<T>> for &'a [T] {
    type Store = ();
    #[inline(always)]
    fn pass(x: &'a Vec<T>, _: &'a mut ()) -> &'a [T] {
        x
    }
}

impl<'a, T> Pass<'a, Option<T>> for Option<&'a T> {
    type Store = ();
    #[inline(always)]
    fn pass(x: &'a Option<T>, _: &'a mut ()) -> Option<&'a T> {
        x.as_ref()
    }
}

/// A value parameter of a host function made of the compiled value `x` of a type that holds a
/// foreign type held in an `Rc` (`ir::holds_rc`): of `Rc<T>`, `&T` borrowed or `T` taken out
/// where `x` holds the only `Rc`; of `Option<Rc<T>>`, `Option<&T>` or `Option<T>`; of
/// `Vec<Rc<T>>`, `Vec<&T>`, or `Vec<T>` or `&[T]` with every element taken out. Taking a shared
/// one is the error `NAME takes ...`. `s` is a temporary of the call's statement that a
/// reference borrows.
pub trait Given<'a, C>: Sized {
    type Store: Default;
    fn given(x: C, s: &'a mut Self::Store, name: &str) -> Result<Self, Error>;
}

impl<'a, T> Given<'a, Rc<T>> for &'a T {
    type Store = Option<Rc<T>>;
    #[inline(always)]
    fn given(x: Rc<T>, s: &'a mut Option<Rc<T>>, _: &str) -> Result<&'a T, Error> {
        Ok(s.insert(x))
    }
}

impl<'a, T> Given<'a, Rc<T>> for T {
    type Store = ();
    #[inline(always)]
    fn given(x: Rc<T>, _: &'a mut (), name: &str) -> Result<T, Error> {
        taken(x, name)
    }
}

impl<'a, T> Given<'a, Option<Rc<T>>> for Option<&'a T> {
    type Store = Option<Rc<T>>;
    #[inline(always)]
    fn given(x: Option<Rc<T>>, s: &'a mut Option<Rc<T>>, _: &str) -> Result<Option<&'a T>, Error> {
        *s = x;
        Ok(s.as_deref())
    }
}

impl<'a, T> Given<'a, Option<Rc<T>>> for Option<T> {
    type Store = ();
    #[inline(always)]
    fn given(x: Option<Rc<T>>, _: &'a mut (), name: &str) -> Result<Option<T>, Error> {
        x.map(|r| taken(r, name)).transpose()
    }
}

impl<'a, T> Given<'a, Vec<Rc<T>>> for Vec<&'a T> {
    type Store = Vec<Rc<T>>;
    #[inline(always)]
    fn given(x: Vec<Rc<T>>, s: &'a mut Vec<Rc<T>>, _: &str) -> Result<Vec<&'a T>, Error> {
        *s = x;
        Ok(s.iter().map(|r| &**r).collect())
    }
}

impl<'a, T> Given<'a, Vec<Rc<T>>> for Vec<T> {
    type Store = ();
    #[inline(always)]
    fn given(x: Vec<Rc<T>>, _: &'a mut (), name: &str) -> Result<Vec<T>, Error> {
        x.into_iter().map(|r| taken(r, name)).collect()
    }
}

impl<'a, T> Given<'a, Vec<Rc<T>>> for &'a [T] {
    type Store = Vec<T>;
    #[inline(always)]
    fn given(x: Vec<Rc<T>>, s: &'a mut Vec<T>, name: &str) -> Result<&'a [T], Error> {
        *s = x.into_iter().map(|r| taken(r, name)).collect::<Result<_, _>>()?;
        Ok(s)
    }
}

#[inline(always)]
fn taken<T>(x: Rc<T>, name: &str) -> Result<T, Error> {
    Rc::try_unwrap(x).map_err(|_| shared(name))
}

#[cold]
#[inline(never)]
fn shared(name: &str) -> Error {
    Error::new(format!("{name} takes its argument, which the program still holds: a value of a type held in an Rc is taken only at its last use"))
}

/// `x == y` by Rust's `PartialEq`: an implementation of `eq` a library declares without code of
/// its own, `(extern @rust tenon_lang::rt::eq (== x:T y:T) num)`.
pub fn eq<T: PartialEq + ?Sized>(x: &T, y: &T) -> bool {
    x == y
}

/// `x` written by Rust's `Display`: an implementation of `show` without code of its own.
pub fn display<T: std::fmt::Display + ?Sized>(x: &T) -> String {
    x.to_string()
}

/// `x` written by Rust's `Debug`: an implementation of `show` without code of its own.
pub fn debug<T: std::fmt::Debug + ?Sized>(x: &T) -> String {
    format!("{x:?}")
}

/// The compiled value of type `T` a host function's result `self` stands for: the same, a number
/// from the Rust number types `Pass` makes, a text from `String`, `&str`, `Box<str>`, `Cow<str>`
/// or `PathBuf` (lossy), a foreign value into its `Rc`, and the lists and options of those.
pub trait Back<T> {
    fn back(self) -> T;
}

impl<T> Back<T> for T {
    #[inline(always)]
    fn back(self) -> T {
        self
    }
}

macro_rules! back_words {
    ($($t:ty),*) => {$(
        impl Back<u64> for $t {
            #[inline(always)]
            fn back(self) -> u64 {
                Word::word(self)
            }
        }
        impl Back<Option<u64>> for Option<$t> {
            #[inline(always)]
            fn back(self) -> Option<u64> {
                self.map(Word::word)
            }
        }
        impl Back<Vec<u64>> for Vec<$t> {
            #[inline(always)]
            fn back(self) -> Vec<u64> {
                self.into_iter().map(Word::word).collect()
            }
        }
    )*};
}

back_words!(usize, isize, u32, bool);

impl<T> Back<Rc<T>> for T {
    #[inline(always)]
    fn back(self) -> Rc<T> {
        Rc::new(self)
    }
}

impl<T> Back<Option<Rc<T>>> for Option<T> {
    #[inline(always)]
    fn back(self) -> Option<Rc<T>> {
        self.map(Rc::new)
    }
}

impl<T> Back<Vec<Rc<T>>> for Vec<T> {
    #[inline(always)]
    fn back(self) -> Vec<Rc<T>> {
        self.into_iter().map(Rc::new).collect()
    }
}

macro_rules! back {
    ($($from:ty => $to:ty, |$x:ident| $e:expr;)*) => {$(
        impl<'a> Back<$to> for $from {
            #[inline(always)]
            fn back(self) -> $to {
                let $x = self;
                $e
            }
        }
    )*};
}

back! {
    String => Arc<str>, |x| x.into();
    &'a str => Arc<str>, |x| x.into();
    Box<str> => Arc<str>, |x| x.into();
    std::borrow::Cow<'a, str> => Arc<str>, |x| x.as_ref().into();
    std::path::PathBuf => Arc<str>, |x| x.to_string_lossy().as_ref().into();
    Option<String> => Option<Arc<str>>, |x| x.map(Into::into);
    Option<&'a str> => Option<Arc<str>>, |x| x.map(Into::into);
    Option<std::path::PathBuf> => Option<Arc<str>>, |x| x.map(Back::back);
    Vec<String> => Vec<Arc<str>>, |x| x.into_iter().map(Into::into).collect();
    Vec<&'a str> => Vec<Arc<str>>, |x| x.into_iter().map(Into::into).collect();
    Vec<std::path::PathBuf> => Vec<Arc<str>>, |x| x.into_iter().map(Back::back).collect();
}

/// The cell of a global variable of compiled code holding a number: the number, and whether
/// the variable holds one, which only hosts read (`Global::word`).
pub struct WordCell {
    value: std::cell::Cell<u64>,
    bound: std::cell::Cell<bool>,
}

impl WordCell {
    #[allow(clippy::new_without_default)]
    pub const fn new() -> WordCell {
        WordCell { value: std::cell::Cell::new(0), bound: std::cell::Cell::new(false) }
    }

    #[inline(always)]
    pub fn get(&self) -> u64 {
        self.value.get()
    }

    #[inline(always)]
    pub fn set(&self, v: u64) {
        self.value.set(v);
        self.bound.set(true);
    }

    /// The number it holds, `None` where it holds none.
    #[inline]
    pub fn held(&self) -> Option<u64> {
        self.bound.get().then(|| self.value.get())
    }

    /// Puts back what `held` gave.
    #[inline]
    pub fn put(&self, v: Option<u64>) {
        self.value.set(v.unwrap_or(0));
        self.bound.set(v.is_some());
    }
}

/// The global variable `i` of compiled code holding a number in the cell `cell`, as hosts
/// read it (`Start::global`).
pub const fn global(i: usize, cell: &'static std::thread::LocalKey<WordCell>) -> crate::host::registry::Global {
    crate::host::registry::Global::compiled(i, cell)
}

/// The global variable `i` of compiled code of any type without function values, read as a
/// value by `read` and bound to one by `bind` (`Start::global`).
pub const fn global_value(i: usize, read: fn() -> crate::interp::eval::Value, bind: fn(crate::interp::eval::Value)) -> crate::host::registry::Global {
    crate::host::registry::Global::compiled_value(i, read, bind)
}

/// A compiled value as a run in process holds it, and back: what `Global` reads and
/// binds of a global variable of compiled code.
pub trait Conv: Sized {
    fn value(&self) -> crate::interp::eval::Value;
    fn of(v: &crate::interp::eval::Value) -> Self;
    /// `of` a value a call is given (`Taken`), `only` where nothing but the call holds what
    /// holds it: a foreign value held in an `Rc` nothing else holds is moved out, so a host
    /// function taking it gets the only `Rc`.
    #[inline]
    fn of_taken(v: &crate::interp::eval::Value, only: bool) -> Self {
        let _ = only;
        Self::of(v)
    }
}

/// A value parameter of an `extern` item's host function given the argument's value as the call
/// holds it, the parameter taken (ownership moves the argument's last use in), so
/// `Conv::of_taken` may move out what nothing else holds: an argument before the last is in the
/// call's own values, the last is the call's where given owned.
pub struct Taken<'a>(&'a crate::interp::eval::Value, bool);

impl crate::host::rep::Arg for Taken<'static> {
    type Of<'a> = Taken<'a>;
    fn arg(v: &crate::interp::eval::Value) -> Taken<'_> {
        Taken(v, true)
    }
    fn last<'x, 's: 'x>(l: crate::interp::eval::Last<'s>, keep: &'x mut Option<crate::interp::eval::Value>) -> Taken<'x> {
        match l {
            crate::interp::eval::Last::Ref(v) => Taken(v, false),
            crate::interp::eval::Last::Own(v) => Taken(keep.insert(v), true),
        }
    }
    fn shape() -> crate::host::rep::Shape {
        crate::host::rep::Shape::Any
    }
}

impl Taken<'_> {
    /// The compiled value of type `T` it holds.
    #[inline]
    pub fn of<T: Conv>(&self) -> T {
        T::of_taken(self.0, self.1)
    }
}

impl Conv for f64 {
    fn value(&self) -> crate::interp::eval::Value {
        crate::interp::eval::Value::Float(*self)
    }
    fn of(v: &crate::interp::eval::Value) -> f64 {
        <f64 as crate::host::rep::Rep>::from_value(v)
    }
}

impl Conv for f32 {
    fn value(&self) -> crate::interp::eval::Value {
        crate::host::rep::Rep::into_value(*self)
    }
    fn of(v: &crate::interp::eval::Value) -> f32 {
        crate::host::rep::Rep::from_value(v)
    }
}

macro_rules! word_convs {
    ($($t:ty),*) => {$(
        impl Conv for $t {
            fn value(&self) -> crate::interp::eval::Value {
                crate::interp::eval::Value::Word(Word::word(*self))
            }
            fn of(v: &crate::interp::eval::Value) -> $t {
                Word::from_word(crate::host::rep::word(v))
            }
        }
    )*};
}

word_convs!(u64, u8, u16, u32, i8, i16, i32, i64);

impl Conv for Arc<str> {
    fn value(&self) -> crate::interp::eval::Value {
        crate::interp::eval::Value::Str(Rc::new(self.clone()))
    }
    fn of(v: &crate::interp::eval::Value) -> Arc<str> {
        <Arc<str> as crate::host::rep::Rep>::from_value(v)
    }
}

impl Conv for () {
    fn value(&self) -> crate::interp::eval::Value {
        crate::interp::eval::Value::Nothing
    }
    fn of(_: &crate::interp::eval::Value) {}
}

impl<T: crate::host::value::Foreign + Clone> Conv for T {
    fn value(&self) -> crate::interp::eval::Value {
        crate::host::rep::Rep::into_value(self.clone())
    }
    fn of(v: &crate::interp::eval::Value) -> T {
        crate::host::rep::Rep::from_value(v)
    }
}

impl<T: Conv> Conv for Vec<T> {
    fn value(&self) -> crate::interp::eval::Value {
        crate::interp::eval::Value::Seq(Rc::new(self.iter().map(Conv::value).collect::<Vec<_>>().into()))
    }
    fn of(v: &crate::interp::eval::Value) -> Vec<T> {
        v.elems().iter().map(T::of).collect()
    }
    fn of_taken(v: &crate::interp::eval::Value, only: bool) -> Vec<T> {
        let only = only && matches!(v, crate::interp::eval::Value::Seq(g) if Rc::strong_count(g) == 1);
        v.elems().iter().map(|e| T::of_taken(e, only)).collect()
    }
}

impl<T: Conv> Conv for Option<T> {
    fn value(&self) -> crate::interp::eval::Value {
        crate::interp::eval::Value::opt(self.as_ref().map(Conv::value))
    }
    fn of(v: &crate::interp::eval::Value) -> Option<T> {
        v.as_some().map(T::of)
    }
    fn of_taken(v: &crate::interp::eval::Value, only: bool) -> Option<T> {
        let only = only && matches!(v, crate::interp::eval::Value::Sum(_, Some(x)) if Rc::strong_count(x) == 1);
        v.as_some().map(|x| T::of_taken(x, only))
    }
}

/// A value of a library's foreign type that compiled code holds in an `Rc` (`ir::in_rc`), as a
/// run in process holds it: the same `Rc` in an `Obj`, moved out by a call given the only `Obj`
/// (`Conv::of_taken`), which leaves it empty. Registered by code `tenonc` writes for a library
/// declared by its source alone.
pub struct Held<T>(std::cell::RefCell<Option<Rc<T>>>);

/// The wrapper of a held type's `show`.
pub type HeldShow = fn(&crate::interp::eval::Value) -> Result<crate::interp::eval::Value, Error>;

/// The wrapper of a held type's `==`.
pub type HeldEq = fn(&crate::interp::eval::Value, &crate::interp::eval::Value) -> Result<crate::interp::eval::Value, Error>;

/// What a library's source says of a type whose values are `Held`, registered by the code
/// `tenonc` writes (`held`): its name, and the code of its `show` and `==` where the source
/// implements them, which `Obj::show` and `Obj::same` run (Python's `str` and `==`).
#[derive(Clone, Copy)]
pub struct HeldType {
    pub name: &'static str,
    pub show: Option<HeldShow>,
    pub eq: Option<HeldEq>,
}

static HELD_TYPES: std::sync::LazyLock<std::sync::RwLock<std::collections::HashMap<std::any::TypeId, HeldType>>> = std::sync::LazyLock::new(Default::default);

/// Registers what the values of `Held<T>` are (`HeldType`).
pub fn held<T: 'static>(t: HeldType) {
    HELD_TYPES.write().unwrap_or_else(|e| e.into_inner()).insert(std::any::TypeId::of::<T>(), t);
}

fn held_type<T: 'static>() -> Option<HeldType> {
    HELD_TYPES.read().unwrap_or_else(|e| e.into_inner()).get(&std::any::TypeId::of::<T>()).copied()
}

impl<T: 'static> crate::host::value::Foreign for Held<T> {
    const NAME: &'static str = "a library's value";
    fn same(&self, o: &Held<T>) -> bool {
        let (a, b) = (self.0.borrow().clone(), o.0.borrow().clone());
        let (Some(a), Some(b)) = (a, b) else { return false };
        Rc::ptr_eq(&a, &b)
            || held_type::<T>().and_then(|h| h.eq).is_some_and(|eq| matches!(eq(&a.value(), &b.value()), Ok(crate::interp::eval::Value::Word(n)) if n != 0))
    }
    fn show(&self) -> String {
        let held = self.0.borrow().clone();
        let h = held_type::<T>();
        match (h.and_then(|h| h.show), held) {
            (Some(show), Some(rc)) => match show(&rc.value()) {
                Ok(crate::interp::eval::Value::Str(s)) => s.to_string(),
                Ok(_) => unreachable!("show gives a text, which the check gives"),
                Err(e) => e.to_string(),
            },
            _ => self.type_name().into(),
        }
    }
    fn type_name(&self) -> &'static str {
        held_type::<T>().map_or(Self::NAME, |h| h.name)
    }
}

impl<T: 'static> Conv for Rc<T> {
    fn value(&self) -> crate::interp::eval::Value {
        crate::interp::eval::Value::Obj(crate::host::value::Obj::new(Held(std::cell::RefCell::new(Some(self.clone())))))
    }
    fn of(v: &crate::interp::eval::Value) -> Rc<T> {
        Self::of_taken(v, false)
    }
    fn of_taken(v: &crate::interp::eval::Value, only: bool) -> Rc<T> {
        let held = <Held<T> as crate::host::rep::RepRef>::from_ref(v);
        let only = only && matches!(v, crate::interp::eval::Value::Obj(o) if o.only());
        let mut inner = held.0.borrow_mut();
        let rc = match only {
            true => inner.take(),
            false => inner.clone(),
        };
        rc.expect("a value no call has moved out, which ownership gives")
    }
}

impl<T: Conv> Conv for Carried<T> {
    fn value(&self) -> crate::interp::eval::Value {
        if stack_low() {
            return on_new_stack(|| self.value());
        }
        (**self).value()
    }
    fn of(v: &crate::interp::eval::Value) -> Carried<T> {
        if stack_low() {
            return on_new_stack(|| Carried::of(v));
        }
        Carried::new(T::of(v))
    }
}

macro_rules! conv_tuples {
    ($(($($a:ident $k:tt),*)),*) => {$(
        impl<$($a: Conv),*> Conv for ($($a,)*) {
            fn value(&self) -> crate::interp::eval::Value {
                crate::interp::eval::Value::Tuple(Rc::new(vec![$(self.$k.value()),*].into()))
            }
            fn of(v: &crate::interp::eval::Value) -> Self {
                match v {
                    crate::interp::eval::Value::Tuple(vs) => ($($a::of(&vs[$k]),)*),
                    _ => unreachable!("a tuple, which the check gives"),
                }
            }
            fn of_taken(v: &crate::interp::eval::Value, only: bool) -> Self {
                match v {
                    crate::interp::eval::Value::Tuple(vs) => {
                        let only = only && Rc::strong_count(vs) == 1;
                        ($($a::of_taken(&vs[$k], only),)*)
                    }
                    _ => unreachable!("a tuple, which the check gives"),
                }
            }
        }
    )*};
}

conv_tuples!(
    (A0 0, A1 1),
    (A0 0, A1 1, A2 2),
    (A0 0, A1 1, A2 2, A3 3),
    (A0 0, A1 1, A2 2, A3 3, A4 4),
    (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5),
    (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6),
    (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7),
    (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8),
    (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9),
    (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9, A10 10),
    (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9, A10 10, A11 11)
);

/// What a value of a compiled sum carries, shared: dropped on a new stack where this one runs
/// low, so no depth of nesting of a value overflows it.
pub struct Carried<T>(Option<Rc<T>>);

impl<T> Carried<T> {
    pub fn new(t: T) -> Carried<T> {
        Carried(Some(Rc::new(t)))
    }

    /// What it carries, taken where no other value shares it, else a copy.
    pub fn into_inner(mut self) -> T
    where
        T: Clone,
    {
        Rc::unwrap_or_clone(self.0.take().expect("a carried value is dropped only once"))
    }
}

impl<T> Clone for Carried<T> {
    fn clone(&self) -> Carried<T> {
        Carried(self.0.clone())
    }
}

impl<T> std::ops::Deref for Carried<T> {
    type Target = T;
    fn deref(&self) -> &T {
        self.0.as_deref().expect("a carried value is dropped only once")
    }
}

impl<T> Drop for Carried<T> {
    fn drop(&mut self) {
        if self.0.as_ref().is_some_and(|r| Rc::strong_count(r) == 1) && stack_low() {
            let r = self.0.take();
            on_new_stack(|| drop(r));
        }
    }
}

/// The value of a sum's tag `tag` carrying `carried` (`Conv` of a compiled sum).
pub fn sum_value(tag: Sym, carried: Option<crate::interp::eval::Value>) -> crate::interp::eval::Value {
    crate::interp::eval::Value::Sum(tag, carried.map(|v| Rc::new(v.into())))
}

/// The tag of the value of a sum `v` and the value it carries.
pub fn sum_parts(v: &crate::interp::eval::Value) -> (Sym, Option<&crate::interp::eval::Value>) {
    match v {
        crate::interp::eval::Value::Sum(t, c) => (*t, c.as_deref().map(|v| &**v)),
        _ => unreachable!("a value of a sum, which the check gives"),
    }
}

/// The tags of a compiled sum in the order of its variants, interned once per process.
pub struct Tags<const N: usize> {
    names: [&'static str; N],
    syms: std::sync::OnceLock<[Sym; N]>,
}

impl<const N: usize> Tags<N> {
    pub const fn new(names: [&'static str; N]) -> Tags<N> {
        Tags { names, syms: std::sync::OnceLock::new() }
    }

    /// The tag of variant `k`.
    #[inline]
    pub fn get(&self, k: usize) -> Sym {
        self.syms.get_or_init(|| self.names.map(Sym::of_static))[k]
    }

    /// The variant of the tag `t`.
    #[inline]
    pub fn at(&self, t: Sym) -> Option<usize> {
        self.syms.get_or_init(|| self.names.map(Sym::of_static)).iter().position(|s| *s == t)
    }
}

/// Runs the `on_start` of each library installed, the global variables hosts read being
/// `globals`.
pub fn start<const N: usize>(globals: &'static Globals<N>) {
    if crate::host::registry::starts() {
        crate::host::registry::start_compiled(globals.all());
    }
}

/// The global variables of compiled code that hosts read, by module and name, their full names
/// interned once per process.
pub struct Globals<const N: usize> {
    named: [(&'static str, &'static str, crate::host::registry::Global); N],
    full: std::sync::OnceLock<[(super::sym::Full, crate::host::registry::Global); N]>,
}

impl<const N: usize> Globals<N> {
    pub const fn new(named: [(&'static str, &'static str, crate::host::registry::Global); N]) -> Globals<N> {
        Globals { named, full: std::sync::OnceLock::new() }
    }

    /// Each variable by its full name.
    pub fn all(&self) -> &[(super::sym::Full, crate::host::registry::Global)] {
        self.full.get_or_init(|| self.named.map(|(m, n, g)| (super::sym::Full::new(Sym::of_static(m), Sym::of_static(n)), g)))
    }

    /// The variable of full name `full`, as `Start::global` gives it.
    pub fn get(&self, full: super::sym::Full) -> Option<crate::host::registry::Global> {
        match self.full.get() {
            Some(all) => all.iter().find(|(f, _)| *f == full).map(|(_, g)| *g),
            None => self.named.iter().find(|(m, n, _)| full.module() == *m && full.name() == *n).map(|(.., g)| *g),
        }
    }
}

/// The scopes of the global variables of compiled code: a binding keeps the value it hides
/// for the innermost scope (`keeps`, `keep`), which puts it back when it ends.
pub mod scope {
    use std::cell::{Cell, RefCell};

    /// What puts back the value a binding hid.
    enum Back {
        Word(&'static std::thread::LocalKey<super::WordCell>, Option<u64>),
        /// A function that takes the value off the variable's own stack: `true` puts it back,
        /// `false` drops it.
        Kept(fn(bool)),
    }

    type Saved = (u32, usize, Back);

    thread_local! {
        static DEPTH: Cell<u32> = const { Cell::new(0) };
        /// The depth of the scope of the last value kept, 0 for none.
        static TOP: Cell<u32> = const { Cell::new(0) };
        static SAVED: RefCell<Vec<Saved>> = const { RefCell::new(Vec::new()) };
        /// By variable, the depth of the scope `SAVED` last kept its value for, 0 for none: the
        /// scope under way at that depth has kept it. A scope that ends sets those it kept to 0.
        static KEPT: RefCell<Vec<u32>> = const { RefCell::new(Vec::new()) };
    }

    /// A scope under way, which ends when it is dropped.
    pub struct Scope(u32);

    impl Scope {
        #[inline]
        pub fn open() -> Scope {
            Scope(DEPTH.with(|d| {
                d.set(d.get() + 1);
                d.get()
            }))
        }
    }

    impl Drop for Scope {
        #[inline]
        fn drop(&mut self) {
            DEPTH.with(|d| d.set(self.0 - 1));
            if TOP.with(Cell::get) >= self.0 {
                put_back(self.0);
            }
        }
    }

    /// Puts back the values the scope at depth `d` and those inside it kept.
    #[cold]
    fn put_back(d: u32) {
        while let Some((_, g, back)) = SAVED.with(|s| s.borrow_mut().pop_if(|e| e.0 >= d)) {
            mark(g, 0);
            match back {
                Back::Word(cell, old) => cell.with(|c| c.put(old)),
                Back::Kept(f) => f(true),
            }
        }
        settle_top();
    }

    fn settle_top() {
        TOP.with(|t| t.set(SAVED.with(|s| s.borrow().last().map_or(0, |e| e.0))));
    }

    /// Records in `KEPT` that the scope at depth `d` keeps the value of the variable `g`.
    fn mark(g: usize, d: u32) {
        KEPT.with(|k| {
            let mut k = k.borrow_mut();
            if g >= k.len() {
                k.resize(g + 1, 0);
            }
            k[g] = d;
        });
    }

    impl Scope {
        /// Ends the scope for a call in tail position, which runs in its place: what it kept
        /// goes to the scope around it, which keeps the oldest value of each variable.
        pub fn hand_over(self) {
            let d = self.0;
            std::mem::forget(self);
            DEPTH.with(|x| x.set(d - 1));
            SAVED.with(|s| {
                let mut s = s.borrow_mut();
                let start = s.iter().rposition(|e| e.0 < d).map_or(0, |k| k + 1);
                let outer = s[..start].iter().rposition(|e| e.0 < d - 1).map_or(0, |k| k + 1);
                let inner: Vec<Saved> = s.drain(start..).collect();
                for (_, g, back) in inner {
                    mark(g, d - 1);
                    if !s[outer..].iter().any(|e| e.1 == g) {
                        s.push((d - 1, g, back));
                    } else if let Back::Kept(f) = back {
                        f(false);
                    }
                }
            });
            settle_top();
        }
    }

    /// Whether a binding of the variable `g` now has to keep the value it hides: inside a
    /// scope that has not kept one of it.
    #[inline]
    pub fn keeps(g: usize) -> bool {
        let d = DEPTH.with(Cell::get);
        d > 0 && (TOP.with(Cell::get) < d || KEPT.with(|k| k.borrow().get(g) != Some(&d)))
    }

    /// Keeps the value of the variable `g` for the innermost scope, the value pushed on a stack
    /// of the variable's own that `back` pops: `back(true)` puts it back, `back(false)` drops it.
    pub fn keep(g: usize, back: fn(bool)) {
        push(g, Back::Kept(back));
    }

    fn push(g: usize, back: Back) {
        let d = DEPTH.with(Cell::get);
        SAVED.with(|s| s.borrow_mut().push((d, g, back)));
        TOP.with(|t| t.set(d));
        mark(g, d);
    }

    /// Binds the variable `g` holding a number in `cell` to `v` in the innermost scope.
    #[inline]
    pub fn set_word(g: usize, cell: &'static std::thread::LocalKey<super::WordCell>, v: u64) {
        if keeps(g) {
            push(g, Back::Word(cell, cell.with(super::WordCell::held)));
        }
        cell.with(|c| c.set(v));
    }
}
