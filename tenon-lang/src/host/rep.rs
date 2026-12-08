//! How the core holds values and how Rust code reads and makes them: the carriers, `Rep` for
//! the Rust types of a carrier, the adapters that make a typed host function a built-in
//! (`NativeFn::of`), reading each argument as the type of its parameter, and the dictionaries a
//! run in process gives such a function (`RunDict`, `RunApply`).

use super::builtins::{NativeFn, Typed, Words};
use crate::interp::exec::W;
use super::call::Call;
use crate::error::Error;
use crate::interp::eval::{Cx, Last, Value};
use super::step::{RunCond, RunStep, Tail, TailParam};
use crate::types::traits::Dict;
use super::value::{Foreign, Obj};
use std::rc::Rc;
use std::sync::Arc;

/// How the core holds a value: a machine word (`Value::Word`), an IEEE 754 double
/// (`Value::Float`), a text (`Value::Str`), a sequence of values (`Value::Seq`) or an opaque
/// object of the host (`Value::Obj`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Carrier {
    Word,
    Float,
    Str,
    Seq,
    Obj,
}

impl Carrier {
    const NAMES: [(Carrier, &'static str); 5] = [(Carrier::Word, "word"), (Carrier::Float, "float"), (Carrier::Str, "str"), (Carrier::Seq, "seq"), (Carrier::Obj, "obj")];

    pub fn name(self) -> &'static str {
        Carrier::NAMES.iter().find(|(c, _)| *c == self).unwrap().1
    }

    pub fn named(n: &str) -> Option<Carrier> {
        Carrier::NAMES.iter().find(|(_, m)| *m == n).map(|(c, _)| *c)
    }
}

/// The values a Rust type stands for, which `install` checks against declared types: those of
/// any type, of a type carried as a word, a float, a text or a sequence of the values of its parameter,
/// of the foreign type the Rust type of this id holds, of `X?`, of a tuple; a function from
/// the first to the second (`Step`), a condition on the first (`Cond`), the functions of a
/// parameter written `...` (`Many`), the run's context (`Cx`), a `@tail` parameter called on
/// the first (`TailParam`), a result that has one called on the first (`Tail`), the dictionary
/// of a constraint (`Dict`), a value with the dictionary of its own type whose method gives the
/// first (`Apply`), and no value (`Nothing`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Shape {
    Any,
    Word,
    Float,
    Str,
    Seq(Box<Shape>),
    Obj(std::any::TypeId, &'static str),
    Opt(Box<Shape>),
    Tuple(Vec<Shape>),
    Step(Box<Shape>, Box<Shape>),
    Cond(Box<Shape>),
    Many(Box<Shape>),
    Cx,
    TailParam(Box<Shape>),
    Tail(Box<Shape>),
    Dict,
    Apply(Box<Shape>),
    Nothing,
}

impl std::fmt::Display for Shape {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Shape::Any => f.write_str("any value"),
            Shape::Word => f.write_str("a word"),
            Shape::Float => f.write_str("a float"),
            Shape::Str => f.write_str("a text"),
            Shape::Seq(s) => write!(f, "a sequence of {s}"),
            Shape::Obj(_, n) => write!(f, "a {n}"),
            Shape::Opt(s) => write!(f, "none or {s}"),
            Shape::Tuple(ss) => {
                let ss: Vec<String> = ss.iter().map(Shape::to_string).collect();
                write!(f, "({})", ss.join(", "))
            }
            Shape::Step(a, b) => write!(f, "a function from {a} to {b}"),
            Shape::Cond(a) => write!(f, "a condition on {a}"),
            Shape::Many(s) => write!(f, "several of {s}"),
            Shape::Cx => f.write_str("the context"),
            Shape::TailParam(a) => write!(f, "a @tail parameter on {a}"),
            Shape::Tail(a) => write!(f, "a @tail parameter's call on {a}"),
            Shape::Dict => f.write_str("a dictionary"),
            Shape::Apply(r) => write!(f, "a value with its dictionary giving {r}"),
            Shape::Nothing => f.write_str("no value"),
        }
    }
}

/// A Rust type whose values a carrier holds. `from_value` does not fail: the check gives every
/// argument the type of its parameter.
pub trait Rep: Sized {
    const CARRIER: Carrier;
    fn from_value(v: &Value) -> Self;
    /// `from_value` of a value it may take apart.
    #[inline]
    fn from_owned(v: Value) -> Self {
        Self::from_value(&v)
    }
    fn into_value(self) -> Value;
    fn shape() -> Shape;
    /// The value of the word `n`, for a type carried as `word`.
    #[inline]
    fn from_word(n: u64) -> Self {
        Self::from_value(&Value::Word(n))
    }
    /// The word that holds it, for a type carried as `word`.
    #[inline]
    fn into_word(self) -> u64 {
        word(&self.into_value())
    }
}

/// The word a value carried as `word` holds.
#[inline]
pub(crate) fn word(v: &Value) -> u64 {
    match v {
        Value::Word(n) => *n,
        _ => unreachable!("a word, which the check gives"),
    }
}

impl Rep for u64 {
    const CARRIER: Carrier = Carrier::Word;
    fn shape() -> Shape {
        Shape::Word
    }
    #[inline(always)]
    fn from_word(n: u64) -> u64 {
        n
    }
    #[inline(always)]
    fn into_word(self) -> u64 {
        self
    }
    #[inline]
    fn from_value(v: &Value) -> u64 {
        word(v)
    }
    #[inline]
    fn into_value(self) -> Value {
        Value::Word(self)
    }
}

/// A condition: 1 and 0.
impl Rep for bool {
    const CARRIER: Carrier = Carrier::Word;
    fn shape() -> Shape {
        Shape::Word
    }
    #[inline(always)]
    fn from_word(n: u64) -> bool {
        n != 0
    }
    #[inline(always)]
    fn into_word(self) -> u64 {
        self as u64
    }
    #[inline]
    fn from_value(v: &Value) -> bool {
        word(v) != 0
    }
    #[inline]
    fn into_value(self) -> Value {
        Value::Word(self as u64)
    }
}

/// The integer types other than `u64`: the word holds the value as `as u64` gives it,
/// sign-extended where the type has a sign, and a word past the type's width is cut to it.
macro_rules! int_reps {
    ($($t:ty),*) => {$(
        impl Rep for $t {
            const CARRIER: Carrier = Carrier::Word;
            fn shape() -> Shape {
                Shape::Word
            }
            #[inline(always)]
            fn from_word(n: u64) -> $t {
                n as $t
            }
            #[inline(always)]
            fn into_word(self) -> u64 {
                self as u64
            }
            #[inline]
            fn from_value(v: &Value) -> $t {
                word(v) as $t
            }
            #[inline]
            fn into_value(self) -> Value {
                Value::Word(self as u64)
            }
        }
    )*};
}

int_reps!(usize, u8, u16, u32, i8, i16, i32, i64);

/// A value carried by `float` holds an `f32` exactly, widened.
impl Rep for f32 {
    const CARRIER: Carrier = Carrier::Float;
    fn shape() -> Shape {
        Shape::Float
    }
    #[inline]
    fn from_value(v: &Value) -> f32 {
        <f64 as Rep>::from_value(v) as f32
    }
    #[inline]
    fn into_value(self) -> Value {
        Value::Float(self as f64)
    }
}

impl Rep for f64 {
    const CARRIER: Carrier = Carrier::Float;
    fn shape() -> Shape {
        Shape::Float
    }
    #[inline]
    fn from_value(v: &Value) -> f64 {
        match v {
            Value::Float(x) => *x,
            _ => unreachable!("a float, which the check gives"),
        }
    }
    #[inline]
    fn into_value(self) -> Value {
        Value::Float(self)
    }
}

impl Rep for Arc<str> {
    const CARRIER: Carrier = Carrier::Str;
    fn shape() -> Shape {
        Shape::Str
    }
    #[inline]
    fn from_value(v: &Value) -> Arc<str> {
        match v {
            Value::Str(t) => (**t).clone(),
            _ => unreachable!("a text, which the check gives"),
        }
    }
    #[inline]
    fn into_value(self) -> Value {
        Value::Str(Rc::new(self))
    }
}

impl Rep for String {
    const CARRIER: Carrier = Carrier::Str;
    fn shape() -> Shape {
        Shape::Str
    }
    fn from_value(v: &Value) -> String {
        str::from_ref(v).to_string()
    }
    fn into_value(self) -> Value {
        Value::Str(Rc::new(self.into()))
    }
}

impl<T: Rep> Rep for Vec<T> {
    const CARRIER: Carrier = Carrier::Seq;
    fn shape() -> Shape {
        Shape::Seq(Box::new(T::shape()))
    }
    fn from_value(v: &Value) -> Vec<T> {
        v.elems().iter().map(T::from_value).collect()
    }
    #[inline]
    fn from_owned(v: Value) -> Vec<T> {
        v.into_elems().into_iter().map(T::from_owned).collect()
    }
    fn into_value(self) -> Value {
        Value::Seq(Rc::new(self.into_iter().map(T::into_value).collect::<Vec<_>>().into()))
    }
}

impl<T: Foreign + Clone> Rep for T {
    const CARRIER: Carrier = Carrier::Obj;
    fn shape() -> Shape {
        Shape::Obj(std::any::TypeId::of::<T>(), T::NAME)
    }
    #[inline]
    fn from_value(v: &Value) -> T {
        T::from_ref(v).clone()
    }
    #[inline]
    fn from_owned(v: Value) -> T {
        match v {
            Value::Obj(o) => o.take::<T>(),
            v => T::from_value(&v),
        }
    }
    #[inline]
    fn into_value(self) -> Value {
        Value::Obj(Obj::new(self))
    }
}

/// A type whose values a function reads in place: a foreign object, a text, the elements of a
/// list, any value.
pub trait RepRef {
    fn from_ref(v: &Value) -> &Self;
    fn shape() -> Shape;
}

impl<T: Foreign> RepRef for T {
    fn shape() -> Shape {
        Shape::Obj(std::any::TypeId::of::<T>(), T::NAME)
    }
    #[inline]
    fn from_ref(v: &Value) -> &T {
        match v {
            Value::Obj(o) => o.get::<T>(),
            _ => None,
        }
        .unwrap_or_else(|| unreachable!("a value of type {}, which the check gives", T::NAME))
    }
}

impl RepRef for str {
    fn shape() -> Shape {
        Shape::Str
    }
    #[inline]
    fn from_ref(v: &Value) -> &str {
        match v {
            Value::Str(t) => t,
            _ => unreachable!("a text, which the check gives"),
        }
    }
}

/// The elements of a list.
impl RepRef for [Value] {
    fn shape() -> Shape {
        Shape::Seq(Box::new(Shape::Any))
    }
    #[inline]
    fn from_ref(v: &Value) -> &[Value] {
        v.elems()
    }
}

impl RepRef for Value {
    fn shape() -> Shape {
        Shape::Any
    }
    #[inline]
    fn from_ref(v: &Value) -> &Value {
        v
    }
}

/// The type of a value parameter of a built-in written as a Rust function: `Of<'a>` is what
/// the function takes, read from a value that lives for `'a`.
pub trait Arg {
    type Of<'a>;
    /// The function borrows the value rather than taking it.
    const BORROWED: bool = false;
    fn arg(v: &Value) -> Self::Of<'_>;
    /// The argument of the word `n`, for a parameter whose shape is a word.
    fn of_word<'a>(_: u64) -> Self::Of<'a> {
        unreachable!("a parameter that is no word")
    }
    /// The value of the last parameter `l`, taken where the function takes it whole; an owned
    /// value it borrows is kept in `keep`.
    #[inline]
    fn last<'x, 's: 'x>(l: Last<'s>, keep: &'x mut Option<Value>) -> Self::Of<'x> {
        match l {
            Last::Ref(v) => Self::arg(v),
            Last::Own(v) => Self::arg(keep.insert(v)),
        }
    }
    fn shape() -> Shape;
}

impl<T: RepRef + ?Sized + 'static> Arg for &T {
    type Of<'a> = &'a T;
    const BORROWED: bool = true;
    fn shape() -> Shape {
        T::shape()
    }
    #[inline]
    fn arg(v: &Value) -> &T {
        T::from_ref(v)
    }
}

macro_rules! owned_args {
    ($($t:ty),*) => {
        $(impl Arg for $t {
            type Of<'a> = $t;
            fn shape() -> Shape {
                <$t as Rep>::shape()
            }
            #[inline]
            fn arg(v: &Value) -> $t {
                <$t as Rep>::from_value(v)
            }
            #[inline(always)]
            fn of_word<'a>(n: u64) -> Self::Of<'a> {
                <$t as Rep>::from_word(n)
            }
            #[inline]
            fn last<'x, 's: 'x>(l: Last<'s>, _: &'x mut Option<Value>) -> $t {
                <$t as Rep>::from_value(l.get())
            }
        })*
    };
}

owned_args!(u64, usize, u32, u8, u16, i8, i16, i32, i64, bool, f64, f32, Arc<str>, String);

impl<T: Rep> Arg for Vec<T> {
    type Of<'a> = Vec<T>;
    fn shape() -> Shape {
        <Vec<T> as Rep>::shape()
    }
    fn arg(v: &Value) -> Vec<T> {
        Vec::from_value(v)
    }
    #[inline]
    fn last<'x, 's: 'x>(l: Last<'s>, _: &'x mut Option<Value>) -> Vec<T> {
        match l {
            Last::Own(v) => Vec::from_owned(v),
            Last::Ref(v) => Vec::from_value(v),
        }
    }
}

/// Any value, which a generic host function takes at `Value` (`typed!(id::<Value>)`).
impl Arg for Value {
    type Of<'a> = Value;
    fn shape() -> Shape {
        Shape::Any
    }
    #[inline]
    fn arg(v: &Value) -> Value {
        v.clone()
    }
    #[inline]
    fn last<'x, 's: 'x>(l: Last<'s>, _: &'x mut Option<Value>) -> Value {
        l.value()
    }
}

/// A list of any values.
impl Arg for Vec<Value> {
    type Of<'a> = Vec<Value>;
    fn shape() -> Shape {
        Shape::Seq(Box::new(Shape::Any))
    }
    fn arg(v: &Value) -> Vec<Value> {
        v.elems().to_vec()
    }
    #[inline]
    fn last<'x, 's: 'x>(l: Last<'s>, _: &'x mut Option<Value>) -> Vec<Value> {
        l.value().into_elems()
    }
}

/// `X?`: none or the value its `some` carries.
impl<A: Arg> Arg for Option<A> {
    type Of<'a> = Option<A::Of<'a>>;
    const BORROWED: bool = A::BORROWED;
    fn shape() -> Shape {
        Shape::Opt(Box::new(A::shape()))
    }
    #[inline]
    fn arg(v: &Value) -> Option<A::Of<'_>> {
        v.as_some().map(A::arg)
    }
}

macro_rules! tuple_args {
    ($(($($a:ident $k:tt),*)),*) => {$(
        impl<$($a: Arg),*> Arg for ($($a,)*) {
            type Of<'a> = ($($a::Of<'a>,)*);
            const BORROWED: bool = false $(|| $a::BORROWED)*;
            fn shape() -> Shape {
                Shape::Tuple(vec![$($a::shape()),*])
            }
            fn arg(v: &Value) -> ($($a::Of<'_>,)*) {
                match v {
                    Value::Tuple(vs) => ($($a::arg(&vs[$k]),)*),
                    _ => unreachable!("a tuple, which the check gives"),
                }
            }
        }

        impl<$($a: Ret),*> Ret for ($($a,)*) {
            fn shape() -> Shape {
                Shape::Tuple(vec![$($a::shape()),*])
            }
            fn ret(self) -> Result<Value, Error> {
                Ok(Value::Tuple(Rc::new(vec![$(self.$k.ret()?),*].into())))
            }
        }
    )*};
}

tuple_args!(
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

/// The result of a built-in written as a Rust function.
pub trait Ret {
    /// It is a `Result`, whose error ends the run.
    const FALLIBLE: bool = false;
    fn ret(self) -> Result<Value, Error>;
    fn shape() -> Shape;
    /// The word that holds it, for a result carried as `word`.
    #[inline]
    fn word(self) -> Result<u64, Error>
    where
        Self: Sized,
    {
        self.ret().map(|v| word(&v))
    }
}

impl<T: Rep> Ret for T {
    fn shape() -> Shape {
        T::shape()
    }
    #[inline]
    fn ret(self) -> Result<Value, Error> {
        Ok(self.into_value())
    }
    #[inline(always)]
    fn word(self) -> Result<u64, Error> {
        Ok(self.into_word())
    }
}

impl Ret for Value {
    fn shape() -> Shape {
        Shape::Any
    }
    #[inline]
    fn ret(self) -> Result<Value, Error> {
        Ok(self)
    }
}

/// No value: a function without a result.
impl Ret for () {
    fn shape() -> Shape {
        Shape::Nothing
    }
    #[inline]
    fn ret(self) -> Result<Value, Error> {
        Ok(Value::Nothing)
    }
}

impl Ret for Vec<Value> {
    fn shape() -> Shape {
        Shape::Seq(Box::new(Shape::Any))
    }
    #[inline]
    fn ret(self) -> Result<Value, Error> {
        Ok(Value::Seq(Rc::new(self.into())))
    }
}

/// `X?`: none or the `some` of a value.
impl<T: Ret> Ret for Option<T> {
    fn shape() -> Shape {
        Shape::Opt(Box::new(T::shape()))
    }
    #[inline]
    fn ret(self) -> Result<Value, Error> {
        match self {
            Some(x) => Ok(Value::some(x.ret()?)),
            None => Ok(Value::none()),
        }
    }
}

impl<T: Ret> Ret for Result<T, Error> {
    const FALLIBLE: bool = true;
    fn shape() -> Shape {
        T::shape()
    }
    #[inline]
    fn ret(self) -> Result<Value, Error> {
        self?.ret()
    }
    #[inline(always)]
    fn word(self) -> Result<u64, Error> {
        self?.word()
    }
}

/// A value a function argument takes or gives: one of a carrier's Rust types, or any value.
pub trait Data: Sized {
    fn make(self) -> Value;
    fn read(v: Value) -> Self;
    /// `f` on the value it is.
    fn with_value<R>(&self, f: impl FnOnce(&Value) -> R) -> R;
    fn shape() -> Shape;
}

impl<T: Rep + Clone> Data for T {
    #[inline]
    fn make(self) -> Value {
        Rep::into_value(self)
    }
    #[inline]
    fn with_value<R>(&self, f: impl FnOnce(&Value) -> R) -> R {
        f(&self.clone().into_value())
    }
    #[inline]
    fn read(v: Value) -> T {
        Rep::from_owned(v)
    }
    fn shape() -> Shape {
        <T as Rep>::shape()
    }
}

impl Data for Value {
    #[inline]
    fn make(self) -> Value {
        self
    }
    #[inline]
    fn with_value<R>(&self, f: impl FnOnce(&Value) -> R) -> R {
        f(self)
    }
    #[inline]
    fn read(v: Value) -> Value {
        v
    }
    fn shape() -> Shape {
        Shape::Any
    }
}

/// `X?`: none or the `some` of a value.
impl<T: Data + Clone> Data for Option<T> {
    #[inline]
    fn make(self) -> Value {
        Value::opt(self.map(Data::make))
    }
    #[inline]
    fn with_value<R>(&self, f: impl FnOnce(&Value) -> R) -> R {
        f(&self.clone().make())
    }
    #[inline]
    fn read(v: Value) -> Option<T> {
        v.into_some().map(T::read)
    }
    fn shape() -> Shape {
        Shape::Opt(Box::new(T::shape()))
    }
}

impl Data for Vec<Value> {
    #[inline]
    fn make(self) -> Value {
        Value::Seq(Rc::new(self.into()))
    }
    #[inline]
    fn with_value<R>(&self, f: impl FnOnce(&Value) -> R) -> R {
        f(&Value::Seq(Rc::new(self.clone().into())))
    }
    #[inline]
    fn read(v: Value) -> Vec<Value> {
        v.into_elems()
    }
    fn shape() -> Shape {
        Shape::Seq(Box::new(Shape::Any))
    }
}

/// A parameter of a typed host function before its last: a value (`Arg`), a function
/// (`&RunStep`), a condition (`&RunCond`), the functions of a parameter written `...`
/// (`&[RunStep]`), a `@tail` parameter (`TailParam`), the run's context (`&Cx`, first) or the
/// dictionary of a constraint (`&RunDict`, after the context, one per `where` in order). The
/// derived code holds what the call gives for it (`Hold`), views it (`View`) and passes the view
/// on (`Of`).
pub trait HostArg {
    type Hold<'c>;
    type View<'h>;
    type Of<'v>;
    /// The arguments of the call it takes: 0 for the context and a dictionary.
    const TAKES: usize = 1;
    /// The dictionaries of the call it takes.
    const DICTS: usize = 0;
    const BORROWED: bool = false;
    /// What the call `c` gives for it: argument `i`, dictionary `d`.
    fn hold<'c>(c: &'c Call<'c>, i: usize, d: usize) -> Self::Hold<'c>;
    fn view<'h>(h: &'h Self::Hold<'_>) -> Self::View<'h>;
    fn of<'v>(v: &'v Self::View<'_>) -> Self::Of<'v>;
    fn shape() -> Shape;
    /// The argument of the word `n`, for a parameter whose shape is a word.
    fn of_word<'v>(_: u64) -> Self::Of<'v> {
        unreachable!("a parameter that is no word")
    }
}

impl<A: Arg> HostArg for A {
    type Hold<'c> = &'c Value;
    type View<'h> = &'h Value;
    type Of<'v> = A::Of<'v>;
    const BORROWED: bool = A::BORROWED;
    #[inline]
    fn hold<'c>(c: &'c Call<'c>, i: usize, _: usize) -> &'c Value {
        c.value(i)
    }
    #[inline]
    fn view<'h>(h: &'h &Value) -> &'h Value {
        h
    }
    #[inline]
    fn of<'v>(v: &'v &Value) -> A::Of<'v> {
        A::arg(v)
    }
    fn shape() -> Shape {
        A::shape()
    }
    #[inline(always)]
    fn of_word<'v>(n: u64) -> A::Of<'v> {
        A::of_word(n)
    }
}

impl<'s, X: Data + 'static, Y: Data + 'static> HostArg for &'s RunStep<X, Y> {
    type Hold<'c> = RunStep<X, Y>;
    type View<'h> = &'h RunStep<X, Y>;
    type Of<'v> = &'v RunStep<X, Y>;
    const BORROWED: bool = true;
    #[inline]
    fn hold<'c>(_: &'c Call<'c>, i: usize, _: usize) -> RunStep<X, Y> {
        RunStep::new(i)
    }
    #[inline]
    fn view<'h>(h: &'h RunStep<X, Y>) -> &'h RunStep<X, Y> {
        h
    }
    #[inline]
    fn of<'v>(v: &'v &RunStep<X, Y>) -> &'v RunStep<X, Y> {
        v
    }
    fn shape() -> Shape {
        Shape::Step(Box::new(X::shape()), Box::new(Y::shape()))
    }
}

impl<'s, X: Data + 'static> HostArg for &'s RunCond<X> {
    type Hold<'c> = RunCond<X>;
    type View<'h> = &'h RunCond<X>;
    type Of<'v> = &'v RunCond<X>;
    const BORROWED: bool = true;
    #[inline]
    fn hold<'c>(_: &'c Call<'c>, i: usize, _: usize) -> RunCond<X> {
        RunCond::new(i)
    }
    #[inline]
    fn view<'h>(h: &'h RunCond<X>) -> &'h RunCond<X> {
        h
    }
    #[inline]
    fn of<'v>(v: &'v &RunCond<X>) -> &'v RunCond<X> {
        v
    }
    fn shape() -> Shape {
        Shape::Cond(Box::new(X::shape()))
    }
}

/// The functions of a parameter written `...`: the arguments from its position to the last
/// written.
impl<'s, X: Data + 'static, Y: Data + 'static> HostArg for &'s [RunStep<X, Y>] {
    type Hold<'c> = Vec<RunStep<X, Y>>;
    type View<'h> = &'h [RunStep<X, Y>];
    type Of<'v> = &'v [RunStep<X, Y>];
    const BORROWED: bool = true;
    fn hold<'c>(c: &'c Call<'c>, i: usize, _: usize) -> Vec<RunStep<X, Y>> {
        (i..c.arg_count()).map(RunStep::new).collect()
    }
    #[inline]
    fn view<'h>(h: &'h Vec<RunStep<X, Y>>) -> &'h [RunStep<X, Y>] {
        h
    }
    #[inline]
    fn of<'v>(v: &'v &[RunStep<X, Y>]) -> &'v [RunStep<X, Y>] {
        v
    }
    fn shape() -> Shape {
        Shape::Many(Box::new(Shape::Step(Box::new(X::shape()), Box::new(Y::shape()))))
    }
}

impl<X: Data + 'static> HostArg for TailParam<X> {
    type Hold<'c> = usize;
    type View<'h> = usize;
    type Of<'v> = TailParam<X>;
    const BORROWED: bool = true;
    #[inline]
    fn hold<'c>(_: &'c Call<'c>, i: usize, _: usize) -> usize {
        i
    }
    #[inline]
    fn view<'h>(h: &'h usize) -> usize {
        *h
    }
    #[inline]
    fn of<'v>(v: &'v usize) -> TailParam<X> {
        TailParam::new(*v)
    }
    fn shape() -> Shape {
        Shape::TailParam(Box::new(X::shape()))
    }
}

impl<'s, 't> HostArg for &'s Cx<'t> {
    type Hold<'c> = Cx<'c>;
    type View<'h> = &'h Cx<'h>;
    type Of<'v> = &'v Cx<'v>;
    const TAKES: usize = 0;
    const BORROWED: bool = true;
    #[inline]
    fn hold<'c>(c: &'c Call<'c>, _: usize, _: usize) -> Cx<'c> {
        Cx::of_call(c)
    }
    #[inline]
    fn view<'h>(h: &'h Cx<'_>) -> &'h Cx<'h> {
        h
    }
    #[inline]
    fn of<'v>(v: &'v &Cx<'_>) -> &'v Cx<'v> {
        v
    }
    fn shape() -> Shape {
        Shape::Cx
    }
}

/// The dictionary of a constraint a typed host function is given in a run in process: the
/// type `E: TRAIT` of a function generic in its dictionaries is registered at it
/// (`typed!(distinct::<Value, RunDict>)`), and a library implements its Rust trait of each
/// Tenon trait for it with `run_dict!`. The method runs in the run of the context it is given.
pub struct RunDict(Dict);

impl RunDict {
    /// The method at place `k` of its trait on `args`, the values of its parameters in order.
    #[inline]
    pub fn call<P: DictArgs, R: Data>(&self, cx: &Cx, k: usize, args: P) -> Result<R, Error> {
        args.with(|vals, last| self.0.apply(k, vals, last, &crate::interp::eval::Run::of_cx(cx))).map(R::read)
    }
}

impl<'s> HostArg for &'s RunDict {
    type Hold<'c> = RunDict;
    type View<'h> = &'h RunDict;
    type Of<'v> = &'v RunDict;
    const TAKES: usize = 0;
    const DICTS: usize = 1;
    const BORROWED: bool = true;
    #[inline]
    fn hold<'c>(c: &'c Call<'c>, _: usize, d: usize) -> RunDict {
        RunDict(c.dicts()[d].clone())
    }
    #[inline]
    fn view<'h>(h: &'h RunDict) -> &'h RunDict {
        h
    }
    #[inline]
    fn of<'v>(v: &'v &RunDict) -> &'v RunDict {
        v
    }
    fn shape() -> Shape {
        Shape::Dict
    }
}

/// The values a method of a dictionary is called on (`RunDict::call`): a tuple of references.
pub trait DictArgs {
    /// `f` on the values of all but the last and the value of the last.
    fn with<T>(self, f: impl FnOnce(&[Value], &Value) -> T) -> T;
}

impl<A: Data> DictArgs for (&A,) {
    #[inline]
    fn with<T>(self, f: impl FnOnce(&[Value], &Value) -> T) -> T {
        self.0.with_value(|a| f(&[], a))
    }
}

impl<A: Data, B: Data> DictArgs for (&A, &B) {
    #[inline]
    fn with<T>(self, f: impl FnOnce(&[Value], &Value) -> T) -> T {
        self.0.with_value(|a| self.1.with_value(|b| f(std::slice::from_ref(a), b)))
    }
}

impl<A: Data, B: Data, C: Data> DictArgs for (&A, &B, &C) {
    #[inline]
    fn with<T>(self, f: impl FnOnce(&[Value], &Value) -> T) -> T {
        self.0.with_value(|a| self.1.with_value(|b| self.2.with_value(|c| f(&[a.clone(), b.clone()], c))))
    }
}

/// The implementation of the Rust traits `TRAIT<A>` of a library for `RunDict`, each method
/// the method at its place of the Tenon trait, its parameters references and its result a
/// `Result` (`tenon-lang/docs/host.md` 3):
/// `run_dict! { impl<A> Eq<A> { fn eq(x: &A, y: &A) -> u64; } }`.
#[macro_export]
macro_rules! run_dict {
    ($(impl<$a:ident> $tr:path { $($m:tt)* })*) => {$(
        impl<$a: $crate::Data> $tr for $crate::RunDict {
            $crate::run_dict!(@methods 0usize; $($m)*);
        }
    )*};
    (@methods $k:expr;) => {};
    (@methods $k:expr; fn $m:ident($($x:ident: $t:ty),*) -> $r:ty; $($rest:tt)*) => {
        #[inline]
        fn $m(&self, cx: &$crate::Cx, $($x: $t),*) -> Result<$r, $crate::Error> {
            self.call(cx, $k, ($($x,)*))
        }
        $crate::run_dict!(@methods $k + 1; $($rest)*);
    };
}

/// An argument of a parameter `x:a...` whose arguments each have a type of their own (`print`),
/// with the dictionary of the constraint on its type: `apply` is the method at place `k` of
/// that trait, a method of one parameter, on it.
pub trait Apply<R> {
    fn apply(&self, cx: &Cx, k: usize) -> Result<R, Error>;
}

/// An argument and its dictionary in a run in process (`Apply`).
pub struct RunApply {
    v: Value,
    dict: RunDict,
}

impl<R: Data> Apply<R> for RunApply {
    #[inline]
    fn apply(&self, cx: &Cx, k: usize) -> Result<R, Error> {
        self.dict.call(cx, k, (&self.v,))
    }
}

/// The last parameter of a typed host function for a parameter `x:a...` whose arguments each
/// have a type of their own: what the call gives for it from argument `i` and dictionary `d`
/// on (`hold`), the value it is given where it writes none, viewed and passed on as `HostArg`
/// does.
pub trait EachArg {
    type Hold<'c>;
    type View<'h>;
    type Of<'v>;
    fn hold<'c>(c: &'c Call<'c>, i: usize, d: usize, last: &Value) -> Self::Hold<'c>;
    fn view<'h>(h: &'h Self::Hold<'_>) -> Self::View<'h>;
    fn of<'v>(v: &'v Self::View<'_>) -> Self::Of<'v>;
    fn shape() -> Shape;
}

impl<'s, R: Data + 'static> EachArg for &'s [&'s (dyn Apply<R> + 's)] {
    type Hold<'c> = Vec<RunApply>;
    type View<'h> = Vec<&'h (dyn Apply<R> + 'h)>;
    type Of<'v> = &'v [&'v (dyn Apply<R> + 'v)];
    fn hold<'c>(c: &'c Call<'c>, i: usize, d: usize, last: &Value) -> Vec<RunApply> {
        let mut vals: Vec<Value> = c.values().get(i..).unwrap_or(&[]).to_vec();
        if vals.is_empty() && !matches!(last, Value::Nothing) {
            vals.push(last.clone());
        }
        let dicts = c.dicts();
        vals.into_iter().zip(dicts.get(d..).unwrap_or(&[])).map(|(v, dict)| RunApply { v, dict: RunDict(dict.clone()) }).collect()
    }
    fn view<'h>(h: &'h Vec<RunApply>) -> Vec<&'h (dyn Apply<R> + 'h)> {
        h.iter().map(|a| a as &dyn Apply<R>).collect()
    }
    #[inline]
    fn of<'v>(v: &'v Vec<&(dyn Apply<R> + '_)>) -> &'v [&'v (dyn Apply<R> + 'v)] {
        v
    }
    fn shape() -> Shape {
        Shape::Many(Box::new(Shape::Apply(Box::new(R::shape()))))
    }
}

/// What a typed host function gives: a value (`Ret`), or a `@tail` parameter's call (`Tail`),
/// which the code that called it makes. `Out` is what the code of its built-in makes of it
/// (`out`), and `native` makes that code from `f`, the call and the value of its last parameter
/// to `Out`.
pub trait HostRet: Sized {
    type Out;
    const FALLIBLE: bool;
    fn out(self) -> Result<Self::Out, Error>;
    fn native(f: impl Fn(&Call, Last<'_>) -> Result<Self::Out, Error> + Send + Sync + 'static, typed: Typed) -> NativeFn;
    fn shape() -> Shape;
    /// The word that holds it, for a result whose shape is a word.
    fn word_out(self) -> Result<u64, Error> {
        unreachable!("a result that is no word")
    }
}

impl<T: Ret> HostRet for T {
    type Out = Value;
    const FALLIBLE: bool = T::FALLIBLE;
    #[inline(always)]
    fn out(self) -> Result<Value, Error> {
        self.ret()
    }
    #[inline(always)]
    fn word_out(self) -> Result<u64, Error> {
        self.word()
    }
    fn native(f: impl Fn(&Call, Last<'_>) -> Result<Value, Error> + Send + Sync + 'static, typed: Typed) -> NativeFn {
        NativeFn::with_typed(f, typed)
    }
    fn shape() -> Shape {
        <T as Ret>::shape()
    }
}

impl<A: Data + 'static> HostRet for Tail<A> {
    type Out = (usize, Value);
    const FALLIBLE: bool = false;
    #[inline(always)]
    fn out(self) -> Result<(usize, Value), Error> {
        Ok((self.param, self.x.make()))
    }
    fn native(f: impl Fn(&Call, Last<'_>) -> Result<(usize, Value), Error> + Send + Sync + 'static, typed: Typed) -> NativeFn {
        NativeFn::with_tail(f, typed)
    }
    fn shape() -> Shape {
        Shape::Tail(Box::new(A::shape()))
    }
}

impl<A: Data + 'static> HostRet for Result<Tail<A>, Error> {
    type Out = (usize, Value);
    const FALLIBLE: bool = true;
    #[inline(always)]
    fn out(self) -> Result<(usize, Value), Error> {
        self?.out()
    }
    fn native(f: impl Fn(&Call, Last<'_>) -> Result<(usize, Value), Error> + Send + Sync + 'static, typed: Typed) -> NativeFn {
        NativeFn::with_tail(f, typed)
    }
    fn shape() -> Shape {
        Shape::Tail(Box::new(A::shape()))
    }
}

/// A typed host function: its parameters in order (the run's context first where it takes it),
/// the last the declared last parameter, and its result. `M` is its signature, which tells the
/// impls apart.
pub trait Native<M> {
    /// The built-in, `path` the function's Rust path.
    fn native(self, path: &'static str) -> NativeFn;
}

macro_rules! natives {
    ($($a:ident)* ; $($last:ident)?) => {
        impl<F, $($a: HostArg + 'static,)* $($last: Arg + 'static,)? R: HostRet + 'static>
            Native<fn($($a,)*) -> ($($last,)? R,)> for F
        where
            F: Fn($($a,)* $($last)?) -> R
                + for<'x> Fn($($a::Of<'x>,)* $($last::Of<'x>)?) -> R
                + Copy + Send + Sync + 'static,
        {
            #[allow(non_snake_case, unused_variables, unused_mut, unused_assignments)]
            fn native(self, path: &'static str) -> NativeFn {
                let shapes = vec![$((<$a as HostArg>::shape(), <$a as HostArg>::BORROWED),)* $((<$last as Arg>::shape(), <$last as Arg>::BORROWED))?];
                let typed = typed(Arc::new(self), path, std::any::type_name::<fn($($a,)* $($last)?) -> R>(), shapes, <R as HostRet>::shape(), <R as HostRet>::FALLIBLE);
                let words = (!typed.takes_cx && typed.params.iter().all(|p| *p == Shape::Word) && typed.result == Shape::Word).then(|| Words {
                    call: Box::new(move |ws: &[u64]| {
                        let mut k = 0;
                        $(let $a = <$a as HostArg>::of_word(ws[k]);
                        k += 1;)*
                        $(let $last = <$last as Arg>::of_word(ws[k]);)?
                        self($($a,)* $($last)?).word_out()
                    }),
                    code: Box::new(move |ws: Vec<W>| {
                        let mut ws = ws.into_iter();
                        $(let $a = ws.next().expect("an operand");)*
                        $(let $last = ws.next().expect("an operand");)?
                        Box::new(move |cx| {
                            $(let $a = <$a as HostArg>::of_word($a(cx)?);)*
                            $(let $last = <$last as Arg>::of_word($last(cx)?);)?
                            self($($a,)* $($last)?).word_out()
                        })
                    }),
                });
                R::native(#[inline(always)] move |c, last| {
                    let mut keep: Option<Value> = None;
                    let mut k = 0;
                    let mut d = 0;
                    $(let $a = <$a as HostArg>::hold(c, k, d);
                    k += <$a as HostArg>::TAKES;
                    d += <$a as HostArg>::DICTS;)*
                    $(let $a = <$a as HostArg>::view(&$a);)*
                    $(let $a = <$a as HostArg>::of(&$a);)*
                    self($($a,)* $(<$last as Arg>::last(last, &mut keep))?).out()
                }, typed).with_words(words)
            }
        }
    };
}

natives!(;);
natives!(; L);
natives!(A; L);
natives!(A B; L);
natives!(A B C; L);
natives!(A B C D; L);
natives!(A B C D E; L);
natives!(A B C D E G; L);
natives!(A B C D E G H; L);
natives!(A B C D E G H I; L);
natives!(A B C D E G H I J; L);
natives!(A B C D E G H I J K; L);
natives!(A B C D E G H I J K M; L);
natives!(A B C D E G H I J K M N; L);
natives!(A B C D E G H I J K M N O; L);
natives!(A B C D E G H I J K M N O P; L);
natives!(A B C D E G H I J K M N O P Q; L);
natives!(A B C D E G H I J K M N O P Q S; L);
natives!(A B C D E G H I J K M N O P Q S T; L);
natives!(A B C D E G H I J K M N O P Q S T U; L);
natives!(A B C D E G H I J K M N O P Q S T U V; L);

/// `Native` of a function whose last parameter is an `EachArg` (`print`).
macro_rules! natives_each {
    ($($a:ident)*) => {
        impl<F, $($a: HostArg + 'static,)* X: EachArg + 'static, R: HostRet + 'static>
            Native<fn($($a,)*) -> (R, X, ())> for F
        where
            F: Fn($($a,)* X) -> R
                + for<'x> Fn($($a::Of<'x>,)* X::Of<'x>) -> R
                + Copy + Send + Sync + 'static,
        {
            #[allow(non_snake_case, unused_variables, unused_mut, unused_assignments)]
            fn native(self, path: &'static str) -> NativeFn {
                let shapes = vec![$((<$a as HostArg>::shape(), <$a as HostArg>::BORROWED),)* (<X as EachArg>::shape(), true)];
                let typed = typed(Arc::new(self), path, std::any::type_name::<fn($($a,)* X) -> R>(), shapes, <R as HostRet>::shape(), <R as HostRet>::FALLIBLE);
                R::native(move |c, last| {
                    let mut k = 0;
                    let mut d = 0;
                    $(let $a = <$a as HostArg>::hold(c, k, d);
                    k += <$a as HostArg>::TAKES;
                    d += <$a as HostArg>::DICTS;)*
                    let x = <X as EachArg>::hold(c, k, d, last.get());
                    $(let $a = <$a as HostArg>::view(&$a);)*
                    let x = <X as EachArg>::view(&x);
                    $(let $a = <$a as HostArg>::of(&$a);)*
                    self($($a,)* <X as EachArg>::of(&x)).out()
                }, typed)
            }
        }
    };
}

natives_each!();
natives_each!(A);
natives_each!(A B);
natives_each!(A B C);

/// The `Typed` of the function `f` at `path` of the signature `sig`, its parameters' shapes and
/// whether each is borrowed `shapes`, the context first where it takes it.
fn typed(f: Arc<dyn std::any::Any + Send + Sync>, path: &'static str, sig: &'static str, mut shapes: Vec<(Shape, bool)>, result: Shape, fallible: bool) -> Typed {
    let takes_cx = shapes.first().is_some_and(|(s, _)| *s == Shape::Cx);
    if takes_cx {
        shapes.remove(0);
    }
    let borrowed = shapes.iter().take(32).enumerate().fold(0u32, |m, (i, (_, b))| m | (*b as u32) << i);
    Typed { f, path, sig, params: shapes.into_iter().map(|(s, _)| s).collect(), borrowed, result, fallible, takes_cx }
}

/// A function of the run's context alone.
impl<F, R: Ret + 'static> Native<fn(&'static Cx<'static>) -> (R,)> for F
where
    F: for<'x> Fn(&'x Cx<'x>) -> R + Copy + Send + Sync + 'static,
{
    fn native(self, path: &'static str) -> NativeFn {
        let typed = Typed {
            f: Arc::new(self),
            path,
            sig: std::any::type_name::<fn(&Cx) -> R>(),
            params: Vec::new(),
            borrowed: 0,
            result: R::shape(),
            fallible: R::FALLIBLE,
            takes_cx: true,
        };
        NativeFn::with_typed(move |c, _| self(c.cx()).ret(), typed)
    }
}

impl NativeFn {
    /// The typed host function `f` (`typed!`) as a built-in: each argument read as its
    /// parameter's type, a function argument as a `Step` or `Cond`, the last from the value the
    /// call is given, the result made a value.
    pub fn of<M>(f: super::registry::Named<impl Native<M>>) -> NativeFn {
        f.f.native(f.path)
    }
}
