//! How the core holds values and how Rust code reads and makes them: the carriers, `Rep` for
//! the Rust types of a carrier, and the adapters that make a typed host function a built-in
//! (`NativeFn::of`), reading each argument as the type of its parameter.

use super::builtins::{NativeFn, Typed};
use super::call::Call;
use super::error::Error;
use super::eval::{Cx, Last, Value};
use super::step::{ArgCond, ArgStep, Cond, Step, Tail, TailParam};
use super::value::{Foreign, Obj};
use std::rc::Rc;
use std::sync::Arc;

/// How the core holds a value: a machine word (`Value::Word`), a text (`Value::Str`), a sequence of
/// values (`Value::Seq`) or an opaque object of the host (`Value::Obj`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Carrier {
    Word,
    Str,
    Seq,
    Obj,
}

impl Carrier {
    const NAMES: [(Carrier, &'static str); 4] = [(Carrier::Word, "word"), (Carrier::Str, "str"), (Carrier::Seq, "seq"), (Carrier::Obj, "obj")];

    pub fn name(self) -> &'static str {
        Carrier::NAMES.iter().find(|(c, _)| *c == self).unwrap().1
    }

    pub fn named(n: &str) -> Option<Carrier> {
        Carrier::NAMES.iter().find(|(_, m)| *m == n).map(|(c, _)| *c)
    }
}

/// The values a Rust type stands for, which `install` checks against declared types: those of
/// any type, of a type carried as a word, a text or a sequence of the values of its parameter,
/// of the foreign type the Rust type of this id holds, of `X?`, of a tuple; a function from
/// the first to the second (`Step`), a condition on the first (`Cond`), the functions of a
/// parameter written `...` (`Many`), the run's context (`Cx`), a `@tail` parameter called on
/// the first (`TailParam`), and a result that has one called on the first (`Tail`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Shape {
    Any,
    Word,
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
}

impl std::fmt::Display for Shape {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Shape::Any => f.write_str("any value"),
            Shape::Word => f.write_str("a word"),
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
}

/// The word a value carried as `word` holds.
#[inline]
fn word(v: &Value) -> u64 {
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
    #[inline]
    fn from_value(v: &Value) -> u64 {
        word(v)
    }
    #[inline]
    fn into_value(self) -> Value {
        Value::Word(self)
    }
}

impl Rep for usize {
    const CARRIER: Carrier = Carrier::Word;
    fn shape() -> Shape {
        Shape::Word
    }
    #[inline]
    fn from_value(v: &Value) -> usize {
        usize::try_from(word(v)).unwrap_or(usize::MAX)
    }
    #[inline]
    fn into_value(self) -> Value {
        Value::Word(self as u64)
    }
}

/// `inf` and numbers past `u32::MAX` are `u32::MAX`.
impl Rep for u32 {
    const CARRIER: Carrier = Carrier::Word;
    fn shape() -> Shape {
        Shape::Word
    }
    #[inline]
    fn from_value(v: &Value) -> u32 {
        u32::try_from(word(v)).unwrap_or(u32::MAX)
    }
    #[inline]
    fn into_value(self) -> Value {
        Value::Word(self as u64)
    }
}

/// A condition: 1 and 0.
impl Rep for bool {
    const CARRIER: Carrier = Carrier::Word;
    fn shape() -> Shape {
        Shape::Word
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

impl Rep for Arc<str> {
    const CARRIER: Carrier = Carrier::Str;
    fn shape() -> Shape {
        Shape::Str
    }
    #[inline]
    fn from_value(v: &Value) -> Arc<str> {
        match v {
            Value::Str(t) => t.clone(),
            _ => unreachable!("a text, which the check gives"),
        }
    }
    #[inline]
    fn into_value(self) -> Value {
        Value::Str(self)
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
        Value::Str(self.into())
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
        Value::Seq(self.into_iter().map(T::into_value).collect())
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
            #[inline]
            fn last<'x, 's: 'x>(l: Last<'s>, _: &'x mut Option<Value>) -> $t {
                <$t as Rep>::from_value(l.get())
            }
        })*
    };
}

owned_args!(u64, usize, u32, bool, Arc<str>, String);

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
                Ok(Value::Tuple(Rc::from([$(self.$k.ret()?),*])))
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
}

impl<T: Rep> Ret for T {
    fn shape() -> Shape {
        T::shape()
    }
    #[inline]
    fn ret(self) -> Result<Value, Error> {
        Ok(self.into_value())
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

impl Ret for Vec<Value> {
    fn shape() -> Shape {
        Shape::Seq(Box::new(Shape::Any))
    }
    #[inline]
    fn ret(self) -> Result<Value, Error> {
        Ok(Value::Seq(self))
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

impl Data for Vec<Value> {
    #[inline]
    fn make(self) -> Value {
        Value::Seq(self)
    }
    #[inline]
    fn with_value<R>(&self, f: impl FnOnce(&Value) -> R) -> R {
        f(&Value::Seq(self.clone()))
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
/// (`&dyn Step`), a condition (`&dyn Cond`), the functions of a parameter written `...`
/// (`&[&dyn Step]`), a `@tail` parameter (`TailParam`) or the run's context (`&Cx`, first). The derived code holds what the
/// call gives for it (`Hold`), views it (`View`) and passes the view on (`Of`).
pub trait HostArg {
    type Hold<'c>;
    type View<'h>;
    type Of<'v>;
    /// The arguments of the call it takes: 0 for the context.
    const TAKES: usize = 1;
    const BORROWED: bool = false;
    fn hold<'c>(c: &'c Call<'c>, i: usize) -> Self::Hold<'c>;
    fn view<'h>(h: &'h Self::Hold<'_>) -> Self::View<'h>;
    fn of<'v>(v: &'v Self::View<'_>) -> Self::Of<'v>;
    fn shape() -> Shape;
}

impl<A: Arg> HostArg for A {
    type Hold<'c> = &'c Value;
    type View<'h> = &'h Value;
    type Of<'v> = A::Of<'v>;
    const BORROWED: bool = A::BORROWED;
    #[inline]
    fn hold<'c>(c: &'c Call<'c>, i: usize) -> &'c Value {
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
}

impl<'s, X: Data + 'static, Y: Data + 'static> HostArg for &'s (dyn Step<X, Y> + 's) {
    type Hold<'c> = ArgStep<'c>;
    type View<'h> = &'h (dyn Step<X, Y> + 'h);
    type Of<'v> = &'v (dyn Step<X, Y> + 'v);
    const BORROWED: bool = true;
    #[inline]
    fn hold<'c>(c: &'c Call<'c>, i: usize) -> ArgStep<'c> {
        ArgStep::new(c, i)
    }
    #[inline]
    fn view<'h>(h: &'h ArgStep<'_>) -> &'h (dyn Step<X, Y> + 'h) {
        h
    }
    #[inline]
    fn of<'v>(v: &'v &(dyn Step<X, Y> + '_)) -> &'v (dyn Step<X, Y> + 'v) {
        *v
    }
    fn shape() -> Shape {
        Shape::Step(Box::new(X::shape()), Box::new(Y::shape()))
    }
}

impl<'s, X: Data + 'static> HostArg for &'s (dyn Cond<X> + 's) {
    type Hold<'c> = ArgCond<'c>;
    type View<'h> = &'h (dyn Cond<X> + 'h);
    type Of<'v> = &'v (dyn Cond<X> + 'v);
    const BORROWED: bool = true;
    #[inline]
    fn hold<'c>(c: &'c Call<'c>, i: usize) -> ArgCond<'c> {
        ArgCond::new(c, i)
    }
    #[inline]
    fn view<'h>(h: &'h ArgCond<'_>) -> &'h (dyn Cond<X> + 'h) {
        h
    }
    #[inline]
    fn of<'v>(v: &'v &(dyn Cond<X> + '_)) -> &'v (dyn Cond<X> + 'v) {
        *v
    }
    fn shape() -> Shape {
        Shape::Cond(Box::new(X::shape()))
    }
}

/// The functions of a parameter written `...`: the arguments from its position to the last
/// written.
impl<'s, X: Data + 'static, Y: Data + 'static> HostArg for &'s [&'s (dyn Step<X, Y> + 's)] {
    type Hold<'c> = Vec<ArgStep<'c>>;
    type View<'h> = Vec<&'h (dyn Step<X, Y> + 'h)>;
    type Of<'v> = &'v [&'v (dyn Step<X, Y> + 'v)];
    const BORROWED: bool = true;
    fn hold<'c>(c: &'c Call<'c>, i: usize) -> Vec<ArgStep<'c>> {
        (i..c.arg_count()).map(|k| ArgStep::new(c, k)).collect()
    }
    fn view<'h>(h: &'h Vec<ArgStep<'_>>) -> Vec<&'h (dyn Step<X, Y> + 'h)> {
        h.iter().map(|s| s as &dyn Step<X, Y>).collect()
    }
    #[inline]
    fn of<'v>(v: &'v Vec<&(dyn Step<X, Y> + '_)>) -> &'v [&'v (dyn Step<X, Y> + 'v)] {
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
    fn hold<'c>(_: &'c Call<'c>, i: usize) -> usize {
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
    type Hold<'c> = &'c Cx<'c>;
    type View<'h> = &'h Cx<'h>;
    type Of<'v> = &'v Cx<'v>;
    const TAKES: usize = 0;
    const BORROWED: bool = true;
    #[inline]
    fn hold<'c>(c: &'c Call<'c>, _: usize) -> &'c Cx<'c> {
        c.cx()
    }
    #[inline]
    fn view<'h>(h: &'h &Cx<'_>) -> &'h Cx<'h> {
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
}

impl<T: Ret> HostRet for T {
    type Out = Value;
    const FALLIBLE: bool = T::FALLIBLE;
    #[inline(always)]
    fn out(self) -> Result<Value, Error> {
        self.ret()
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
                let mut params = vec![$(<$a as HostArg>::shape(),)* $(<$last as Arg>::shape())?];
                let takes_cx = params.first() == Some(&Shape::Cx);
                if takes_cx {
                    params.remove(0);
                }
                let mut borrowed = 0u32;
                let mut k = 0;
                $(if <$a as HostArg>::TAKES > 0 {
                    borrowed |= (<$a as HostArg>::BORROWED as u32) << k;
                    k += 1;
                })*
                $(borrowed |= (<$last as Arg>::BORROWED as u32) << k;)?
                let typed = Typed {
                    f: Arc::new(self),
                    path,
                    sig: std::any::type_name::<fn($($a,)* $($last)?) -> R>(),
                    params,
                    borrowed,
                    result: <R as HostRet>::shape(),
                    fallible: <R as HostRet>::FALLIBLE,
                    takes_cx,
                };
                R::native(#[inline(always)] move |c, last| {
                    let mut keep: Option<Value> = None;
                    let mut k = 0;
                    $(let $a = <$a as HostArg>::hold(c, k);
                    k += <$a as HostArg>::TAKES;)*
                    $(let $a = <$a as HostArg>::view(&$a);)*
                    $(let $a = <$a as HostArg>::of(&$a);)*
                    self($($a,)* $(<$last as Arg>::last(last, &mut keep))?).out()
                }, typed)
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
