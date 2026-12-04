//! How the core holds values and how Rust code reads and makes them: the carriers, `Rep` for
//! the Rust types of a carrier, and the adapters that make a plain Rust function a built-in
//! (`NativeFn::of`, `NativeFn::of_call`), reading each argument as the type of its parameter.

use super::builtins::{NativeFn, Typed};
use super::call::Call;
use super::error::Error;
use super::eval::Value;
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
/// of the foreign type the Rust type of this id holds, of `X?`, of a tuple.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Shape {
    Any,
    Word,
    Str,
    Seq(Box<Shape>),
    Obj(std::any::TypeId, &'static str),
    Opt(Box<Shape>),
    Tuple(Vec<Shape>),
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
        }
    }
}

/// A Rust type whose values a carrier holds. `from_value` does not fail: the check gives every
/// argument the type of its parameter.
pub trait Rep: Sized {
    const CARRIER: Carrier;
    fn from_value(v: &Value) -> Self;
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

/// The type of a parameter of a built-in written as a Rust function: `Of<'a>` is what the
/// function takes, read from a value that lives for `'a`.
pub trait Arg {
    type Of<'a>;
    /// The function borrows the value rather than taking it.
    const BORROWED: bool = false;
    fn arg(v: &Value) -> Self::Of<'_>;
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

impl<A: Arg, B: Arg> Arg for (A, B) {
    type Of<'a> = (A::Of<'a>, B::Of<'a>);
    const BORROWED: bool = A::BORROWED || B::BORROWED;
    fn shape() -> Shape {
        Shape::Tuple(vec![A::shape(), B::shape()])
    }
    fn arg(v: &Value) -> (A::Of<'_>, B::Of<'_>) {
        match v {
            Value::Tuple(vs) => (A::arg(&vs[0]), B::arg(&vs[1])),
            _ => unreachable!("a tuple, which the check gives"),
        }
    }
}

/// The result of a built-in written as a Rust function.
pub trait Ret {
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

impl<A: Ret, B: Ret> Ret for (A, B) {
    fn shape() -> Shape {
        Shape::Tuple(vec![A::shape(), B::shape()])
    }
    fn ret(self) -> Result<Value, Error> {
        Ok(Value::Tuple(Rc::from([self.0.ret()?, self.1.ret()?])))
    }
}

impl<T: Ret> Ret for Result<T, Error> {
    fn shape() -> Shape {
        T::shape()
    }
    #[inline]
    fn ret(self) -> Result<Value, Error> {
        self?.ret()
    }
}

/// A Rust function that is a built-in without function parameters: its parameters in order,
/// the last the declared last parameter. `M` is its signature, which tells the impls apart.
pub trait Native<M> {
    /// The built-in, `path` the function's Rust path.
    fn native(self, path: &'static str) -> NativeFn;
}

/// `Native` for a function that also reads the call, its first parameter.
pub trait NativeOfCall<M> {
    fn native(self) -> NativeFn;
}

macro_rules! natives {
    ($($a:ident)* ; $($last:ident)?) => {
        impl<F, $($a: Arg + 'static,)* $($last: Arg + 'static,)? R: Ret + 'static>
            Native<fn($($a,)* $($last)?) -> R> for F
        where
            F: Fn($($a,)* $($last)?) -> R
                + for<'x> Fn($($a::Of<'x>,)* $($last::Of<'x>)?) -> R
                + Copy + Send + Sync + 'static,
        {
            #[allow(non_snake_case, unused_variables, unused_mut, unused_assignments)]
            fn native(self, path: &'static str) -> NativeFn {
                let typed = Typed {
                    f: Arc::new(self),
                    path,
                    sig: std::any::type_name::<fn($($a,)* $($last)?) -> R>(),
                    params: vec![$($a::shape(),)* $($last::shape())?],
                    borrowed: {
                        let mut bits = 0u32;
                        let mut k = 0;
                        $(bits |= (<$a as Arg>::BORROWED as u32) << k;
                        k += 1;)*
                        $(bits |= (<$last as Arg>::BORROWED as u32) << k;)?
                        bits
                    },
                    result: R::shape(),
                };
                NativeFn::with_typed(move |c, last| {
                    let mut k = 0;
                    $(let $a = c.arg::<$a>(k);
                    k += 1;)*
                    self($($a,)* $($last::arg(last.get()))?).ret()
                }, typed)
            }
        }

        impl<F, $($a: Arg + 'static,)* $($last: Arg + 'static,)? R: Ret + 'static>
            NativeOfCall<fn($($a,)* $($last)?) -> R> for F
        where
            F: for<'e, 'p> Fn(&'e Call<'p>, $($a,)* $($last)?) -> R
                + for<'x, 'e, 'p> Fn(&'e Call<'p>, $($a::Of<'x>,)* $($last::Of<'x>)?) -> R
                + Send + Sync + 'static,
        {
            #[allow(non_snake_case, unused_variables, unused_mut, unused_assignments)]
            fn native(self) -> NativeFn {
                NativeFn::new(move |c, last| {
                    let mut k = 0;
                    $(let $a = c.arg::<$a>(k);
                    k += 1;)*
                    self(c, $($a,)* $($last::arg(last.get()))?).ret()
                })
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

impl NativeFn {
    /// The plain Rust function `f` (`native!`) as a built-in: each argument read as its
    /// parameter's type, the last from the value the call is given, the result made a value.
    pub fn of<M>(f: super::registry::Named<impl Native<M>>) -> NativeFn {
        f.f.native(f.path)
    }

    /// `of` for a function that also reads the call, its first parameter.
    pub fn of_call<M>(f: impl NativeOfCall<M>) -> NativeFn {
        f.native()
    }
}
