//! The language's own modules (`std/*.tn`) as a library (`library`): their sources, the
//! Rust code of the built-in functions they declare and of the implementations of their traits,
//! by full name, typed host functions generic in their dictionaries (`RunDict` in process, which
//! the Rust traits of `eq`, `ord`, `show` and `arith` are implemented for), and the Rust types of
//! their foreign types; the operators a call of an `Impl::Operator` evaluates in place on words;
//! the types `num` and `text` by name, for the host.

use super::builtins::word_of;
use super::eval::Value;
use super::registry::Library;
use super::rep::Carrier;
use super::rep::RunDict;
use super::step::{RunCond, RunStep};
use super::types::{Elem, Ty, no_args};
use std::sync::{Arc, LazyLock};

/// The sources of the language's modules, which every program opens, in the order they are
/// read: `opt` first, since `X?` is written in the others; a source settles the constraints of
/// its `def`s once read, so `num` and `io`, whose traits have the implementations the others use,
/// come next.
pub(crate) const SOURCES: [(&str, &str); 6] = [
    ("opt", include_str!("opt.tn")),
    ("num", include_str!("num.tn")),
    ("io", include_str!("io.tn")),
    ("list", include_str!("list.tn")),
    ("pipe", include_str!("pipe.tn")),
    ("time", include_str!("time.tn")),
];

/// The function `rt::$f` with its Rust path, for `Library::typed`.
macro_rules! rt {
    ($($f:tt)*) => {
        super::registry::Named { f: super::rt::$($f)*, path: concat!("tenon_lang::rt::", stringify!($($f)*)) }
    };
}

/// The language's modules every program opens.
const OPENED: [&str; 6] = ["opt", "list", "pipe", "num", "io", "time"];

crate::run_dict! {
    impl<A> super::rt::num::Eq<A> {
        fn eq(x: &A, y: &A) -> u64;
    }
    impl<A> super::rt::num::Ord<A> {
        fn lt(x: &A, y: &A) -> u64;
    }
    impl<A> super::rt::num::Arith<A> {
        fn add(x: &A, y: &A) -> A;
        fn sub(x: &A, y: &A) -> A;
        fn mul(x: &A, y: &A) -> A;
        fn div(x: &A, y: &A) -> A;
    }
    impl<A> super::rt::io::Show<A> {
        fn show(x: &A) -> Arc<str>;
    }
}

/// The language's modules, the first library every host installs.
pub fn library() -> Library {
    let mut l = Library::new("std");
    for (module, text) in SOURCES {
        l.source(module, text, "the language");
    }
    for module in OPENED {
        l.opens(module);
    }
    l.carried::<u64>("num", "u64", Carrier::Word);
    l.carried::<Arc<str>>("text", "std::sync::Arc<str>", Carrier::Str);
    l.carried::<Vec<Value>>("array", "std::vec::Vec<a>", Carrier::Seq);
    for (full, op) in [
        ("num.(eq num).==", Operator::Equal),
        ("num.(ord num).<", Operator::Less),
        ("num.(arith num).+", Operator::Add),
        ("num.(arith num).-", Operator::Sub),
        ("num.(arith num).*", Operator::Mul),
        ("num.(arith num)./", Operator::Div),
        ("num.!", Operator::Not),
        ("num.&&", Operator::And),
        ("num.||", Operator::Or),
    ] {
        l.operator(full, op);
    }
    l.typed("pipe.if", rt!(pipe::if_then::<Value, RunCond<Value>>));
    l.typed("num.inf", rt!(num::inf));
    l.typed("num.(eq text).==", rt!(num::eq_text));
    l.typed("num.(eq [a]).==", rt!(num::eq_list::<Value, RunDict>));
    l.typed("num.(eq a?).==", rt!(num::eq_opt::<Value, RunDict>));
    l.typed("num.(ord text).<", rt!(num::less_text));
    l.unstructural("io.(show num).show", rt!(io::show_num));
    l.typed("io.(show text).show", rt!(io::show_text));
    l.typed("io.(show [a]).show", rt!(io::show_list::<Value, RunDict>));
    l.unstructural("io.(show a?).show", rt!(io::show_opt::<Value, RunDict>));
    l.typed("io.print", rt!(io::print));
    l.typed("io.assert", rt!(io::assert));
    l.typed("list.filter", rt!(list::filter::<Value, RunCond<Value>>));
    l.typed("list.any", rt!(list::any::<Value, RunCond<Value>>));
    l.typed("list.all", rt!(list::all::<Value, RunCond<Value>>));
    l.typed("list.empty", rt!(list::empty::<Value>));
    l.typed("list.index", rt!(list::index::<Value>));
    l.typed("list.distinct", rt!(list::distinct::<Value, RunDict>));
    l.typed("list.map", rt!(list::map::<Value, Value, RunStep<Value, Value>>));
    l.typed("list.flat_map", rt!(list::flat_map::<Value, Value, RunStep<Value, Vec<Value>>>));
    l.typed("list.filter_map", rt!(list::filter_map::<Value, Value, RunStep<Value, Option<Value>>>));
    l.typed("list.one", rt!(list::one::<Value>));
    l.typed("list.concat", rt!(list::concat::<Value>));
    l.typed("pipe.id", rt!(pipe::id::<Value>));
    l.typed("pipe.union", rt!(pipe::union::<Value, Value, RunStep<Vec<Value>, Vec<Value>>>));
    l.typed("pipe.first", rt!(pipe::first::<Value, RunDict, RunStep<Vec<Value>, Vec<Value>>>));
    l.typed("pipe.same", rt!(pipe::same::<Value, RunDict>));
    l.typed("time.clock", rt!(time::clock));
    l
}

/// The code of the calls the check resolves to the methods of `eq`, `ord` and `arith` for
/// `num`, and of `!`, `&&` and `||`: each evaluates its operands as words.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Operator {
    Add,
    Sub,
    Mul,
    Div,
    Less,
    Equal,
    Not,
    And,
    Or,
}

impl Operator {
    /// The method on the values `x` and `y`, as a dictionary runs it.
    pub(crate) fn values(self, x: &Value, y: &Value) -> Value {
        Value::Word(self.words(word_of(x), word_of(y)))
    }

    pub(crate) fn words(self, a: u64, b: u64) -> u64 {
        use super::rt::num;
        match self {
            Operator::Less => num::less_num(a, b) as u64,
            Operator::Equal => num::eq_num(a, b) as u64,
            Operator::Add => num::add(a, b),
            Operator::Sub => num::sub(a, b),
            Operator::Mul => num::mul(a, b),
            _ => num::div(a, b),
        }
    }
}

impl Ty {
    /// The type `num` of the module `num`.
    #[cfg(test)]
    pub(crate) fn num() -> Ty {
        Ty::num_ref().clone()
    }

    pub(crate) fn num_ref() -> &'static Ty {
        static NUM: LazyLock<Ty> = LazyLock::new(|| Ty::Foreign(Elem::named("num").expect("the module num declares num"), no_args()));
        &NUM
    }

    pub(crate) fn text_ref() -> &'static Ty {
        static TEXT: LazyLock<Ty> = LazyLock::new(|| Ty::Foreign(Elem::named("text").expect("the module io declares text"), no_args()));
        &TEXT
    }

    #[inline]
    pub fn is_num(&self) -> bool {
        matches!((self, Ty::num_ref()), (Ty::Foreign(e, _), Ty::Foreign(n, _)) if e == n)
    }

    #[inline]
    pub fn is_text(&self) -> bool {
        matches!((self, Ty::text_ref()), (Ty::Foreign(e, _), Ty::Foreign(n, _)) if e == n)
    }
}
