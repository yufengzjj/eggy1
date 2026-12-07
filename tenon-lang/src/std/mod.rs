//! The language's own modules (`std/*.tn`) as a library (`library`): their sources, the
//! Rust code of the built-in functions they declare and of the implementations of their traits,
//! by full name, typed host functions generic in their dictionaries (`RunDict` in process, which
//! the Rust traits of `eq`, `ord`, `show`, `arith` and `number` are implemented for), and the Rust types of
//! their foreign types.

pub mod float;
pub mod int;
pub mod io;
pub mod list;
pub mod num;
pub mod pipe;
pub mod time;

use super::eval::Value;
use super::registry::Library;
use super::rep::Carrier;
use super::rep::RunDict;
use super::step::{RunCond, RunStep};
use std::sync::Arc;

/// The sources of the language's modules, which every program opens, in the order they are
/// read: `opt` first, since `X?` is written in the others; a source settles the constraints of
/// its `def`s once read, so `num` and `io`, whose traits have the implementations the others use,
/// come next; `f64`, which no library opens, last.
pub(crate) const SOURCES: [(&str, &str); 7] = [
    ("opt", include_str!("opt.tn")),
    ("num", include_str!("num.tn")),
    ("io", include_str!("io.tn")),
    ("list", include_str!("list.tn")),
    ("pipe", include_str!("pipe.tn")),
    ("time", include_str!("time.tn")),
    ("f64", include_str!("f64.tn")),
];

/// The function `$f` of std's Rust with its path, for `Library::typed`.
macro_rules! named {
    ($($f:tt)*) => {
        super::registry::Named { f: $($f)*, path: concat!("tenon_lang::std::", stringify!($($f)*)) }
    };
}

/// The language's modules every program opens.
const OPENED: [&str; 6] = ["opt", "list", "pipe", "num", "io", "time"];

crate::run_dict! {
    impl<A> num::Eq<A> {
        fn eq(x: &A, y: &A) -> u64;
    }
    impl<A> num::Ord<A> {
        fn lt(x: &A, y: &A) -> u64;
        fn le(x: &A, y: &A) -> u64;
    }
    impl<A> num::Arith<A> {
        fn add(x: &A, y: &A) -> A;
        fn sub(x: &A, y: &A) -> A;
        fn mul(x: &A, y: &A) -> A;
        fn div(x: &A, y: &A) -> A;
        fn neg(x: &A) -> A;
    }
    impl<A> io::Show<A> {
        fn show(x: &A) -> Arc<str>;
    }
    impl<A> num::Number<A> {
        fn bits(x: &A) -> u64;
        fn value(x: &A) -> f64;
        fn kind(x: &A) -> u64;
    }
}

/// The type `$t` of `num`, carried by `word`, and its implementations and functions, whose Rust
/// is `int::$t`.
macro_rules! int_type {
    ($l:ident, $($t:ident)*) => {$(
        $l.word::<$t>(stringify!($t), stringify!($t));
        $l.typed(concat!("num.(eq ", stringify!($t), ").=="), named!(int::$t::eq));
        $l.typed(concat!("num.(ord ", stringify!($t), ").<"), named!(int::$t::lt));
        $l.typed(concat!("num.(ord ", stringify!($t), ").<="), named!(int::$t::le));
        $l.typed(concat!("num.(arith ", stringify!($t), ").+"), named!(int::$t::add));
        $l.typed(concat!("num.(arith ", stringify!($t), ").-"), named!(int::$t::sub));
        $l.typed(concat!("num.(arith ", stringify!($t), ").*"), named!(int::$t::mul));
        $l.typed(concat!("num.(arith ", stringify!($t), ")./"), named!(int::$t::div));
        $l.typed(concat!("@prefix num.(arith ", stringify!($t), ").-"), named!(int::$t::neg));
        $l.typed(concat!("io.(show ", stringify!($t), ").show"), named!(int::$t::show));
        $l.typed(concat!("num.", stringify!($t), "_literal"), named!(int::$t::literal));
        $l.typed(concat!("num.(number ", stringify!($t), ").bits"), named!(int::$t::bits));
        $l.typed(concat!("num.(number ", stringify!($t), ").float_value"), named!(int::$t::value));
        $l.typed(concat!("num.(number ", stringify!($t), ").kind"), named!(int::$t::kind));
        $l.typed(concat!("num.", stringify!($t)), named!(int::$t::to::<Value, RunDict>));
    )*};
}

/// The language's modules as a library, which a host installs first where its programs use them.
pub fn library() -> Library {
    let mut l = Library::new("std");
    for (module, text) in SOURCES {
        l.source(module, text, "the language");
    }
    for module in OPENED {
        l.opens(module);
    }
    l.word::<u64>("num", "u64");
    l.carried::<f64>("f64", "f64", Carrier::Float);
    l.carried::<Arc<str>>("text", "std::sync::Arc<str>", Carrier::Str);
    l.carried::<Vec<Value>>("array", "std::vec::Vec<a>", Carrier::Seq);
    l.typed("num.(eq num).==", named!(num::eq_num));
    l.typed("num.(ord num).<", named!(num::less_num));
    l.typed("num.(ord num).<=", named!(num::le_num));
    l.typed("num.(arith num).+", named!(num::add));
    l.typed("num.(arith num).-", named!(num::sub));
    l.typed("num.(arith num).*", named!(num::mul));
    l.typed("num.(arith num)./", named!(num::div));
    l.typed("@prefix num.(arith num).-", named!(num::neg));
    l.typed("@prefix num.!", named!(num::not));
    l.typed("num.(eq f64).==", named!(float::eq));
    l.typed("num.(ord f64).<", named!(float::less));
    l.typed("num.(ord f64).<=", named!(float::le));
    l.typed("num.(arith f64).+", named!(float::add));
    l.typed("num.(arith f64).-", named!(float::sub));
    l.typed("num.(arith f64).*", named!(float::mul));
    l.typed("num.(arith f64)./", named!(float::div));
    l.typed("@prefix num.(arith f64).-", named!(float::neg));
    l.typed("io.(show f64).show", named!(float::show));
    l.typed("num.inf", named!(float::inf));
    l.typed("num.nan", named!(float::nan));
    l.typed("num.(number num).bits", named!(num::bits_num));
    l.typed("num.(number num).float_value", named!(num::value_num));
    l.typed("num.(number num).kind", named!(num::kind_num));
    l.typed("num.num", named!(num::to_num::<Value, RunDict>));
    l.typed("num.(number f64).bits", named!(float::bits));
    l.typed("num.(number f64).float_value", named!(float::value));
    l.typed("num.(number f64).kind", named!(float::kind));
    l.typed("num.f64", named!(float::to::<Value, RunDict>));
    int_type!(l, u8 u16 u32 i8 i16 i32 i64);
    l.carried::<f32>("f32", "f32", Carrier::Float);
    l.typed("num.(eq f32).==", named!(float::f32::eq));
    l.typed("num.(ord f32).<", named!(float::f32::less));
    l.typed("num.(ord f32).<=", named!(float::f32::le));
    l.typed("num.(arith f32).+", named!(float::f32::add));
    l.typed("num.(arith f32).-", named!(float::f32::sub));
    l.typed("num.(arith f32).*", named!(float::f32::mul));
    l.typed("num.(arith f32)./", named!(float::f32::div));
    l.typed("@prefix num.(arith f32).-", named!(float::f32::neg));
    l.typed("io.(show f32).show", named!(float::f32::show));
    l.typed("num.f32_literal", named!(float::f32::literal));
    l.typed("num.(number f32).bits", named!(float::f32::bits));
    l.typed("num.(number f32).float_value", named!(float::f32::value));
    l.typed("num.(number f32).kind", named!(float::f32::kind));
    l.typed("num.f32", named!(float::f32::to::<Value, RunDict>));
    l.typed("f64.round", named!(float::round));
    l.typed("f64.floor", named!(float::floor));
    l.typed("f64.ceil", named!(float::ceil));
    l.typed("pipe.if", named!(pipe::if_then::<Value, RunCond<Value>>));
    l.typed("num.(eq text).==", named!(num::eq_text));
    l.typed("num.(eq [a]).==", named!(num::eq_list::<Value, RunDict>));
    l.typed("num.(eq a?).==", named!(num::eq_opt::<Value, RunDict>));
    l.typed("num.(ord text).<", named!(num::less_text));
    l.typed("num.(ord text).<=", named!(num::le_text));
    l.typed("io.(show num).show", named!(io::show_num));
    l.typed("io.(show text).show", named!(io::show_text));
    l.typed("io.(show [a]).show", named!(io::show_list::<Value, RunDict>));
    l.typed("io.(show a?).show", named!(io::show_opt::<Value, RunDict>));
    l.typed("io.of_literal", named!(io::of_literal));
    l.typed("io.print", named!(io::print));
    l.typed("io.assert", named!(io::assert));
    l.typed("list.filter", named!(list::filter::<Value, RunCond<Value>>));
    l.typed("list.any", named!(list::any::<Value, RunCond<Value>>));
    l.typed("list.all", named!(list::all::<Value, RunCond<Value>>));
    l.typed("list.empty", named!(list::empty::<Value>));
    l.typed("list.index", named!(list::index::<Value>));
    l.typed("list.distinct", named!(list::distinct::<Value, RunDict>));
    l.typed("list.map", named!(list::map::<Value, Value, RunStep<Value, Value>>));
    l.typed("list.flat_map", named!(list::flat_map::<Value, Value, RunStep<Value, Vec<Value>>>));
    l.typed("list.filter_map", named!(list::filter_map::<Value, Value, RunStep<Value, Option<Value>>>));
    l.typed("list.one", named!(list::one::<Value>));
    l.typed("list.concat", named!(list::concat::<Value>));
    l.typed("pipe.id", named!(pipe::id::<Value>));
    l.typed("pipe.union", named!(pipe::union::<Value, Value, RunStep<Vec<Value>, Vec<Value>>>));
    l.typed("pipe.first", named!(pipe::first::<Value, RunDict, RunStep<Vec<Value>, Vec<Value>>>));
    l.typed("pipe.same", named!(pipe::same::<Value, RunDict>));
    l.typed("time.clock", named!(time::clock));
    l
}
