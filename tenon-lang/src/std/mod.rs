//! The language's own modules (`std/*.tn`) as a library (`library`): their sources, the
//! Rust code of the built-in functions they declare and of the implementations of their traits,
//! by full name, typed host functions generic in their dictionaries (`RunDict` in process, which
//! the Rust traits of `eq`, `ord`, `show` and `arith` are implemented for), and the Rust types of
//! their foreign types.

pub mod float;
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
    l.carried::<u64>("num", "u64", Carrier::Word);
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
    l.typed("f64.float", named!(float::float));
    l.typed("f64.trunc", named!(float::trunc));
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
