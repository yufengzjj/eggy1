//! The language's own modules (`std/*.tn`) as a library (`library`): their sources, the
//! Rust code of the built-in functions they declare and of the implementations of their traits
//! for `num` and `text`, by full name, and the Rust types of their foreign types; the operators
//! a call of an `Impl::Operator` evaluates in place on words; what a condition is; the types
//! `num` and `text` by name, for the host.

use super::ast::{Lit, Pipe};
use super::builtins::Shaped;
use super::builtins::{Impl, NativeFn, shown, word_of};
use super::call::Call;
use super::compile::Site;
use super::error::Error;
use super::eval::Value;
use super::registry::Library;
use super::rep::Carrier;
use super::rep::Shape;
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

/// The language's modules, the first library every host installs.
pub fn library() -> Library {
    let mut l = Library::new("std");
    for (module, text) in SOURCES {
        l.source(module, text, "the language");
    }
    for module in OPENED {
        l.opens(module);
    }
    l.rust_type::<u64>("num", "u64", Carrier::Word);
    l.rust_type::<Arc<str>>("text", "std::sync::Arc<str>", Carrier::Str);
    l.rust_type::<Vec<Value>>("array", "std::vec::Vec<a>", Carrier::Seq);
    for (full, imp) in own() {
        l.imp(full, imp);
    }
    l.typed("pipe.if", rt!(pipe::if_then::<Value>));
    l.typed("num.inf", rt!(num::inf));
    l.typed("num.(eq text).==", rt!(num::eq_text));
    l.typed("num.(ord text).<", rt!(num::less_text));
    l.imp("io.(show num).show", Impl::Unstructural(NativeFn::of(rt!(io::show_num))));
    l.typed("io.(show text).show", rt!(io::show_text));
    l.typed("list.empty", rt!(list::empty::<Value>));
    l.typed("list.index", rt!(list::index::<Value>));
    l.typed("list.one", rt!(list::one::<Value>));
    l.typed("list.concat", rt!(list::concat::<Value>));
    l.typed("pipe.id", rt!(pipe::id::<Value>));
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



/// The built-in functions and methods of the language's modules that take functions or
/// dictionaries, by full name, and the operators: Rust code on values, which calls the generic
/// function its item declares where it has one (`std::list::map` for `list.map`).
fn own() -> Vec<(&'static str, Impl)> {
    let op = Impl::Operator;
    vec![
        ("pipe.union", Impl::owned(|c, l| {
            let n = c.arg_count();
            let ps: Vec<_> = (0..n).map(|i| move |x: Vec<Value>| c.run(i, Value::Seq(x)).map(Value::into_elems)).collect();
            super::rt::pipe::union(&ps, l.into_elems()).map(Value::Seq)
        })),
        ("pipe.first", Impl::owned(|c, l| {
            let n = c.arg_count();
            let d = c.dicts()[0].clone();
            let ps: Vec<_> = (0..n).map(|i| move |x: Vec<Value>| c.run(i, Value::Seq(x)).map(Value::into_elems)).collect();
            super::rt::pipe::first(|a, b| d.eq(c.env(), a, b), &ps, l.into_elems()).map(Value::Seq)
        })),
        ("num.(eq num).==", op(Operator::Equal)),
        ("num.(eq [a]).==", Impl::native(|c, y| {
            let (d, env) = (&c.dicts()[0], c.env());
            let (Value::Seq(a), Value::Seq(b)) = (c.value(0), y.get()) else {
                return Ok(Value::Word(0));
            };
            Ok(Value::Word(super::rt::num::eq_list(|x, y| d.eq(env, x, y), a, b)? as u64))
        })),
        ("num.(eq a?).==", Impl::native(|c, y| {
            let d = &c.dicts()[0];
            Ok(Value::Word(super::rt::num::eq_opt(|x, y| d.eq(c.env(), x, y), c.value(0).as_some(), y.get().as_some())? as u64))
        })),
        ("num.(ord num).<", op(Operator::Less)),
        ("num.(arith num).+", op(Operator::Add)),
        ("num.(arith num).-", op(Operator::Sub)),
        ("num.(arith num).*", op(Operator::Mul)),
        ("num.(arith num)./", op(Operator::Div)),
        ("num.!", op(Operator::Not)),
        ("num.&&", op(Operator::And)),
        ("num.||", op(Operator::Or)),
        ("io.(show [a]).show", Impl::native(|c, x| {
            let d = &c.dicts()[0];
            Ok(Value::Str(super::rt::io::show_list(|v| d.show(c.env(), v), x.get().elems())?.into()))
        })),
        ("io.(show a?).show", Impl::unstructural(|c, x| {
            let d = &c.dicts()[0];
            Ok(Value::Str(super::rt::io::show_opt(|v| d.show(c.env(), v), x.get().as_some())?.into()))
        })),
        ("io.assert", Impl::owned(assert_value)),
        ("io.print", Impl::owned(print_values)),
        ("pipe.same", Impl::native(|c, x| {
            let d = &c.dicts()[0];
            Ok(Value::Word(super::rt::pipe::same(|a, b| d.eq(c.env(), a, b), c.value(0).as_some(), x.get().as_some())? as u64))
        })),
        ("list.filter", Impl::owned(|c, l| super::rt::list::filter(|x| Ok(c.holds(0, x)), l.into_elems()).map(Value::Seq))),
        ("list.distinct", Impl::owned(|c, l| {
            let (d, env) = (&c.dicts()[0], c.env());
            if d.structural() {
                return Ok(Value::Seq(super::eval::distinct(l.into_elems())));
            }
            super::rt::list::distinct(|a, b| d.eq(env, a, b), l.into_elems()).map(Value::Seq)
        })),
        ("list.map", Impl::owned(|c, l| super::rt::list::map(|x| c.run(0, x), l.into_elems()).map(Value::Seq))),
        ("list.flat_map", Impl::owned(|c, l| super::rt::list::flat_map(|x| c.run(0, x).map(Value::into_elems), l.into_elems()).map(Value::Seq))),
        ("list.filter_map", Impl::owned(|c, l| super::rt::list::filter_map(|x| c.run(0, x).map(Value::into_some), l.into_elems()).map(Value::Seq))),
        ("list.any", Impl::native(|c, l| super::rt::list::any(|x| Ok(c.holds(0, x)), l.get().elems()).map(|b| Value::Word(b as u64)))),
        ("list.all", Impl::native(|c, l| super::rt::list::all(|x| Ok(c.holds(0, x)), l.get().elems()).map(|b| Value::Word(b as u64)))),
    ]
}

/// What the generic function of `rt` that std's code on values of `sig` calls takes, borrows
/// and gives.
pub(crate) fn shaped(sig: &super::types::Sig) -> Option<&'static Shaped> {
    static SHAPES: LazyLock<Vec<(&'static str, Shaped)>> = LazyLock::new(|| shapes().into_iter().map(|(full, params, borrowed, result)| (full, Shaped { params, borrowed, result })).collect());
    for (full, s) in SHAPES.iter() {
        if full.split_once('.') == Some((&*sig.module, &*sig.name)) {
            return Some(s);
        }
    }
    None
}

/// What the generic functions of `rt` that std's code on values calls take, borrow (by bit)
/// and give.
pub(crate) fn shapes() -> Vec<(&'static str, Vec<Shape>, u32, Shape)> {
    let any = || Box::new(Shape::Any);
    let list = || Shape::Seq(any());
    let step = || Shape::Step(any(), any());
    vec![
        ("pipe.union", vec![Shape::Many(Box::new(step())), list()], 0, list()),
        ("pipe.first", vec![Shape::Many(Box::new(step())), list()], 0, list()),
        ("pipe.same", vec![Shape::Opt(any()), Shape::Opt(any())], 0b11, Shape::Word),
        ("list.filter", vec![Shape::Cond(any()), list()], 0, list()),
        ("list.any", vec![Shape::Cond(any()), list()], 0b10, Shape::Word),
        ("list.all", vec![Shape::Cond(any()), list()], 0b10, Shape::Word),
        ("list.distinct", vec![list()], 0, list()),
        ("list.map", vec![step(), list()], 0, list()),
        ("list.flat_map", vec![step(), list()], 0, list()),
        ("list.filter_map", vec![step(), list()], 0, list()),
    ]
}

/// `assert` on values: the message is `msg` where written, else the value it is given.
fn assert_value(c: &Call, set: Value) -> Result<Value, Error> {
    let msg = match c.values().get(1) {
        Some(Value::Str(m)) => m.to_string(),
        _ => match &set {
            Value::Str(t) => t.to_string(),
            v => shown(v),
        },
    };
    super::rt::io::assert(word_of(c.value(0)) != 0, &msg).map(|()| set)
}

/// Evaluates each argument in order, then writes each by its dictionary of `show`; without
/// arguments, the value it is given.
fn print_values(c: &Call, set: Value) -> Result<Value, Error> {
    let (env, dicts) = (c.env(), c.dicts());
    let shown = match c.site() {
        _ if c.arg_count() == 0 => vec![dicts[0].show(env, &set)?],
        None => c.values().iter().zip(dicts.iter()).map(|(v, d)| d.show(env, v)).collect::<Result<Vec<_>, _>>()?,
        Some(args) => {
            let args: &Site = args;
            let mut vals = Vec::with_capacity(args.len());
            for (i, a) in args.iter().enumerate() {
                vals.push(match a {
                    Pipe::Lit(Lit::Str(_)) => Value::Nothing,
                    a if super::ast::gives_tuple(a) => args.tuple_code(i)(env, &set)?,
                    _ => args.code(i)(env, set.clone())?,
                });
            }
            c.failed().map_or(Ok(()), Err)?;
            let mut shown = Vec::with_capacity(args.len());
            for ((a, d), v) in args.iter().zip(dicts.iter()).zip(&vals) {
                shown.push(match a {
                    Pipe::Lit(Lit::Str(t)) => t.to_string(),
                    _ => d.show(env, v)?,
                });
            }
            shown
        }
    };
    c.failed().map_or(Ok(()), Err)?;
    super::rt::io::print(&shown.join(" "));
    Ok(set)
}
