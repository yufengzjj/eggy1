//! The language's own modules (`std/*.tn`) as a library (`library`): their sources, the
//! Rust code of the built-in functions they declare and of the implementations of their traits
//! for `num` and `text`, by full name, and the Rust types of their foreign types; the operators
//! a call of an `Impl::Operator` evaluates in place on words; what a condition is; the types
//! `num` and `text` by name, for the host.

use super::ast::{Holds, Lit, Pipe, Slot};
use super::builtins::{Impl, shown, word_of};
use super::call::Call;
use super::error::Error;
use super::eval::{Env, Value, distinct, step};
use super::registry::Library;
use super::rep::Carrier;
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

/// The language's modules every program opens.
const OPENED: [&str; 6] = ["opt", "list", "pipe", "num", "io", "time"];

/// The `num` that `inf` gives: greater than every other, +infinity to arithmetic.
const INF: u64 = u64::MAX;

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
    l.func("num.inf", crate::native!(inf));
    l.func("list.empty", crate::native!(empty));
    l.func("list.index", crate::native!(index));
    l.func("time.clock", crate::native!(clock));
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
    const ALL: [Operator; 9] = [Operator::Add, Operator::Sub, Operator::Mul, Operator::Div, Operator::Less, Operator::Equal, Operator::Not, Operator::And, Operator::Or];

    /// Its place among the operators, which a cell holds (`ast::Cell::fast`).
    pub(crate) fn code(self) -> u8 {
        Operator::ALL.iter().position(|o| *o == self).expect("an operator") as u8
    }

    pub(crate) fn of_code(c: u8) -> Operator {
        Operator::ALL[c as usize]
    }

    /// The value of a call with the operands `args`, evaluated on `set` in the run of `env`:
    /// `&&` and `||` evaluate each only while the result is open.
    #[inline]
    pub(crate) fn apply(self, env: &Env, args: &[Pipe], set: &Value) -> Result<u64, Error> {
        Ok(match (self, args) {
            (Operator::Not, [x]) => (env.word(x, set)? == 0) as u64,
            (Operator::And, xs) => {
                for c in xs {
                    if env.word(c, set)? == 0 {
                        return Ok(0);
                    }
                }
                1
            }
            (Operator::Or, xs) => {
                for c in xs {
                    if env.word(c, set)? != 0 {
                        return Ok(1);
                    }
                }
                0
            }
            (o, [x, y]) => o.words(env.word(x, set)?, env.word(y, set)?),
            _ => unreachable!("{self:?} applied to {} operands", args.len()),
        })
    }

    /// The method on the values `x` and `y`, as a dictionary runs it.
    pub(crate) fn values(self, x: &Value, y: &Value) -> Value {
        Value::Word(self.words(word_of(x), word_of(y)))
    }

    pub(crate) fn words(self, a: u64, b: u64) -> u64 {
        match self {
            Operator::Less => (a < b) as u64,
            Operator::Equal => (a == b) as u64,
            o => arith(o, a, b),
        }
    }
}

/// `a op b` for `+ - * /`, `inf` as +infinity: `+` and `*` give `inf` on overflow or an `inf`
/// operand, `-` stops at 0 (`n - inf` is 0), `/` gives `inf` for a 0 divisor and 0 for an
/// `inf` one.
fn arith(op: Operator, a: u64, b: u64) -> u64 {
    match op {
        Operator::Add if a != INF && b != INF => a.checked_add(b).unwrap_or(INF),
        Operator::Mul if a != INF && b != INF => a.checked_mul(b).unwrap_or(INF),
        Operator::Add | Operator::Mul => INF,
        Operator::Sub if b == INF => 0,
        Operator::Sub if a == INF => INF,
        Operator::Sub => a.saturating_sub(b),
        _ if b == 0 => INF,
        _ if b == INF => 0,
        _ if a == INF => INF,
        _ => a / b,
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

impl Env<'_> {
    /// Whether the condition `e`, a `num`, is not 0 for the value `set`.
    pub(crate) fn holds(&self, e: &Pipe, set: &Value) -> bool {
        self.word(e, set).unwrap_or_else(|err| {
            super::eval::fail(&err);
            0
        }) != 0
    }
}


/// The built-in functions and methods the language's modules declare, by full name, but those
/// that are plain Rust functions.
fn own() -> Vec<(&'static str, Impl)> {
    let op = Impl::Operator;
    vec![
        ("pipe.union", Impl::owned(union)),
        ("pipe.first", Impl::owned(first)),
        ("num.(eq num).==", op(Operator::Equal)),
        ("num.(eq text).==", Impl::native(|c, y| Ok(Value::Word(c.value(0).same(y.get()) as u64)))),
        ("num.(eq [a]).==", Impl::native(|c, y| {
            let (d, env) = (&c.dicts()[0], c.env());
            let (Value::Seq(a), Value::Seq(b)) = (c.value(0), y.get()) else {
                return Ok(Value::Word(0));
            };
            if a.len() != b.len() {
                return Ok(Value::Word(0));
            }
            for (x, y) in a.iter().zip(b) {
                if !d.eq(env, x, y)? {
                    return Ok(Value::Word(0));
                }
            }
            Ok(Value::Word(1))
        })),
        ("num.(eq a?).==", Impl::native(|c, y| {
            Ok(Value::Word(match (c.value(0).as_some(), y.get().as_some()) {
                (None, None) => true,
                (Some(x), Some(y)) => c.dicts()[0].eq(c.env(), x, y)?,
                _ => false,
            } as u64))
        })),
        ("num.(ord num).<", op(Operator::Less)),
        ("num.(ord text).<", Impl::native(|c, y| Ok(Value::Word(match (c.value(0), y.get()) {
            (Value::Str(a), Value::Str(b)) => a.as_bytes() < b.as_bytes(),
            (a, b) => unreachable!("texts, not {} and {}", shown(a), shown(b)),
        } as u64)))),
        ("num.(arith num).+", op(Operator::Add)),
        ("num.(arith num).-", op(Operator::Sub)),
        ("num.(arith num).*", op(Operator::Mul)),
        ("num.(arith num)./", op(Operator::Div)),
        ("num.!", op(Operator::Not)),
        ("num.&&", op(Operator::And)),
        ("num.||", op(Operator::Or)),
        ("io.(show num).show", Impl::unstructural(|_, x| Ok(Value::Str(match x.get() {
            Value::Word(INF) => "inf".into(),
            v => shown(v).into(),
        })))),
        ("io.(show text).show", Impl::native(|_, x| Ok(x.value()))),
        ("io.(show [a]).show", Impl::native(|c, x| {
            let d = &c.dicts()[0];
            let shown = x.get().elems().iter().map(|v| d.show(c.env(), v));
            let shown = shown.collect::<Result<Vec<_>, _>>()?;
            Ok(Value::Str(format!("[{}]", shown.join(", ")).into()))
        })),
        ("io.(show a?).show", Impl::unstructural(|c, x| Ok(Value::Str(match x.get().as_some() {
            None => "none".into(),
            Some(v) => c.dicts()[0].show(c.env(), v)?.into(),
        })))),
        ("io.assert", Impl::owned(assert)),
        ("io.print", Impl::owned(print)),
        ("pipe.if", Impl::owned(|c, x| {
            let i = if c.holds(0, &x) { 1 } else { 2 };
            c.run(i, x)
        })),
        ("pipe.id", Impl::owned(|_, x| Ok(x))),
        ("pipe.same", Impl::native(|c, x| {
            Ok(Value::Word(match (c.value(0).as_some(), x.get().as_some()) {
                (Some(r), Some(x)) => c.dicts()[0].eq(c.env(), r, x)?,
                _ => false,
            } as u64))
        })),
        ("list.filter", Impl::owned(|c, l| {
            Ok(Value::Seq(l.into_elems().into_iter().filter(|x| c.holds(0, x)).collect()))
        })),
        ("list.distinct", Impl::owned(|c, l| {
            let (d, env) = (&c.dicts()[0], c.env());
            if d.structural() {
                return Ok(Value::Seq(distinct(l.into_elems())));
            }
            let mut out: Vec<Value> = Vec::new();
            for c in l.into_elems() {
                let mut seen = false;
                for o in &out {
                    if d.eq(env, o, &c)? {
                        seen = true;
                        break;
                    }
                }
                if !seen {
                    out.push(c);
                }
            }
            Ok(Value::Seq(out))
        })),
        ("list.map", Impl::owned(|c, l| {
            let out = l.into_elems().into_iter().map(|x| c.run(0, x));
            Ok(Value::Seq(out.collect::<Result<_, _>>()?))
        })),
        ("list.flat_map", Impl::owned(|c, l| {
            let mut out = Vec::new();
            for x in l.into_elems() {
                out.extend(c.run(0, x)?.into_elems());
            }
            Ok(Value::Seq(out))
        })),
        ("list.filter_map", Impl::owned(|c, l| {
            let mut out = Vec::new();
            for x in l.into_elems() {
                out.extend(c.run(0, x)?.into_some());
            }
            Ok(Value::Seq(out))
        })),
        ("list.one", Impl::owned(|_, x| Ok(Value::Seq(vec![x])))),
        ("list.concat", Impl::owned(|c, y| {
            let mut out = c.value(0).elems().to_vec();
            out.extend(y.into_elems());
            Ok(Value::Seq(out))
        })),
        ("list.any", Impl::native(|c, l| {
            Ok(Value::Word(l.get().elems().iter().any(|x| c.holds(0, x)) as u64))
        })),
        ("list.all", Impl::native(|c, l| {
            let l = l.get().elems();
            Ok(Value::Word((!l.is_empty() && l.iter().all(|x| c.holds(0, x))) as u64))
        })),
    ]
}

fn inf() -> u64 {
    INF
}

fn empty() -> Vec<Value> {
    Vec::new()
}

fn index(i: u64, l: &[Value]) -> Option<Value> {
    usize::try_from(i).ok().filter(|_| i != INF).and_then(|i| l.get(i).cloned())
}

fn clock() -> u64 {
    super::vars::epoch_ns() / 1_000_000
}

fn union(c: &Call, set: Value) -> Result<Value, Error> {
    let mut out = Vec::new();
    for i in 0..c.args().len() {
        match c.run(i, set.clone())? {
            Value::Seq(l) => out.extend(l),
            v => unreachable!("a pipeline of union gives a list, not {}", shown(&v)),
        }
    }
    Ok(Value::Seq(out))
}

fn first(c: &Call, set: Value) -> Result<Value, Error> {
    if c.args().is_empty() {
        return Ok(Value::Seq(Vec::new()));
    }
    let (d, env) = (c.dicts()[0].clone(), c.env());
    for i in 0..c.args().len() {
        let out = c.run(i, set.clone())?;
        let (o, s) = (out.elems(), set.elems());
        if o.is_empty() {
            continue;
        }
        if o.len() != s.len() {
            return Ok(out);
        }
        for (a, b) in o.iter().zip(s) {
            if !d.eq(env, a, b)? {
                return Ok(out);
            }
        }
    }
    Ok(set)
}

fn assert(c: &Call, set: Value) -> Result<Value, Error> {
    if word_of(c.value(0)) != 0 {
        return Ok(set);
    }
    Err(Error::new(match c.values().get(1) {
        Some(Value::Str(m)) => m.to_string(),
        _ => match &set {
            Value::Str(t) => t.to_string(),
            v => shown(v),
        },
    }))
}

/// Writes each argument by its dictionary of `show`, in order; without arguments, the value
/// it is given.
fn print(c: &Call, set: Value) -> Result<Value, Error> {
    let (args, env, dicts) = (c.args(), c.env(), c.dicts());
    let show = |(a, d): (&Pipe, &super::traits::Dict)| -> Result<String, Error> {
        match a {
            Pipe::Lit(Lit::Str(t)) => Ok(t.to_string()),
            Pipe::Var(Slot::Local(g, Holds::Value)) => d.show(env, &env.reg(g)),
            a if super::ast::gives_tuple(a) => d.show(env, &env.tuple_value(a, &set)?),
            s => d.show(env, &step(s, set.clone(), env)?),
        }
    };
    let shown = match args.is_empty() {
        true => vec![dicts[0].show(env, &set)?],
        false => args.iter().zip(dicts.iter()).map(show).collect::<Result<Vec<_>, _>>()?,
    };
    c.failed().map_or(Ok(()), Err)?;
    let line = shown.join(" ");
    #[cfg(test)]
    super::builtins::PRINTED.with(|p| p.borrow_mut().push(line.clone()));
    super::eval::printed(&format!("{line}
"));
    Ok(set)
}
