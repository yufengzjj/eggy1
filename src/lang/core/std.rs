//! The Rust code of the language's own modules (`core/*.pipe`): the built-in functions they
//! declare and the implementations of their traits for `num` and `text`, by full name
//! (`implementation`), as `host` gives the host's; the operators a call of an `Impl::Operator`
//! evaluates in place on words; what a condition is; the types `num` and `text` by name, for
//! the host. The rest of the language reads none of it but through `implementation`.

use super::ast::{Args, Holds, Lit, Pipe, Slot};
use super::builtins::{Impl, shown, word_of};
use super::error::Error;
use super::eval::{Env, Steps, Value, distinct, run_arg, step};
use super::types::{Elem, Ty, no_args};
use std::sync::{Arc, LazyLock};

/// The sources of the language's modules, which every program opens, in the order they are
/// read: `opt` first, since `X?` is written in the others; a source settles the constraints of
/// its `def`s once read, so `num` and `io`, whose traits have the implementations the others use,
/// come next.
pub(crate) const SOURCES: [(&str, &str); 6] = [
    ("opt", include_str!("opt.pipe")),
    ("num", include_str!("num.pipe")),
    ("io", include_str!("io.pipe")),
    ("list", include_str!("list.pipe")),
    ("pipe", include_str!("pipe.pipe")),
    ("time", include_str!("time.pipe")),
];

/// The modules every program opens: the language's, the forms' `tuple` and the one the host
/// registers for its element type.
pub const OPENED: [&str; 8] = ["opt", "list", "pipe", "tuple", "num", "io", "time", "term"];

/// Which of the language's traits the trait `name` of the module `module` is: `eq`, `ord` and
/// `show`, which tuples have by a rule and `@derive` makes.
pub(crate) fn core_trait(module: &str, name: &str) -> Option<super::traits::Core> {
    match (module, name) {
        ("num", "eq") => Some(super::traits::Core::Eq),
        ("num", "ord") => Some(super::traits::Core::Ord),
        ("io", "show") => Some(super::traits::Core::Show),
        _ => None,
    }
}

/// The `num` that `inf` gives: greater than every other, +infinity to arithmetic.
const INF: u64 = u64::MAX;

/// The Rust code of the built-in function or method of the full name `full` a module of the
/// language declares.
pub(crate) fn implementation(full: &str) -> Option<Impl> {
    OWN.iter().find(|(n, _)| *n == full).map(|(_, imp)| imp.clone())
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

    fn words(self, a: u64, b: u64) -> u64 {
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
    pub fn num() -> Ty {
        Ty::num_ref().clone()
    }

    pub fn num_ref() -> &'static Ty {
        static NUM: LazyLock<Ty> = LazyLock::new(|| Ty::Foreign(Elem::named("num").expect("the module num declares num"), no_args()));
        &NUM
    }

    /// The type `text` of the module `io`.
    pub fn text() -> Ty {
        Ty::text_ref().clone()
    }

    pub fn text_ref() -> &'static Ty {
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
    /// Whether the condition `e`, a `num`, is not 0 for the input `set`.
    pub(crate) fn holds(&self, e: &Pipe, set: &Value) -> bool {
        self.word(e, set).unwrap_or_else(|err| {
            super::eval::fail(&err);
            0
        }) != 0
    }
}

/// `list.index`, whose call `(index 0)` on a list variable `eval` runs without copying the list.
static INDEX: LazyLock<Impl> = LazyLock::new(|| Impl::of(|i: u64, l: &[Value]| usize::try_from(i).ok().filter(|_| i != INF).and_then(|i| l.get(i).cloned())));

/// Whether `imp` is the implementation of `list.index`.
pub(crate) fn is_index(imp: &Impl) -> bool {
    matches!((imp, &*INDEX), (Impl::Native(a), Impl::Native(b)) if std::ptr::addr_eq(Arc::as_ptr(a), Arc::as_ptr(b)))
}

/// The built-in functions and methods the language's modules declare, by full name.
pub(crate) static OWN: LazyLock<Vec<(&str, Impl)>> = LazyLock::new(|| {
    let op = Impl::Operator;
    vec![
        ("pipe.union", Impl::owned(union)),
        ("pipe.first", Impl::owned(first)),
        ("num.(eq num).==", op(Operator::Equal)),
        ("num.(eq text).==", Impl::native(|_, vs, y, _| Ok(Value::Word(vs[0].same(y.get()) as u64)))),
        ("num.(eq [a]).==", Impl::native(|_, vs, y, env| {
            let d = &env.where_dicts()[0];
            let (Value::List(a), Value::List(b)) = (&vs[0], y.get()) else { return Ok(Value::Word(0)) };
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
        ("num.(eq a?).==", Impl::native(|_, vs, y, env| Ok(Value::Word(match (vs[0].as_some(), y.get().as_some()) {
            (None, None) => true,
            (Some(x), Some(y)) => env.where_dicts()[0].eq(env, x, y)?,
            _ => false,
        } as u64)))),
        ("num.(ord num).<", op(Operator::Less)),
        ("num.(ord text).<", Impl::native(|_, vs, y, _| Ok(Value::Word(match (&vs[0], y.get()) {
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
        ("num.inf", Impl::of(|| INF)),
        ("io.(show num).show", Impl::unstructural(|_, _, x, _| Ok(Value::Str(match x.get() {
            Value::Word(INF) => "inf".into(),
            v => shown(v).into(),
        })))),
        ("io.(show text).show", Impl::native(|_, _, x, _| Ok(x.value()))),
        ("io.(show [a]).show", Impl::native(|_, _, x, env| {
            let d = &env.where_dicts()[0];
            let shown = x.get().elems().iter().map(|v| d.show(env, v)).collect::<Result<Vec<_>, _>>()?;
            Ok(Value::Str(format!("[{}]", shown.join(", ")).into()))
        })),
        ("io.(show a?).show", Impl::unstructural(|_, _, x, env| Ok(Value::Str(match x.get().as_some() {
            None => "none".into(),
            Some(v) => env.where_dicts()[0].show(env, v)?.into(),
        })))),
        ("io.assert", Impl::owned(assert)),
        ("io.print", Impl::owned(print)),
        ("pipe.if", Impl::owned(|a, _, x, env| {
            let i = if env.holds(&a[0], &x) { 1 } else { 2 };
            run_arg(a, i, x, env)
        })),
        ("pipe.id", Impl::owned(|_, _, x, _| Ok(x))),
        ("pipe.same", Impl::native(|_, vs, x, env| Ok(Value::Word(match (vs[0].as_some(), x.get().as_some()) {
            (Some(r), Some(x)) => env.where_dicts()[0].eq(env, r, x)?,
            _ => false,
        } as u64)))),
        ("list.filter", Impl::owned(|a, _, l, env| Ok(Value::List(l.into_elems().into_iter().filter(|x| env.holds(&a[0], x)).collect())))),
        ("list.empty", Impl::of(Vec::<Value>::new)),
        ("list.distinct", Impl::owned(|_, _, l, env| {
            let d = &env.where_dicts()[0];
            if d.structural() {
                return Ok(Value::List(distinct(l.into_elems())));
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
            Ok(Value::List(out))
        })),
        ("list.any", Impl::native(|a, _, l, env| Ok(Value::Word(l.get().elems().iter().any(|x| env.holds(&a[0], x)) as u64)))),
        ("list.all", Impl::native(|a, _, l, env| Ok(Value::Word((!l.get().elems().is_empty() && l.get().elems().iter().all(|x| env.holds(&a[0], x))) as u64)))),
        ("list.index", INDEX.clone()),
        ("time.clock", Impl::of(|| super::vars::epoch_ns() / 1_000_000)),
    ]
});

fn union(ps: &Args, _: &[Value], set: Value, env: &Env) -> Steps {
    let mut out = Vec::new();
    for i in 0..ps.len() {
        match run_arg(ps, i, set.clone(), env)? {
            Value::List(l) => out.extend(l),
            v => unreachable!("a pipeline of union gives a list, not {}", shown(&v)),
        }
    }
    Ok(Value::List(out))
}

fn first(ps: &Args, _: &[Value], set: Value, env: &Env) -> Steps {
    if ps.is_empty() {
        return Ok(Value::List(Vec::new()));
    }
    let d = env.where_dicts()[0].clone();
    for i in 0..ps.len() {
        let out = run_arg(ps, i, set.clone(), env)?;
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

fn assert(_: &Args, vs: &[Value], set: Value, _: &Env) -> Steps {
    if word_of(&vs[0]) != 0 {
        return Ok(set);
    }
    Err(Error(match vs.get(1) {
        Some(Value::Str(m)) => m.to_string(),
        _ => match &set {
            Value::Str(t) => t.to_string(),
            v => shown(v),
        },
    }))
}

/// Writes each argument by its dictionary of `show`, in order; without arguments, the value
/// it is given.
fn print(args: &Args, _: &[Value], set: Value, env: &Env) -> Steps {
    let dicts = env.where_dicts();
    let show = |(a, d): (&Pipe, &super::traits::Dict)| -> Result<String, Error> {
        match a {
            Pipe::Lit(Lit::Str(t)) => Ok(t.to_string()),
            Pipe::Var(Slot::Local(g, Holds::Value)) => d.show(env, &env.reg(g)),
            a if matches!(a, Pipe::Index(..)) || super::ast::gives_tuple(a) => d.show(env, &env.tuple_value(a, &set)?),
            s => d.show(env, &step(s, set.clone(), env)?),
        }
    };
    let shown = match args.is_empty() {
        true => vec![dicts[0].show(env, &set)?],
        false => args.iter().zip(dicts.iter()).map(show).collect::<Result<Vec<_>, _>>()?,
    };
    super::eval::failed().map_or(Ok(()), Err)?;
    let line = shown.join(" ");
    #[cfg(test)]
    super::builtins::PRINTED.with(|p| p.borrow_mut().push(line.clone()));
    eprintln!("{line}");
    Ok(set)
}
