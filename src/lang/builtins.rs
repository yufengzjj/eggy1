//! The built-in functions of the pipeline language: their signatures, declared by the
//! `extern` items of the sources the language and the host register, each in the module of its
//! source (`docs/lang-lib/builtins.md`), which elaboration reads calls by and the
//! checks read the attributes of; the dispatch table `BUILTINS`, which pairs each with its
//! implementation; and the implementations that do not depend on the simplification: the
//! combinators, the operators, `print` and `assert`.

use super::ast::{Fun, Holds, Pipe, Slot};
use super::eval::{Env, In, Steps, Value, apply_arg, distinct};
use super::error::Error;
use super::host;
use super::types::{Kind, Param, Rep, Sig, Ty};
use super::vars::INF;
use std::sync::{Arc, LazyLock};

/// The declarations of the module `module` in its source `text`, in order: the items
/// `(extern [@ATTR ...] (NAME PARAM:TYPE ... INPUT:TYPE) RESULT)`, each after a comment line
/// that describes it; the other items are read with the module's definitions.
pub fn parse(text: &str, module: &str) -> Result<Vec<Sig>, String> {
    let mut out: Vec<Sig> = Vec::new();
    let mut doc: Option<&str> = None;
    let mut decl = String::new();
    let mut decl_doc = None;
    let (mut open, mut depth, mut is_extern) = (None, 0, false);
    for (n, line) in text.lines().enumerate() {
        let at = |e: String| format!("line {}: {e}", n + 1);
        let code = super::lexer::code_part(line).trim();
        if open.is_some() {
            if is_extern {
                decl += " ";
                decl += code;
            }
        } else if code.is_empty() {
            doc = line.trim().strip_prefix('#').map(str::trim);
            continue;
        } else {
            open = Some(n);
            is_extern = code.starts_with("(extern");
            decl_doc = doc.take();
            if is_extern {
                decl = code.to_string();
            }
        }
        depth += super::lexer::depth_of(code);
        if depth > 0 {
            continue;
        }
        (open, depth) = (None, 0);
        if !is_extern {
            continue;
        }
        let text = std::mem::take(&mut decl);
        let mut sig = one(&text).map_err(at)?;
        sig.module = module.to_string();
        sig.doc = decl_doc.take().filter(|d| !d.is_empty()).map(str::to_string).ok_or_else(|| at(format!("{} has no description: write one comment line right before it", sig.name)))?;
        if out.iter().any(|s| s.name == sig.name) {
            return Err(at(format!("{} is declared twice", sig.name)));
        }
        out.push(sig);
    }
    if let Some(start) = open {
        let decl: Vec<&str> = text.lines().skip(start).map(|l| super::lexer::code_part(l).trim()).collect();
        return Err(format!("unclosed declaration: {}", decl.join(" ")));
    }
    Ok(out)
}

/// `text` with each tuple type `(A, B)` written `{A,B}`, one word for the split into tokens.
fn tuple_words(text: &str) -> String {
    let cs: Vec<char> = text.chars().collect();
    let mut out = String::new();
    let mut i = 0;
    while i < cs.len() {
        let close = (cs[i] == '(')
            .then(|| {
                let mut depth = 0;
                (i..cs.len()).find(|&j| {
                    depth += i32::from(cs[j] == '(') - i32::from(cs[j] == ')');
                    depth == 0
                })
            })
            .flatten();
        let top_comma = |j: usize| {
            let mut depth = 0;
            cs[i..j].iter().any(|c| {
                depth += i32::from(*c == '(') - i32::from(*c == ')');
                depth == 1 && *c == ','
            })
        };
        match close {
            Some(j) if top_comma(j) => {
                out.extend(cs[i..=j].iter().filter(|c| !c.is_whitespace()).map(|c| match c {
                    '(' => '{',
                    ')' => '}',
                    c => *c,
                }));
                i = j + 1;
            }
            _ => {
                out.push(cs[i]);
                i += 1;
            }
        }
    }
    out
}

/// A type word of `tuple_words` read back.
fn unword(w: &str) -> String {
    w.replace('{', "(").replace('}', ")")
}

fn one(text: &str) -> Result<Sig, String> {
    let words = tuple_words(text);
    let text = words.as_str();
    let toks: Vec<&str> = text.split_inclusive(['(', ')']).flat_map(|s| {
        let (word, paren) = s.split_at(s.len() - usize::from(s.ends_with(['(', ')'])));
        word.split_whitespace().chain((!paren.is_empty()).then_some(paren))
    }).collect();
    let bad = || format!("expected (extern [@ATTR ...] (NAME PARAM:TYPE ... INPUT:TYPE) RESULT): {text}");
    let [open, kw, rest @ ..] = toks.as_slice() else { return Err(bad()) };
    if (*open, *kw) != ("(", "extern") {
        return Err(bad());
    }
    let mut rest = rest.iter().copied().peekable();
    let mut timed = false;
    while let Some(a) = rest.next_if(|t| t.starts_with('@')) {
        match a {
            "@timed" => timed = true,
            _ => return Err(format!("unknown attribute {a}; known: @timed")),
        }
    }
    if rest.next() != Some("(") {
        return Err(bad());
    }
    let name = rest.next().filter(|n| *n != ")").ok_or_else(bad)?.to_string();
    let mut params = Vec::new();
    loop {
        match rest.next() {
            Some(")") => break,
            Some(p) => params.push(param(&unword(p)).map_err(|e| format!("{name}: {e}"))?),
            None => return Err(bad()),
        }
    }
    let result = match rest.next().ok_or_else(|| format!("{name}: expected a result type"))? {
        ")" => None,
        r => {
            let r = Ty::parse(&unword(r)).map_err(|e| format!("{name}: {e}"))?;
            if rest.next() != Some(")") {
                return Err(bad());
            }
            Some(r)
        }
    };
    if rest.next().is_some() {
        return Err(bad());
    }
    let Some(result) = result else {
        if params.iter().any(|p| matches!(p.ty, Ty::Term(_) | Ty::MaybeTerm(_) | Ty::List(_))) {
            return Err(format!("{name}: a function without a result has no input"));
        }
        return Ok(Sig { name, params, input: None, result: Ty::Nothing, timed, doc: String::new(), module: String::new() });
    };
    if OPERATORS.contains(&name.as_str()) {
        return operator(name, params, result, timed);
    }
    if params.is_empty() && matches!(result, Ty::List(_) | Ty::Num) {
        return Ok(Sig { name, params, input: None, result, timed, doc: String::new(), module: String::new() });
    }
    let input = params.pop().ok_or_else(|| format!("{name}: the last parameter is the input, term or [term]"))?;
    if input.rep != Rep::One || !matches!(input.ty, Ty::Term(_) | Ty::List(_)) && !(input.ty == Ty::MAYBE_TERM && matches!(result, Ty::Num | Ty::Text)) && !(input.ty == Ty::Text && result == Ty::LIST) {
        return Err(format!("{name}: the input {input} must be term or [term], term? for a function that gives a number or a text, or text for one that gives a list"));
    }
    if !matches!(result, Ty::Num | Ty::Term(_) | Ty::MaybeTerm(_) | Ty::List(_) | Ty::Text | Ty::Tuple(_)) {
        return Err(format!("{name}: a function gives num, term, term?, [term], text or a tuple"));
    }
    if Kind::of(&input.ty, &result).is_none() {
        return Err(format!("{name}: no calling kind takes {} to {}", input.ty, result));
    }
    for (i, p) in params.iter().enumerate() {
        match &p.ty {
            Ty::MaybeTerm(_) if result == Ty::Num => {}
            Ty::Term(_) | Ty::MaybeTerm(_) => return Err(format!("{name}: {p}: only the input is a term, or a term? parameter of a function that gives a number")),
            t @ Ty::Fn(..) if !t.is_function() => return Err(format!("{name}: {p}: a function takes numbers, terms, lists, texts, tuples and functions, and gives one of those or term?")),
            Ty::Any if p.rep != Rep::Many || i + 1 != params.len() => return Err(format!("{name}: {p}: any is only for a last parameter any...")),
            t if p.rep == Rep::Many && !t.is_pipe() && *t != Ty::Any => return Err(format!("{name}: {p}: only [term]->[term] and any take ...")),
            _ => {}
        }
    }
    Ok(Sig { name, params, input: Some(input), result, timed, doc: String::new(), module: String::new() })
}

/// The operators of the language, as the reader reads them.
pub const OPERATORS: [&str; 13] = ["+", "-", "*", "/", "<", "<=", ">", ">=", "==", "!=", "&&", "||", "!"];

/// The declaration of an operator: numbers to a number, no input and no attribute; only the
/// last operand may be `[term]->num...`, a function of the operator's own input that it
/// calls while the result is still open (`&&`, `||`).
fn operator(name: String, params: Vec<Param>, result: Ty, attrs: bool) -> Result<Sig, String> {
    let lazy = |p: &Param| p.rep == Rep::Many && p.ty == Ty::Fn(Box::new(Ty::LIST), Box::new(Ty::Num));
    let n = params.len();
    let operand = |(i, p): (usize, &Param)| p.ty == Ty::Num && p.rep == Rep::One || i + 1 == n && lazy(p);
    if attrs || result != Ty::Num || params.is_empty() || !params.iter().enumerate().all(operand) {
        return Err(format!("{name}: an operator takes numbers to num, without attributes; only its last operand may be [term]->num..."));
    }
    Ok(Sig { name, params, input: None, result, timed: false, doc: String::new(), module: String::new() })
}

pub(crate) fn param(p: &str) -> Result<Param, String> {
    let (name, ty) = p.split_once(':').ok_or_else(|| format!("expected NAME:TYPE, found {p}"))?;
    let (ty, rep) = match ty.strip_suffix("...") {
        Some(t) => (t, Rep::Many),
        None => (ty, Rep::One),
    };
    let ty = Ty::parse(ty).map_err(|e| format!("{e}, in {p}"))?;
    Ok(Param { name: name.to_string(), ty, rep })
}

/// Every declaration, in the order of the sources, and the position of each by its full name,
/// and by its name where no other module declares it.
static TABLE: LazyLock<(Vec<Sig>, super::host::FastMap<String, usize>)> = LazyLock::new(|| {
    let mut sigs = Vec::new();
    for (module, text) in super::source::CORE_SOURCES.iter().chain(super::host::SOURCES.iter()) {
        sigs.extend(parse(text, module).unwrap_or_else(|e| panic!("the source of {module}: {e}")));
    }
    let mut index: super::host::FastMap<String, usize> = sigs.iter().enumerate().map(|(i, s): (usize, &Sig)| (s.full(), i)).collect();
    let mut count: super::host::FastMap<&str, usize> = Default::default();
    sigs.iter().for_each(|s| *count.entry(s.name.as_str()).or_default() += 1);
    for (i, s) in sigs.iter().enumerate() {
        if count[s.name.as_str()] == 1 {
            index.insert(s.name.clone(), i);
        }
    }
    (sigs, index)
});

/// The modules that declare a built-in function `n`, operators aside.
pub fn modules_of(n: &str) -> &'static [&'static str] {
    static MODULES: LazyLock<super::host::FastMap<&'static str, Vec<&'static str>>> = LazyLock::new(|| {
        let mut m: super::host::FastMap<&'static str, Vec<&'static str>> = Default::default();
        all().iter().filter(|s| !s.is_op()).for_each(|s| m.entry(s.name.as_str()).or_default().push(s.module.as_str()));
        m
    });
    MODULES.get(n).map_or(&[], Vec::as_slice)
}

/// Every built-in function, in the order of the sources.
pub fn all() -> &'static [Sig] {
    &TABLE.0
}

/// The built-in function of the full name `name`, or of the name where only one module
/// declares it.
pub fn get(name: &str) -> Option<&'static Sig> {
    TABLE.1.get(name).map(|i| &TABLE.0[*i])
}

/// The position of the built-in function `name` (`get`) in `all`.
pub fn index(name: &str) -> Option<usize> {
    TABLE.1.get(name).copied()
}

/// The names of the functions a step can call, for error messages.
pub fn step_names() -> impl Iterator<Item = &'static str> {
    all().iter().filter(|s| !s.is_number()).map(|s| s.name.as_str())
}

/// The names of the functions an expression can call, for error messages.
pub fn number_names() -> impl Iterator<Item = &'static str> {
    all().iter().filter(|s| s.is_number() && !s.is_op()).map(|s| s.name.as_str())
}

/// A call of `s` with placeholder arguments: `1`, `x`, `id`.
#[cfg(test)]
pub(crate) fn sample(s: &Sig) -> String {
    match s.name.as_str() {
        "!" => return "!1".into(),
        _ if s.kind() == Kind::FromText => return format!("({} \"x\")", s.name),
        op if s.is_op() => return format!("(1 {op} 1)"),
        _ => {}
    }
    let args: Vec<&str> = s
        .params
        .iter()
        .map(|p| match &p.ty {
            t if t.is_expr() => "1",
            t if t.is_pipe() => "id",
            Ty::Text => "\"m\"",
            Ty::Any => "1",
            Ty::MaybeTerm(_) => "(main x)",
            _ => "x",
        })
        .collect();
    let name = super::names::shown(&s.module, &s.name);
    if args.is_empty() { name } else { format!("({name} {})", args.join(" ")) }
}

/// How a built-in function runs: the shape of its Rust code, which `apply` feeds as the
/// function's calling kind says.
#[derive(Clone)]
pub(crate) enum Impl {
    /// Declared but not implemented, which parsing a call reports.
    Missing,
    /// `[term] -> [term]`, with the call's arguments: the input as a list, the result made one.
    List(ListFn),
    /// `term -> term` and `term -> term?`: on an element, or on each element of a list, `None`
    /// keeping it (`Kind::Each`) or dropping it (`Kind::Alt`).
    Each(EachFn),
    /// `term -> [term]`: on each element, the result lists joined.
    Join(JoinFn),
    /// A number, a text or a tuple, with the call's arguments, on the input given; a term
    /// input must not be empty.
    Value(ValueFn),
    /// An operator; its applications hold it (`Fun::Op`) and `Env::value` evaluates them inline.
    Operator(Operator),
}

pub(crate) type ListFn = Arc<dyn Fn(&[Pipe], Value, &Env) -> Steps + Send + Sync>;
pub(crate) type EachFn = Arc<dyn Fn(&[Pipe], &Value, &Env) -> Result<Option<Value>, Error> + Send + Sync>;
pub(crate) type JoinFn = Arc<dyn Fn(&[Pipe], &Value, &Env) -> Result<Vec<Value>, Error> + Send + Sync>;
pub(crate) type ValueFn = Arc<dyn Fn(&[Pipe], In<'_>, &Env) -> Result<Value, Error> + Send + Sync>;

impl Impl {
    pub(crate) fn list(f: impl Fn(&[Pipe], Value, &Env) -> Steps + Send + Sync + 'static) -> Impl {
        Impl::List(Arc::new(f))
    }

    pub(crate) fn each(f: impl Fn(&[Pipe], &Value, &Env) -> Result<Option<Value>, Error> + Send + Sync + 'static) -> Impl {
        Impl::Each(Arc::new(f))
    }

    pub(crate) fn join(f: impl Fn(&[Pipe], &Value, &Env) -> Result<Vec<Value>, Error> + Send + Sync + 'static) -> Impl {
        Impl::Join(Arc::new(f))
    }

    pub(crate) fn value(f: impl Fn(&[Pipe], In<'_>, &Env) -> Result<Value, Error> + Send + Sync + 'static) -> Impl {
        Impl::Value(Arc::new(f))
    }

    pub(crate) fn num(f: impl Fn(&[Pipe], &Value, &Env) -> u64 + Send + Sync + 'static) -> Impl {
        Impl::value(move |a, i, env| Ok(Value::Num(f(a, i.get(), env))))
    }
}

/// The operators: `+ - * /` (`arith`), the comparisons, `!`, and `&&`, `||`, which
/// evaluate their operands in turn only until one decides the result.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Operator {
    Arith(char),
    Cmp(Cmp),
    Not,
    And,
    Or,
}

/// A built-in function: its declaration and how it runs.
pub struct Builtin {
    pub name: &'static str,
    pub module: &'static str,
    pub sig: &'static Sig,
    /// Its position in `BUILTINS`, for tables a library keeps beside it.
    pub id: usize,
    pub(crate) imp: Impl,
    /// `sig.timed`, read for every step run.
    pub(crate) timed: bool,
    /// Whether a `None` of `Impl::Each` drops the element (`Kind::Alt`).
    pub(crate) drops: bool,
    /// For a function that gives a number (not an operator), its parameter count: an argument
    /// past them is the input written (`(minimal g)`, `(size (main r))`).
    input_at: Option<usize>,
}

impl Builtin {
    /// The name as the parse under way writes it (`names::shown`).
    pub fn shown(&self) -> String {
        super::names::shown(self.module, self.name)
    }

    /// The position of the input written in the arguments `args` of a function that gives a
    /// number; `None` where it takes the input of the step.
    pub fn input_at(&self, args: &[Pipe]) -> Option<usize> {
        self.input_at.filter(|n| args.len() > *n)
    }
}

impl PartialEq for Builtin {
    fn eq(&self, o: &Builtin) -> bool {
        std::ptr::eq(self, o)
    }
}

impl std::fmt::Debug for Builtin {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str(self.name)
    }
}

/// Every built-in function, in the order of the sources, with its implementation.
pub static BUILTINS: LazyLock<Vec<Builtin>> = LazyLock::new(|| {
    let imp = |sig: &'static Sig| implementation(sig).unwrap_or(Impl::Missing);
    let builtin = |(id, sig): (usize, &'static Sig)| Builtin {
        name: sig.name.as_str(),
        module: sig.module.as_str(),
        sig,
        id,
        imp: imp(sig),
        timed: sig.timed,
        drops: sig.input.is_some() && sig.kind() == Kind::Alt,
        input_at: ((sig.is_number() || sig.is_text()) && !sig.is_op()).then_some(sig.params.len()),
    };
    all().iter().enumerate().map(builtin).collect()
});

/// The built-in function `name` (`get`).
pub fn builtin(name: &str) -> Option<&'static Builtin> {
    index(name).map(|i| &BUILTINS[i])
}

/// The Rust code of the built-in function `sig`: the language's own by its full name, or what
/// the host implements (`builtin_passes::implementation`) by its name.
fn implementation(sig: &'static Sig) -> Option<Impl> {
    let full = sig.full();
    match OWN.iter().find(|(n, _)| *n == full) {
        Some((_, imp)) => Some(imp.clone()),
        None => host::implementation(sig),
    }
}

/// The built-in functions the language implements, by full name.
pub(crate) static OWN: LazyLock<Vec<(&str, Impl)>> = LazyLock::new(|| {
    let op = Impl::Operator;
    vec![
        ("pipe.union", Impl::list(union)),
        ("pipe.first", Impl::list(first)),
        ("pipe.if", Impl::list(|a, set, env| apply_arg(if env.holds(&a[0], &set) { &a[1] } else { &a[2] }, set, env))),
        ("pipe.id", Impl::list(|_, set, _| Ok(set))),
        ("list.filter", Impl::list(|a, set, env| Ok(Value::List(set.into_elems().into_iter().filter(|x| env.holds(&a[0], x)).collect())))),
        ("list.empty", Impl::list(|_, _, _| Ok(Value::List(Vec::new())))),
        ("list.distinct", Impl::list(|_, set, _| Ok(Value::List(distinct(set.into_elems()))))),
        ("list.any", Impl::num(|a, set, env| set.elems().iter().any(|x| env.holds(&a[0], x)) as u64)),
        ("list.all", Impl::num(|a, set, env| (!set.elems().is_empty() && set.elems().iter().all(|x| env.holds(&a[0], x))) as u64)),
        ("list.index", Impl::value(|a, set, env| {
            let i = env.value(&a[0], set.get());
            Ok(usize::try_from(i).ok().filter(|_| i != INF).and_then(|i| set.get().elems().get(i).cloned()).unwrap_or(Value::None))
        })),
        ("time.clock", Impl::num(|_, _, _| super::vars::epoch_ns() / 1_000_000)),
        ("io.assert", Impl::list(assert)),
        ("io.print", Impl::list(print)),
        ("num.+", op(Operator::Arith('+'))),
        ("num.-", op(Operator::Arith('-'))),
        ("num.*", op(Operator::Arith('*'))),
        ("num./", op(Operator::Arith('/'))),
        ("num.<", op(Operator::Cmp(Cmp::Lt))),
        ("num.<=", op(Operator::Cmp(Cmp::Le))),
        ("num.>", op(Operator::Cmp(Cmp::Gt))),
        ("num.>=", op(Operator::Cmp(Cmp::Ge))),
        ("num.==", op(Operator::Cmp(Cmp::Eq))),
        ("num.!=", op(Operator::Cmp(Cmp::Ne))),
        ("num.&&", op(Operator::And)),
        ("num.||", op(Operator::Or)),
        ("num.!", op(Operator::Not)),
    ]
});

/// The name argument `p`.
pub(crate) fn name(p: &Pipe) -> &str {
    match p {
        Pipe::Name(n) => n,
        p => unreachable!("{p:?} is not a name"),
    }
}

/// The step a built-in function `name` called without arguments is.
pub fn resolve(name: &str) -> Option<Pipe> {
    let b = builtin(name).filter(|b| !matches!(b.imp, Impl::Missing) && !b.sig.is_number() && !b.sig.required())?;
    Some(Pipe::App(Fun::Builtin(b), Vec::new().into()))
}

/// `a op b` for `+ - * /`, `inf` as +∞: `+` and `*` give `inf` on overflow or an `inf`
/// operand, `-` stops at 0 (`n - inf` is 0), `/` gives `inf` for a 0 divisor and 0 for an
/// `inf` one.
pub fn arith(op: char, a: u64, b: u64) -> u64 {
    match op {
        '+' if a != INF && b != INF => a.checked_add(b).unwrap_or(INF),
        '*' if a != INF && b != INF => a.checked_mul(b).unwrap_or(INF),
        '+' | '*' => INF,
        '-' if b == INF => 0,
        '-' if a == INF => INF,
        '-' => a.saturating_sub(b),
        _ if b == 0 => INF,
        _ if b == INF => 0,
        _ if a == INF => INF,
        _ => a / b,
    }
}

/// A comparison operator.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Cmp {
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
}

impl Cmp {
    pub const ALL: [(Cmp, &'static str); 6] = [(Cmp::Lt, "<"), (Cmp::Le, "<="), (Cmp::Gt, ">"), (Cmp::Ge, ">="), (Cmp::Eq, "=="), (Cmp::Ne, "!=")];

    pub fn symbol(self) -> &'static str {
        Cmp::ALL.iter().find(|(c, _)| *c == self).unwrap().1
    }

    pub fn holds(self, a: u64, b: u64) -> bool {
        match self {
            Cmp::Lt => a < b,
            Cmp::Le => a <= b,
            Cmp::Gt => a > b,
            Cmp::Ge => a >= b,
            Cmp::Eq => a == b,
            Cmp::Ne => a != b,
        }
    }
}

fn union(ps: &[Pipe], set: Value, env: &Env) -> Steps {
    let mut out = Vec::new();
    for p in ps {
        out.extend(apply_arg(p, set.clone(), env)?.into_elems());
    }
    Ok(Value::List(out))
}

fn first(ps: &[Pipe], set: Value, env: &Env) -> Steps {
    for p in ps {
        let out = apply_arg(p, set.clone(), env)?;
        let (o, s) = (out.elems(), set.elems());
        if !o.is_empty() && (o.len() != s.len() || o.iter().zip(s).any(|(a, b)| !a.same(b))) {
            return Ok(out);
        }
    }
    Ok(set)
}

fn assert(args: &[Pipe], set: Value, env: &Env) -> Steps {
    if env.value(&args[0], &set) != 0 {
        return Ok(set);
    }
    Err(Error(env.text_of(&args[1], &set)?))
}

fn print(args: &[Pipe], set: Value, env: &Env) -> Steps {
    let show = |a: &Pipe| -> Result<String, Error> {
        Ok(match a {
            Pipe::Text(t) => t.clone(),
            Pipe::Var(Slot::Param(i, _)) if env.lex.borrow().frame.as_ref().is_some_and(|f| matches!(f.values.get(*i), Some(Value::Text(_)))) => env.text_of(a, &set)?,
            a if super::ast::gives_text(a) => env.text_of(a, &set)?,
            Pipe::Var(Slot::Local(n, Holds::Fn(t))) => format!("{n}:{t}"),
            Pipe::FnValue(f) => match &**f {
                Pipe::App(Fun::Def(c), _) => super::defs::sig_of(&c.def).to_string(),
                Pipe::App(Fun::Builtin(b), _) => b.sig.to_string(),
                f => unreachable!("a function value is a def or a built-in: {f:?}"),
            },
            Pipe::Var(Slot::Local(g, Holds::List)) => shown(&env.reg(g), None),
            a if let Some(t) = super::elab::gives_fn(a) => t.to_string(),
            a if matches!(a, Pipe::Index(..)) || super::ast::gives_tuple(a) => shown(&env.tuple_value(a, &set)?, super::ast::value_ty(a).as_ref()),
            s if s.picks() || super::flow::is_list_step(s) => shown(&apply_arg(s, set.clone(), env)?, None),
            e => match env.value(e, &set) {
                INF => "inf".into(),
                v => v.to_string(),
            },
        })
    };
    let shown = args.iter().map(show).collect::<Result<Vec<_>, _>>()?;
    super::eval::failed().map_or(Ok(()), Err)?;
    let line = shown.join(" ");
    #[cfg(test)]
    PRINTED.with(|p| p.borrow_mut().push(line.clone()));
    eprintln!("{line}");
    Ok(set)
}

/// The value `v` of type `ty` as `print` writes it: a list as `[a, b, ...]`, an element as its
/// type shows it, none as `none`, a function by its type, a tuple as `(a, b, ...)`.
fn shown(v: &Value, ty: Option<&Ty>) -> String {
    match v {
        Value::Num(INF) => "inf".into(),
        Value::Num(n) => n.to_string(),
        Value::List(g) => format!("[{}]", g.iter().map(|x| shown(x, None)).collect::<Vec<_>>().join(", ")),
        Value::Foreign(o) => o.show(),
        Value::None => "none".into(),
        Value::Text(t) => t.clone(),
        Value::Fn(_) => ty.map_or_else(|| "function".into(), Ty::to_string),
        Value::Tuple(vs) => {
            let ts = ty.and_then(Ty::positions);
            format!("({})", vs.iter().enumerate().map(|(i, v)| shown(v, ts.and_then(|ts| ts.get(i)))).collect::<Vec<_>>().join(", "))
        }
    }
}

#[cfg(test)]
thread_local! {
    /// The lines `print` wrote on this thread.
    pub(crate) static PRINTED: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
}
