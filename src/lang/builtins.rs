//! The built-in functions of the pipeline language: their signatures, declared by the
//! `extern` items of the sources the language and the host register, each in the module of its
//! source (`docs/lang-lib/builtins.md`), which elaboration reads calls by and the
//! checks read the attributes of; the dispatch table `BUILTINS`, which pairs each with its
//! implementation; and the implementations that do not depend on the simplification: the
//! combinators, the operators, `print` and `assert`.

use super::ast::{Fun, Holds, Pipe, Slot};
use super::eval::{Env, Steps, Value, dedup, go};
use super::host::{self, Cand, Ctx, Error, Fns, Term, count_won, stats};
use super::types::{Kind, Param, Rep, Sig, Ty};
use super::vars::INF;
use std::sync::LazyLock;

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

/// `text` with each tuple type `(A, B)` written `[A,B]`, one word for the split into tokens.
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
                    '(' => '[',
                    ')' => ']',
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
    w.replace('[', "(").replace(']', ")")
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
        if params.iter().any(|p| matches!(p.ty, Ty::Term | Ty::MaybeTerm | Ty::Group)) {
            return Err(format!("{name}: a function without a result has no input"));
        }
        return Ok(Sig { name, params, input: None, result: Ty::Nothing, timed, doc: String::new(), module: String::new() });
    };
    if OPERATORS.contains(&name.as_str()) {
        return operator(name, params, result, timed);
    }
    if params.is_empty() && matches!(result, Ty::Group | Ty::Num) {
        return Ok(Sig { name, params, input: None, result, timed, doc: String::new(), module: String::new() });
    }
    let input = params.pop().ok_or_else(|| format!("{name}: the last parameter is the input, term or group"))?;
    if input.rep != Rep::One || !matches!(input.ty, Ty::Term | Ty::Group) && !(input.ty == Ty::MaybeTerm && matches!(result, Ty::Num | Ty::Text)) && !(input.ty == Ty::Text && result == Ty::Group) {
        return Err(format!("{name}: the input {input} must be term or group, term? for a function that gives a number or a text, or text for one that gives a group"));
    }
    if !matches!(result, Ty::Num | Ty::Term | Ty::MaybeTerm | Ty::Group | Ty::Text | Ty::Tuple(_)) {
        return Err(format!("{name}: a function gives num, term, term?, group, text or a tuple"));
    }
    if Kind::of(&input.ty, &result).is_none() {
        return Err(format!("{name}: no calling kind takes {} to {}", input.ty, result));
    }
    for (i, p) in params.iter().enumerate() {
        match &p.ty {
            Ty::MaybeTerm if result == Ty::Num => {}
            Ty::Term | Ty::MaybeTerm => return Err(format!("{name}: {p}: only the input is a term, or a term? parameter of a function that gives a number")),
            t @ Ty::Fn(..) if !t.is_function() => return Err(format!("{name}: {p}: a function takes numbers, terms, groups, texts, tuples and functions, and gives one of those or term?")),
            Ty::Any if p.rep != Rep::Many || i + 1 != params.len() => return Err(format!("{name}: {p}: any is only for a last parameter any...")),
            t if p.rep == Rep::Many && !t.is_pipe() && *t != Ty::Any => return Err(format!("{name}: {p}: only group->group and any take ...")),
            _ => {}
        }
    }
    Ok(Sig { name, params, input: Some(input), result, timed, doc: String::new(), module: String::new() })
}

/// The operators of the language, as the reader reads them.
pub const OPERATORS: [&str; 13] = ["+", "-", "*", "/", "<", "<=", ">", ">=", "==", "!=", "&&", "||", "!"];

/// The declaration of an operator: numbers to a number, no input and no attribute; only the
/// last operand may be `group->num...`, a function of the operator's own input that it
/// calls while the result is still open (`&&`, `||`).
fn operator(name: String, params: Vec<Param>, result: Ty, attrs: bool) -> Result<Sig, String> {
    let lazy = |p: &Param| p.rep == Rep::Many && p.ty == Ty::Fn(Box::new(Ty::Group), Box::new(Ty::Num));
    let n = params.len();
    let operand = |(i, p): (usize, &Param)| p.ty == Ty::Num && p.rep == Rep::One || i + 1 == n && lazy(p);
    if attrs || result != Ty::Num || params.is_empty() || !params.iter().enumerate().all(operand) {
        return Err(format!("{name}: an operator takes numbers to num, without attributes; only its last operand may be group->num..."));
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
            Ty::MaybeTerm => "(main x)",
            _ => "x",
        })
        .collect();
    let name = super::names::shown(&s.module, &s.name);
    if args.is_empty() { name } else { format!("({name} {})", args.join(" ")) }
}

/// How a built-in function runs: the conversion `apply` or `Env::value` makes of the input
/// for its calling kind, and the Rust code it calls.
#[derive(Clone, Copy)]
pub(crate) enum Impl {
    /// Declared but not implemented, which parsing a call reports.
    Missing,
    /// `group -> group`, with the call's arguments.
    Group(fn(&[Pipe], Vec<Cand>, &Env) -> Steps),
    /// `term -> group`, with the call's arguments: on each element, the result groups joined; a
    /// term given back keeps the origin it came with.
    Join(fn(&[Pipe], &Cand, &Env) -> Steps),
    /// `term -> term` over the tree, with the call's function arguments: on each candidate, an
    /// unchanged result keeping it.
    Each(fn(&Term, &Ctx, &Fns<'_>) -> Option<Term>),
    /// `term -> term?`: on each candidate, no result dropping it; the `State::used` bit its
    /// form sets (`linear_mba::ALTERNATIVES`).
    Alt(fn(&Term, &Ctx, &Fns<'_>) -> Option<Term>, u8),
    /// A polish pass (`term -> term`), as `Each`.
    Polish(fn(&Term, &Ctx, &Fns<'_>) -> Term),
    /// `term -> term` over candidates, with the call's arguments: on each, `None` keeping it; a
    /// term given back keeps the origin it came with.
    EachCand(fn(&[Pipe], &Cand, &Env) -> Option<Cand>),
    /// A number function with arguments, on the list whole.
    Num(fn(&[Pipe], &[Cand], &Env) -> u64),
    /// `term -> num` without arguments: on the one term it is given, 0 for none.
    TermNum(fn(&Cand, &Env) -> u64),
    /// `group -> num` without arguments: on the list whole, 0 for no candidates.
    GroupNum(fn(&[Cand], &Env) -> u64),
    /// `text -> group`: the candidates read from the text.
    FromText(fn(&str, &Env) -> Steps),
    /// `term -> text`: on the one term it is given, the empty text for none.
    TermText(fn(&Cand, &Env) -> String),
    /// `group -> (A, B, ...)`, with the call's arguments.
    Tuple(fn(&[Pipe], Vec<Cand>, &Env) -> Result<super::eval::Value, super::host::Error>),
    /// An operator; its applications hold it (`Fun::Op`) and `Env::value` evaluates them inline.
    Operator(Operator),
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
    pub(crate) imp: Impl,
    /// `sig.timed`, read for every step run.
    pub(crate) timed: bool,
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
pub static BUILTINS: std::sync::LazyLock<Vec<Builtin>> = std::sync::LazyLock::new(|| {
    let imp = |sig: &Sig| implementation(sig).unwrap_or(Impl::Missing);
    super::builtins::all().iter().map(|sig| Builtin { name: sig.name.as_str(), module: sig.module.as_str(), sig, imp: imp(sig), timed: sig.timed, input_at: ((sig.is_number() || sig.is_text()) && !sig.is_op()).then_some(sig.params.len()) }).collect()
});

/// The built-in function `name` (`get`).
pub fn builtin(name: &str) -> Option<&'static Builtin> {
    super::builtins::index(name).map(|i| &BUILTINS[i])
}

/// The Rust code of the built-in function `sig`: `IMPLS` by its full name, or what the host
/// implements (`builtin_passes::implementation`) by its name.
fn implementation(sig: &Sig) -> Option<Impl> {
    let full = sig.full();
    if let Some((_, imp)) = IMPLS.iter().find(|(n, _)| *n == full) {
        return Some(*imp);
    }
    host::implementation(&sig.name)
}

/// The built-in functions the language implements, by full name.
pub(crate) const IMPLS: &[(&str, Impl)] = &[
    ("pipe.union", Impl::Group(union)),
    ("pipe.first", Impl::Group(first)),
    ("pipe.if", Impl::Group(|a, set, env| go(if env.holds(&a[0], &set) { &a[1] } else { &a[2] }, set, env))),
    ("pipe.id", Impl::Group(|_, set, _| Ok(set))),
    ("mba.best", Impl::Group(best)),
    ("mba.retry", Impl::Group(retry)),
    ("term.same", Impl::Num(|a, set, env| set.first().zip(env.group_of(&a[0], set).first()).is_some_and(|(m, c)| c.same(m)) as u64)),
    ("group.filter", Impl::Group(|a, set, env| Ok(set.into_iter().filter(|x| env.holds(&a[0], std::slice::from_ref(x))).collect()))),
    ("group.empty", Impl::Group(|_, _, _| Ok(Vec::new()))),
    ("group.any", Impl::Num(|a, set, env| set.iter().any(|x| env.holds(&a[0], std::slice::from_ref(x))) as u64)),
    ("group.all", Impl::Num(|a, set, env| (!set.is_empty() && set.iter().all(|x| env.holds(&a[0], std::slice::from_ref(x)))) as u64)),
    ("group.index", Impl::Group(|a, set, env| {
        let i = env.value(&a[0], &set);
        Ok(usize::try_from(i).ok().filter(|_| i != INF).and_then(|i| set.into_iter().nth(i)).into_iter().collect())
    })),
    ("time.clock", Impl::Num(|_, _, _| super::vars::epoch_ns() / 1_000_000)),
    ("io.assert", Impl::Group(assert)),
    ("io.print", Impl::Group(print)),
    ("num.+", Impl::Operator(Operator::Arith('+'))),
    ("num.-", Impl::Operator(Operator::Arith('-'))),
    ("num.*", Impl::Operator(Operator::Arith('*'))),
    ("num./", Impl::Operator(Operator::Arith('/'))),
    ("num.<", Impl::Operator(Operator::Cmp(Cmp::Lt))),
    ("num.<=", Impl::Operator(Operator::Cmp(Cmp::Le))),
    ("num.>", Impl::Operator(Operator::Cmp(Cmp::Gt))),
    ("num.>=", Impl::Operator(Operator::Cmp(Cmp::Ge))),
    ("num.==", Impl::Operator(Operator::Cmp(Cmp::Eq))),
    ("num.!=", Impl::Operator(Operator::Cmp(Cmp::Ne))),
    ("num.&&", Impl::Operator(Operator::And)),
    ("num.||", Impl::Operator(Operator::Or)),
    ("num.!", Impl::Operator(Operator::Not)),
];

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

fn union(ps: &[Pipe], set: Vec<Cand>, env: &Env) -> Steps {
    let mut out = Vec::new();
    for p in ps {
        out.extend(go(p, set.clone(), env)?);
    }
    Ok(dedup(out))
}

fn best(args: &[Pipe], set: Vec<Cand>, env: &Env) -> Steps {
    let (k, ps) = args.split_first().unwrap();
    let mut out = Vec::new();
    for p in ps {
        out.extend(go(p, set.clone(), env)?);
    }
    if stats::on() {
        count_won(&out, &set, env);
    }
    let mut out = dedup(out);
    out.sort_by_cached_key(|c| c.size());
    out.truncate(env.times(k, &set).max(1));
    Ok(out)
}

pub(crate) fn first(ps: &[Pipe], set: Vec<Cand>, env: &Env) -> Steps {
    for p in ps {
        let out = go(p, set.clone(), env)?;
        if !out.is_empty() && (out.len() != set.len() || out.iter().zip(&set).any(|(a, b)| !a.same(b))) {
            return Ok(out);
        }
    }
    Ok(set)
}

fn retry(args: &[Pipe], set: Vec<Cand>, env: &Env) -> Steps {
    let [c, a, b] = args else { unreachable!() };
    let out = go(a, set.clone(), env)?;
    if !env.holds(c, &out) {
        return Ok(out);
    }
    let again = go(b, set, env)?;
    let take = match (again.first(), out.first()) {
        (Some(b), Some(a)) => b.size() <= a.size(),
        (b, _) => b.is_some(),
    };
    Ok(if take { again } else { out })
}

pub(crate) fn assert(args: &[Pipe], set: Vec<Cand>, env: &Env) -> Steps {
    if env.value(&args[0], &set) != 0 {
        return Ok(set);
    }
    let msg = env.text_of(&args[1], &set)?;
    env.ctx(|c| c.mark_cut());
    Err(Error::BackendError(msg))
}

fn print(args: &[Pipe], set: Vec<Cand>, env: &Env) -> Steps {
    let infix = |g: &[Cand]| g.iter().map(|c| env.infix(c)).collect::<Vec<_>>().join(", ");
    let show = |a: &Pipe| -> Result<String, super::host::Error> {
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
            Pipe::Var(Slot::Local(g, Holds::Group)) => infix(&env.reg(g)),
            a if let Some(t) = super::elab::gives_fn(a) => t.to_string(),
            a if matches!(a, Pipe::Index(..)) || super::ast::gives_tuple(a) => shown(&env.tuple_value(a, &set)?, super::ast::value_ty(a).as_ref(), env),
            s if super::flow::is_group_step(s) => infix(&super::eval::go(s, set.clone(), env)?),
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

/// The value `v` of type `ty` as `print` writes it: a group's elements in infix, a function by
/// its type, a tuple as `(a, b, ...)`.
fn shown(v: &Value, ty: Option<&Ty>, env: &Env) -> String {
    match v {
        Value::Num(INF) => "inf".into(),
        Value::Num(n) => n.to_string(),
        Value::Group(g) => g.iter().map(|c| env.infix(c)).collect::<Vec<_>>().join(", "),
        Value::Text(t) => t.clone(),
        Value::Fn(_) => ty.map_or_else(|| "function".into(), Ty::to_string),
        Value::Tuple(vs) => {
            let ts = ty.and_then(Ty::positions);
            format!("({})", vs.iter().enumerate().map(|(i, v)| shown(v, ts.and_then(|ts| ts.get(i)), env)).collect::<Vec<_>>().join(", "))
        }
    }
}

#[cfg(test)]
thread_local! {
    /// The lines `print` wrote on this thread.
    pub(crate) static PRINTED: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::linear_mba;
    use crate::lang::eval::timed;

    #[test]
    fn declarations() {
        let s = get("if").unwrap();
        assert_eq!(s.to_string(), "(if c:group->num a:group->group b:group->group g:group) group");
        assert_eq!(s.arity(), "4 arguments; | gives the last");
        assert_eq!(get("best").unwrap().arity(), "3 or more arguments; | gives the last");
        assert_eq!(get("retry").unwrap().arity(), "4 arguments; | gives the last");
        assert_eq!(get("id").unwrap().arity(), "1 argument; | gives the last");
        assert_eq!(get("print").unwrap().arity(), "1 or more arguments");
        assert_eq!(get("label").unwrap().decl(), "(extern (label r:group g:group) group)");
        assert_eq!(get("relate").unwrap().decl(), "(extern @timed (relate sub:group->group t:term) term)");
        assert_eq!(get("print").unwrap().to_string(), "(print x:any...)");
        assert_eq!(get("assert").unwrap().kind(), Kind::Effect);
        assert!(get("load").is_none() && get("main").is_none());
        assert_eq!(get("&&").unwrap().decl(), "(extern (&& a:num b:group->num...) num)");
        assert_eq!(get("!").unwrap().kind(), Kind::Op);
        assert_eq!(all().iter().filter(|s| s.is_op()).map(|s| s.name.as_str()).collect::<Vec<_>>(), OPERATORS);
        assert_eq!(get("simba").unwrap().kind(), Kind::Alt);
        assert_eq!(get("prepass").unwrap().kind(), Kind::Join);
        assert!(get("egglog").unwrap().required());
        assert!(all().iter().all(|s| !s.doc.is_empty()));
        let ok = "# The input.\n(extern (x g:group) group)\n\n# Two lines\n# The second describes it.\n(extern @timed (y n:text\n  t:term) term?)";
        let sigs = parse(ok, "").unwrap();
        assert_eq!(sigs[1].doc, "The second describes it.");
        assert_eq!(sigs[1].decl(), "(extern @timed (y n:text t:term) term?)");
        let tuples = parse("# A tuple.\n(extern (z lims:(num, (num, group->group)) g:group) (group, num))", "").unwrap();
        assert_eq!(tuples[0].decl(), "(extern (z lims:(num, (num, group->group)) g:group) (group, num))");
        assert_eq!(tuples[0].kind(), Kind::Tuple);
        for (bad, msg) in [
            ("# a\n(extern (x g:group) (group, term))", "a tuple holds"),
            ("(extern (x g:group) group)", "no description"),
            ("# a\n(extern (x g:group) group)\n# b\n(extern (x g:group) group)", "declared twice"),
            ("# a\n(extern (x g:group) term)", "no calling kind"),
            ("# a\n(extern (x n:num) num)", "must be term or group"),
            ("# a\n(extern (x t:term g:group) group)", "only the input"),
            ("# a\n(extern (x n:num... g:group) group)", "only group->group and any take"),
            ("# a\n(extern (x n:int g:group) group)", "unknown type int"),
            ("# a\n(extern @pure (x g:group) group)", "unknown attribute"),
            ("# a\n(extern @uncounted (x g:group) group)", "unknown attribute @uncounted"),
            ("# a\n(extern @switch (x g:group) group)", "unknown attribute @switch"),
            ("# a\n(extern (x g:group) group", "unclosed"),
            ("# a
(extern @timed (+ a:num b:num) num)", "an operator takes"),
            ("# a\n(extern @pipe (x g:group) group)", "unknown attribute"),
            ("# a\n(extern (x g:group))", "a function without a result has no input"),
            ("# a
(extern (+ a:num g:group) num)", "an operator takes"),
            ("# a
(extern (+ a:group->num... b:num) num)", "an operator takes"),
        ] {
            let e = parse(bad, "").unwrap_err();
            assert!(e.contains(msg), "{bad}: {e}");
        }
    }

    #[test]
    fn condition_signatures() {
        let ty = |f: &str| get(f).unwrap().params[0].ty.clone();
        for f in ["filter", "any", "all"] {
            assert_eq!(ty(f), Ty::parse("term->num").unwrap(), "{f}");
        }
        for f in ["if", "retry"] {
            assert_eq!(ty(f), Ty::parse("group->num").unwrap(), "{f}");
        }
        assert_eq!(ty("best"), Ty::Num);
        assert_eq!(get("filter").unwrap().arity(), "2 arguments; | gives the last");
        let sigs = parse("# a\n(extern (x c:term->num p:group->group... g:group) group)", "").unwrap();
        assert_eq!(sigs[0].to_string(), "(x c:term->num p:group->group... g:group) group");
        assert_eq!(parse("# a\n(extern (x f:term->term g:group) group)", "").unwrap()[0].to_string(), "(x f:term->term g:group) group");
        assert!(Ty::parse("term->term").unwrap().fits(&Ty::pipe()) && !Ty::parse("term->num").unwrap().fits(&Ty::parse("group->num").unwrap()) && !Ty::pipe().fits(&Ty::parse("term->term").unwrap()));
        for (bad, msg) in [
            ("# a\n(extern (x p:any->term g:group) group)", "a function takes numbers, terms, groups"),
            ("# a\n(extern (x c:term->num... g:group) group)", "only group->group and any take ..."),
            ("# a\n(extern (x p:group->group? g:group) group)", "unknown type group->group?"),
            ("# a\n(extern (x g:group) term->num)", "a function gives num"),
        ] {
            let e = parse(bad, "").unwrap_err();
            assert!(e.contains(msg), "{bad}: {e}");
        }
    }

    #[test]
    fn every_builtin_has_an_implementation_and_every_implementation_an_extern() {
        use crate::lang::types::{Kind, Rep};
        for b in BUILTINS.iter() {
            let kind = b.sig.kind();
            let runs_as_declared = match b.imp {
                Impl::Missing => false,
                Impl::Group(_) => matches!(kind, Kind::Group | Kind::Pick | Kind::Effect | Kind::Value),
                Impl::Join(_) => kind == Kind::Join,
                Impl::Each(_) | Impl::Polish(_) | Impl::EachCand(_) => kind == Kind::Each,
                Impl::Alt(..) => kind == Kind::Alt,
                Impl::Num(_) => b.sig.is_number() && !b.sig.is_op() && (!b.sig.params.is_empty() || kind == Kind::Value),
                Impl::Operator(o) => {
                    let reps: Vec<Rep> = b.sig.params.iter().map(|p| p.rep).collect();
                    let arity: &[Rep] = match o {
                        Operator::Not => &[Rep::One],
                        Operator::Arith(_) | Operator::Cmp(_) => &[Rep::One, Rep::One],
                        Operator::And | Operator::Or => &[Rep::One, Rep::Many],
                    };
                    kind == Kind::Op && reps == arity
                }
                Impl::TermNum(_) => kind == Kind::TermNum && b.sig.params.is_empty(),
                Impl::GroupNum(_) => kind == Kind::GroupNum && b.sig.params.is_empty(),
                Impl::Tuple(_) => kind == Kind::Tuple,
                Impl::FromText(_) => kind == Kind::FromText && b.sig.params.is_empty(),
                Impl::TermText(_) => kind == Kind::TermText && b.sig.params.is_empty(),
            };
            assert!(runs_as_declared, "{}: no implementation for its calling kind", b.sig.decl());
        }
        let term = linear_mba::TERM_PASSES.iter().map(|(n, _)| n.to_string());
        let polish = linear_mba::POLISH.iter().map(|(n, _)| format!("polish_{n}"));
        let mut rust: Vec<String> = IMPLS.iter().chain(crate::builtin_passes::IMPLS).map(|(n, _)| n.to_string()).chain(term).chain(polish).collect();
        for n in &rust {
            assert!(builtin(n).is_some(), "{n} has no extern in a registered source");
        }
        rust.sort();
        rust.dedup();
        assert_eq!(rust.len(), BUILTINS.len(), "an implementation is given twice");
        assert!(linear_mba::ALTERNATIVES.iter().all(|(a, _)| matches!(builtin(a).map(|b| b.imp), Some(Impl::Alt(..)))));
    }

    #[test]
    fn timed_matches_the_attribute() {
        for s in crate::lang::builtins::all().iter().filter(|s| !s.is_number() && !s.is_text()) {
            let call = crate::lang::builtins::sample(s);
            let p = match s.result.positions() {
                Some(_) => match crate::lang::elab::parse(&format!("{call} | (tuple.index 0)")).unwrap() {
                    Pipe::Seq(ps) => ps[0].clone(),
                    p => panic!("{p:?}"),
                },
                None => crate::lang::elab::parse(&call).unwrap(),
            };
            assert_eq!(timed(&p), s.timed, "{}", s.decl());
        }
    }
}
