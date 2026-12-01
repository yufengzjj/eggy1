//! The built-in functions of the pipeline language: their signatures, declared by the
//! `extern` items of the sources the language and the host register, each in the module of its
//! source (`docs/lang-lib/builtins.md`), which elaboration reads calls by and the
//! checks read the attributes of; the dispatch table `BUILTINS`, which pairs each with its
//! implementation; and the implementations that do not depend on the simplification: the
//! combinators, the operators, `print` and `assert`.

use super::ast::{Args, Fun, Holds, Lit, Pipe, Slot};
use super::eval::{Env, In, Steps, Value, distinct, run_arg, step};
use super::error::Error;
use super::host;
use super::types::{Param, Rep, Sig, Ty};
use super::vars::INF;
use std::sync::{Arc, LazyLock};

/// The declarations of the module `module` in its source `text`, in order: the items
/// `(extern [@ATTR ...] (NAME PARAM:TYPE ... INPUT:TYPE) RESULT)`, each after a comment line
/// that describes it; the other items are read with the module's definitions.
pub fn parse(text: &str, module: &str) -> Result<Vec<Sig>, String> {
    let mut out: Vec<Sig> = Vec::new();
    for (n, doc, decl) in declarations(text, "(extern")? {
        let at = |e: String| format!("line {n}: {e}");
        let mut sig = one(&decl, module).map_err(at)?;
        sig.module = module.to_string();
        sig.doc = doc.ok_or_else(|| at(format!("{} has no description: write one comment line right before it", sig.name)))?;
        if out.iter().any(|s| s.name == sig.name) {
            return Err(at(format!("{} is declared twice", sig.name)));
        }
        out.push(sig);
    }
    Ok(out)
}

/// The items of `text` that start with `head`, in order: the line each starts on, the comment
/// line right before it, and its code on one line.
pub(crate) fn declarations(text: &str, head: &str) -> Result<Vec<(usize, Option<String>, String)>, String> {
    let mut out = Vec::new();
    let mut doc: Option<&str> = None;
    let mut decl = String::new();
    let mut decl_doc = None;
    let (mut open, mut depth, mut wanted) = (None, 0, false);
    for (n, line) in text.lines().enumerate() {
        let code = super::lexer::code_part(line).trim();
        if open.is_some() {
            if wanted {
                decl += " ";
                decl += code;
            }
        } else if code.is_empty() {
            doc = line.trim().strip_prefix('#').map(str::trim);
            continue;
        } else {
            open = Some(n);
            wanted = code.starts_with(head);
            decl_doc = doc.take();
            if wanted {
                decl = code.to_string();
            }
        }
        depth += super::lexer::depth_of(code);
        if depth > 0 {
            continue;
        }
        let start = open.take().unwrap_or(n);
        depth = 0;
        if wanted {
            out.push((start + 1, decl_doc.take().filter(|d| !d.is_empty()).map(str::to_string), std::mem::take(&mut decl)));
        }
    }
    if let Some(start) = open {
        let decl: Vec<&str> = text.lines().skip(start).map(|l| super::lexer::code_part(l).trim()).collect();
        return Err(format!("unclosed declaration: {}", decl.join(" ")));
    }
    Ok(out)
}

/// The declaration `text` of the module `module`, read by the language's lexer and reader, its
/// types with the type variables of the declaration (`a`, `b`, ...), its constraints naming the
/// traits the registered sources declare.
fn one(text: &str, module: &str) -> Result<Sig, String> {
    let toks = super::lexer::lex(text)?;
    let e = super::reader::extern_item(&toks)?;
    let name = e.name;
    let (mut timed, mut pure) = (false, false);
    for a in &e.attrs {
        match a.as_str() {
            "timed" => timed = true,
            "pure" => pure = true,
            _ => return Err(format!("unknown attribute @{a}; known: @pure @timed")),
        }
    }
    if pure && timed {
        return Err(format!("{name}: a @timed call depends on the clock, so it is not @pure"));
    }
    let mut vars = Vec::new();
    let mut params = Vec::new();
    for (n, t, many) in &e.params {
        let ty = Ty::parse_in(t, Some(&mut vars)).map_err(|e| format!("{name}: {e}, in {n}:{t}"))?;
        params.push(Param { name: n.clone(), ty, rep: if *many { Rep::Many } else { Rep::One } });
    }
    let result = match &e.result {
        Some(r) => Some(Ty::parse_in(r, Some(&mut vars)).map_err(|e| format!("{name}: {e}"))?),
        None => None,
    };
    let mut wheres = Vec::new();
    for (v, ts) in &e.wheres {
        let Some(k) = vars.iter().position(|c| v.len() == 1 && v.starts_with(*c)) else { return Err(format!("{name}: unknown type {v} in where")) };
        for t in ts {
            let t = super::traits::registered_named(t, module).ok_or_else(|| format!("{name}: unknown trait {t}"))?;
            wheres.push((k as u32, t));
        }
    }
    let wheres = super::traits::sorted(wheres);
    let sig = |params, input, result| Sig { name: name.clone(), params, last: input, result, timed, pure, doc: String::new(), module: String::new(), wheres: wheres.clone() };
    let Some(result) = result else {
        let s = sig(params, None, Ty::Nothing);
        let each = s.each().map(|_| s.params.len() - 1);
        if s.params.iter().enumerate().any(|(i, p)| (!p.ty.is_argument() || p.rep == Rep::Many) && Some(i) != each) {
            return Err(format!("{name}: a function without a result takes values and a last x:a... of a type of its own"));
        }
        return Ok(s);
    };
    if OPERATORS.contains(&name.as_str()) {
        return operator(sig(params, None, result), timed || pure || !wheres.is_empty());
    }
    if params.is_empty() {
        return Ok(sig(params, None, result));
    }
    let input = params.pop().unwrap();
    if input.rep != Rep::One || matches!(input.ty, Ty::Fn(..) | Ty::Any) {
        return Err(format!("{name}: the last parameter {input} is a value, written once"));
    }
    if matches!(result, Ty::Any | Ty::Returned(_)) {
        return Err(format!("{name}: a function gives a value"));
    }
    for p in &params {
        match &p.ty {
            t @ Ty::Fn(..) if !t.is_function() => return Err(format!("{name}: {p}: a function takes values and gives one")),
            t if p.rep == Rep::Many && !matches!(t, Ty::Fn(_, r) if !matches!(**r, Ty::Foreign(..))) => return Err(format!("{name}: {p}: only functions that give lists take ..., and a last parameter x:a... of a function without a result")),
            _ => {}
        }
    }
    Ok(sig(params, Some(input), result))
}

/// The operators of the language, as the reader reads them.
pub const OPERATORS: [&str; 13] = ["+", "-", "*", "/", "<", "<=", ">", ">=", "==", "!=", "&&", "||", "!"];

/// The declaration of an operator: numbers to a number, no input and no attribute; only the
/// last operand may be `[a]->num...`, a function of the operator's own input that it calls
/// while the result is still open (`&&`, `||`). `==` is the method of the trait `eq`, and `!=`
/// is read as its negation.
fn operator(sig: Sig, attrs: bool) -> Result<Sig, String> {
    let n = sig.params.len();
    let lazy = |p: &Param| p.rep == Rep::Many && matches!(&p.ty, Ty::Fn(a, b) if a.is_argument() && b.is_num());
    let operand = |(i, p): (usize, &Param)| p.ty.is_num() && p.rep == Rep::One || i + 1 == n && lazy(p);
    if ["==", "!="].contains(&sig.name.as_str()) {
        return Err(format!("{}: == is the method of the trait eq, and != is read as its negation", sig.name));
    }
    if attrs || !sig.result.is_num() || n == 0 || !sig.params.iter().enumerate().all(operand) {
        return Err(format!("{}: an operator takes numbers to num, without attributes; only its last operand may be a function that gives num...", sig.name));
    }
    Ok(sig)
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
/// declares it; for `==` and `!=`, the method of `eq`.
pub fn get(name: &str) -> Option<&'static Sig> {
    builtin(name).map(|b| b.sig)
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
        op if s.is_op() => return format!("(1 {op} 1)"),
        _ => {}
    }
    fn arg(t: &Ty) -> String {
        match t {
            t if t.is_num() || matches!(t, Ty::Fn(_, b) if b.is_num()) => "1".into(),
            t if t.is_step() => "id".into(),
            t if t.is_text() => "\"m\"".into(),
            Ty::Opt(_) => "(main x)".into(),
            Ty::Tuple(ts) => format!("({})", ts.iter().map(arg).collect::<Vec<_>>().join(", ")),
            _ => "x".into(),
        }
    }
    let each = s.each().map(|_| s.params.len() - 1);
    let args: Vec<String> = s.params.iter().enumerate().map(|(i, p)| if Some(i) == each { "1".into() } else { arg(&p.ty) }).collect();
    let name = super::names::shown(&s.module, &s.name);
    if args.is_empty() { name } else { format!("({name} {})", args.join(" ")) }
}

/// How a built-in function runs.
#[derive(Clone)]
pub(crate) enum Impl {
    /// Declared but not implemented, which parsing a call reports.
    Missing,
    /// The Rust code, given the call's arguments (for its function parameters), the values of
    /// the arguments of its value parameters (`Value::None` in the places of the others) and
    /// the value of the declared input type (`Value::None` without an input), giving a value of
    /// the declared result type; `apply` feeds it as the check decided (`ast::Feed`), on each
    /// element of a list among others.
    Native(NativeFn),
    /// An operator; its applications hold it (`Fun::Op`) and `Env::operate` evaluates them in
    /// place on words.
    Operator(Operator),
    /// A `case`: its arguments are its branches, then the value it takes apart where written.
    Case(Arc<super::sums::Cases>),
    /// The method at this place of its trait, run by the implementation the call's dictionary
    /// holds.
    Method(usize),
}

pub(crate) type NativeFn = Arc<dyn Fn(&Args, &[Value], In<'_>, &Env) -> Steps + Send + Sync>;

impl Impl {
    pub(crate) fn native(f: impl Fn(&Args, &[Value], In<'_>, &Env) -> Steps + Send + Sync + 'static) -> Impl {
        Impl::Native(Arc::new(f))
    }

    /// `native` for code that takes its input owned.
    pub(crate) fn owned(f: impl Fn(&Args, &[Value], Value, &Env) -> Steps + Send + Sync + 'static) -> Impl {
        Impl::native(move |a, vs, i, env| f(a, vs, i.value(), env))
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
    /// Its signature has constraints, so a call passes dictionaries.
    pub(crate) constrained: bool,
    /// For a function with a last parameter after a fixed number of others (not an operator,
    /// not `parse`), that number: an argument past them is the last parameter written
    /// (`(size (main r))`, `(list.index i r)`).
    last_at: Option<usize>,
    /// The arguments a call evaluates before running it, by position (`Sig::param`): those of
    /// its value parameters, not of function parameters or `any` ones, which `print` formats.
    values: u32,
    /// What `constant` gives, once computed.
    folded: std::sync::OnceLock<Option<Lit>>,
}

impl Builtin {
    /// The name as the parse under way writes it (`names::shown`).
    pub fn shown(&self) -> String {
        super::names::shown(self.module, self.name)
    }

    /// The position of the last parameter written in the arguments `args`; `None` where it is
    /// left to the previous step's output.
    pub fn last_at(&self, args: &[Pipe]) -> Option<usize> {
        self.last_at.filter(|n| args.len() > *n)
    }

    /// Whether the call evaluates its argument at position `i` before running it.
    #[inline]
    pub(crate) fn is_value(&self, i: usize) -> bool {
        self.values >> i.min(31) & 1 != 0
    }

    /// The number of the first of `n` arguments up to the last that a call evaluates.
    #[inline]
    pub(crate) fn values_end(&self, n: usize) -> usize {
        match n {
            0 => 0,
            n if n > 32 && self.values >> 31 != 0 => n,
            n => (32 - (self.values & u32::MAX >> (32 - n.min(32))).leading_zeros()) as usize,
        }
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
    let builtin = |(id, sig): (usize, &'static Sig)| {
        let each = sig.each().map(|_| sig.params.len() - 1);
        let value = |i: usize| sig.param(i).is_some_and(|p| !matches!(p.ty, Ty::Fn(..))) && each.is_none_or(|e| i < e);
        Builtin {
            name: sig.name.as_str(),
            module: sig.module.as_str(),
            sig,
            id,
            imp: imp(sig),
            timed: sig.timed,
            constrained: !sig.wheres.is_empty(),
            last_at: (sig.last.is_some() && !sig.is_op() && sig.params.iter().all(|p| p.rep == super::types::Rep::One)).then_some(sig.params.len()),
            values: (0..32).filter(|i| value(*i)).fold(0, |m, i| m | 1 << i),
            folded: Default::default(),
        }
    };
    all().iter().enumerate().map(builtin).collect()
});

/// The built-in function `name` (`get`).
pub fn builtin(name: &str) -> Option<&'static Builtin> {
    match index(name) {
        Some(i) => Some(&BUILTINS[i]),
        None if name == "==" || name == "!=" => Some(super::traits::core(super::traits::Core::Eq).methods[0]),
        None => super::sums::ctor(name).or_else(|| super::traits::method(name)),
    }
}

/// The operator a method named `name` is: `==`.
pub(crate) fn operator_of(name: &str) -> Option<Operator> {
    (name == "==").then_some(Operator::Cmp(Cmp::Eq))
}

/// The built-in function of the signature `sig` that `imp` runs, made while a program is read
/// (a tag's constructor, a `case`); one made before for an equal signature and implementation
/// `key` is given again.
pub(crate) fn made(key: String, sig: Sig, imp: impl FnOnce() -> Impl, values: bool) -> &'static Builtin {
    static MADE: std::sync::Mutex<Option<host::FastMap<String, &'static Builtin>>> = std::sync::Mutex::new(None);
    let mut made = MADE.lock().unwrap();
    let made = made.get_or_insert_with(Default::default);
    if let Some(b) = made.get(&key) {
        return b;
    }
    let sig: &'static Sig = Box::leak(Box::new(sig));
    let value = |i: usize| values && sig.param(i).is_some_and(|p| !matches!(p.ty, Ty::Fn(..)));
    let b: &'static Builtin = Box::leak(Box::new(Builtin {
        name: sig.name.as_str(),
        module: sig.module.as_str(),
        sig,
        id: usize::MAX,
        imp: imp(),
        timed: false,
        constrained: !sig.wheres.is_empty(),
        last_at: sig.last.as_ref().map(|_| sig.params.len()),
        values: (0..32).filter(|i| value(*i)).fold(0, |m, i| m | 1 << i),
        folded: Default::default(),
    }));
    made.insert(key, b);
    b
}

/// The Rust code of the built-in function `sig`: the language's own by its full name, or what
/// the host implements (`builtin_passes::implementation`) by its name.
pub(crate) fn implementation(sig: &'static Sig) -> Option<Impl> {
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
        ("pipe.union", Impl::owned(union)),
        ("pipe.first", Impl::owned(first)),
        ("num.(eq num).==", Impl::native(same)),
        ("num.(eq text).==", Impl::native(same)),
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
        ("num.(eq a?).==", Impl::native(|_, vs, y, env| Ok(Value::Word(match (&vs[0], y.get()) {
            (Value::None, Value::None) => true,
            (Value::None, _) | (_, Value::None) => false,
            (x, y) => env.where_dicts()[0].eq(env, x, y)?,
        } as u64)))),
        ("io.(show num).show", Impl::native(|_, _, x, _| Ok(Value::Str(match x.get() {
            Value::Word(INF) => "inf".into(),
            v => shown(v).into(),
        })))),
        ("io.(show text).show", Impl::native(|_, _, x, _| Ok(x.value()))),
        ("io.(show [a]).show", Impl::native(|_, _, x, env| {
            let d = &env.where_dicts()[0];
            let shown = x.get().elems().iter().map(|v| d.show(env, v)).collect::<Result<Vec<_>, _>>()?;
            Ok(Value::Str(format!("[{}]", shown.join(", ")).into()))
        })),
        ("io.(show a?).show", Impl::native(|_, _, x, env| Ok(Value::Str(match x.get() {
            Value::None => "none".into(),
            v => env.where_dicts()[0].show(env, v)?.into(),
        })))),
        ("pipe.if", Impl::owned(|a, _, x, env| {
            let i = if env.holds(&a[0], &x) { 1 } else { 2 };
            run_arg(a, i, x, env)
        })),
        ("pipe.id", Impl::owned(|_, _, x, _| Ok(x))),
        ("pipe.same", Impl::native(|_, vs, x, env| Ok(Value::Word(match &vs[0] {
            Value::None => false,
            r => env.where_dicts()[0].eq(env, r, x.get())?,
        } as u64)))),
        ("pipe.else", Impl::owned(|_, vs, x, _| match x {
            Value::None => Ok(vs[0].clone()),
            x => Ok(x),
        })),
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
        ("list.index", Impl::of(|i: u64, l: &[Value]| usize::try_from(i).ok().filter(|_| i != INF).and_then(|i| l.get(i).cloned()))),
        ("time.clock", Impl::of(|| super::vars::epoch_ns() / 1_000_000)),
        ("num.inf", Impl::of(|| INF)),
        ("io.assert", Impl::owned(assert)),
        ("io.print", Impl::owned(print)),
        ("num.+", op(Operator::Arith('+'))),
        ("num.-", op(Operator::Arith('-'))),
        ("num.*", op(Operator::Arith('*'))),
        ("num./", op(Operator::Arith('/'))),
        ("num.<", op(Operator::Cmp(Cmp::Lt))),
        ("num.<=", op(Operator::Cmp(Cmp::Le))),
        ("num.>", op(Operator::Cmp(Cmp::Gt))),
        ("num.>=", op(Operator::Cmp(Cmp::Ge))),
        ("num.&&", op(Operator::And)),
        ("num.||", op(Operator::Or)),
        ("num.!", op(Operator::Not)),
    ]
});

/// The value of a call of `b` where it is computed before the run: `b` is `@pure`, has no
/// parameters and gives the type of the literals of its result's carrier, which the literal
/// then has too.
pub(crate) fn constant(b: &'static Builtin) -> Option<Lit> {
    let s = b.sig;
    if !s.pure || !s.params.is_empty() || s.last.is_some() {
        return None;
    }
    b.folded
        .get_or_init(|| {
            let literal = |t: &Ty| matches!(t, Ty::Foreign(e, _) if super::types::Literal::of(e.ty().carrier).and_then(super::types::Literal::ty) == Some(t));
            match &b.imp {
                Impl::Native(f) if literal(&s.result) => alone(f, Value::None).ok().and_then(|v| Lit::of(v).ok()),
                _ => None,
            }
        })
        .clone()
}

/// The native function `f` run on `x` without arguments, outside a program.
pub(crate) fn alone(f: &NativeFn, x: Value) -> Steps {
    thread_local! {
        static NONE: &'static super::program::Compiled = Box::leak(Box::default());
    }
    NONE.with(|p| f(&super::traits::NO_ARGS, &[], In::Own(x), &Env::new(p)))
}

/// The text of the literal `l` in source: a string quoted; an integer as the `show` of the type
/// declared `@integers` writes it, an `extern` of the language found by its full name.
pub(crate) fn literal_text(l: &Lit) -> String {
    let n = match l {
        Lit::Str(t) => return super::lexer::quoted(t),
        Lit::Word(n) => *n,
    };
    let shown = super::types::Literal::Integers.ty().and_then(|t| {
        let tr = super::traits::core(super::traits::Core::Show);
        let Ty::Foreign(e, _) = t else { return None };
        let Some(Impl::Native(f)) = [tr.module.as_str(), e.ty().module].iter().find_map(|m| {
            let full = format!("{m}.({} {t}).{}", tr.name, tr.methods[0].name);
            OWN.iter().find(|(k, _)| *k == full).map(|(_, i)| i.clone())
        }) else { return None };
        match alone(&f, Value::Word(n)) {
            Ok(Value::Str(s)) => Some(s.to_string()),
            _ => None,
        }
    });
    shown.unwrap_or_else(|| n.to_string())
}

/// The step a built-in function `name` called without arguments is.
pub fn resolve(name: &str) -> Option<Pipe> {
    let b = builtin(name).filter(|b| !matches!(b.imp, Impl::Missing) && !b.sig.required())?;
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

/// `x == y` for the values of `num` or `text`, the implementations of `eq` the language has.
fn same(_: &Args, vs: &[Value], y: In, _: &Env) -> Steps {
    Ok(Value::Word(vs[0].same(y.get()) as u64))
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
    if num_of(&vs[0]) != 0 {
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
    PRINTED.with(|p| p.borrow_mut().push(line.clone()));
    eprintln!("{line}");
    Ok(set)
}

/// The number `v` holds.
pub(crate) fn num_of(v: &Value) -> u64 {
    match v {
        Value::Word(n) => *n,
        v => unreachable!("{} is no number, which the check rules out", shown(v)),
    }
}

/// The implementations in `OWN` of `eq` and `show` that do not compare as `Value::same` or
/// write as `shown` does.
pub(crate) const UNSTRUCTURAL: [&str; 1] = ["io.(show num).show"];

/// The value `v` as the implementations of `show` that are structural write it: a word in
/// decimal, a text as it is, a list as `[a, b, ...]`, an element as its type shows it, none as
/// `none`, a tuple as `(a, b, ...)`, a value of a sum as its tag or `(TAG VALUE)`.
pub(crate) fn shown(v: &Value) -> String {
    match v {
        Value::Word(n) => n.to_string(),
        Value::List(g) => format!("[{}]", g.iter().map(shown).collect::<Vec<_>>().join(", ")),
        Value::Foreign(o) => o.show(),
        Value::None => "none".into(),
        Value::Str(t) => t.to_string(),
        Value::Fn(_) => unreachable!("a function value has no show"),
        Value::Tuple(vs) => format!("({})", vs.iter().map(shown).collect::<Vec<_>>().join(", ")),
        Value::Sum(t, None) => super::sums::tag_name(*t).to_string(),
        Value::Sum(t, Some(v)) => format!("({} {})", super::sums::tag_name(*t), shown(v)),
    }
}

#[cfg(test)]
thread_local! {
    /// The lines `print` wrote on this thread.
    pub(crate) static PRINTED: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
}
