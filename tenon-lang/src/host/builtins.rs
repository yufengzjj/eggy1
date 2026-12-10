//! The built-in functions of Tenon: their signatures, declared by the
//! `extern` items of the sources the language and the host register, each in the module of its
//! source (`tenon-lang/docs/std.md`), which elaboration reads calls by and the
//! checks read the attributes of; the dispatch table `BUILTINS`, which pairs each with its
//! implementation, the language's modules' (`std`) or the host's.

use crate::sema::ast::{Fun, Pipe};
use super::call::Call;
use crate::error::Error;
use crate::interp::eval::{Last, Value};
use crate::hash::FastMap;
use crate::sym::{Full, Sym};
use crate::types::{Param, Rep, Sig, Ty};
use std::sync::{Arc, LazyLock};

/// The declarations of the module `module` in its source `text`, in order: the items
/// `(extern [@ATTR ...] (NAME PARAM:TYPE ... LAST:TYPE) RESULT)`, each after a comment line
/// that describes it; the other items are read with the module's definitions.
#[cfg(test)]
pub fn parse(text: &'static str, module: &'static str) -> Result<Vec<Sig>, String> {
    let mut items = super::registry::Items::of(text)?;
    items.read_externs(text)?;
    if let Some(((n, ..), e)) = items.externs.iter().zip(&items.read).enumerate().find(|(k, (_, e))| items.read[..*k].iter().any(|d| d.name == e.name)).map(|(_, x)| x) {
        return Err(format!("line {n}: {} is declared twice", e.name));
    }
    Ok(sigs_of(&items, Sym::of_static(module))?.into_iter().map(|(s, _)| s).collect())
}

/// The declarations of the `extern` items of `items`, read (`Items::read_externs`), of the module
/// `module` (`parse`), each with its full name; `install` checks that no name is declared twice.
pub(crate) fn sigs_of(items: &super::registry::Items, module: Sym) -> Result<Vec<(Sig, Full)>, String> {
    let mut out: Vec<(Sig, Full)> = Vec::with_capacity(items.read.len());
    let mut types = FastMap::with_capacity_and_hasher(items.read.len(), Default::default());
    for ((n, doc, _), decl) in items.externs.iter().zip(&items.read) {
        let at = |e: String| format!("line {n}: {e}");
        let mut sig = one(decl, module, &mut types).map_err(at)?;
        let write = "write one comment line right before it";
        let undescribed = || at(format!("{} has no description: {write}", sig.name));
        sig.doc = doc.as_deref().ok_or_else(undescribed)?.into();
        out.push((sig, Full::new(module, decl.name)));
    }
    Ok(out)
}

/// The types of the declarations of a source read so far, by their text: each with its
/// variables numbered in the order its text first writes their letters, and those letters.
type ReadTypes = FastMap<Sym, (Ty, Vec<char>)>;

/// `Ty::parse_sym(t, Some(vars))`, a text read once per source (`types`).
fn parse_type(t: Sym, vars: &mut Vec<char>, types: &mut ReadTypes) -> Result<Ty, String> {
    let (ty, letters) = match types.get(&t) {
        Some(r) => r,
        None => {
            let mut letters = Vec::new();
            let Ok(ty) = Ty::parse_sym(t, Some(&mut letters)) else { return Ty::parse_sym(t, Some(vars)) };
            types.entry(t).or_insert((ty, letters))
        }
    };
    if letters.is_empty() {
        return Ok(ty.clone());
    }
    let mut at = [0u32; 26];
    for (i, c) in letters.iter().enumerate() {
        at[i] = match vars.iter().position(|v| v == c) {
            Some(k) => k as u32,
            None => {
                vars.push(*c);
                vars.len() as u32 - 1
            }
        };
    }
    if at.iter().take(letters.len()).enumerate().all(|(i, k)| i as u32 == *k) {
        return Ok(ty.clone());
    }
    Ok(ty.map_vars(&mut |k| Ty::Var(at[k as usize])))
}

/// The declaration `e` of the module `module`, as the language's reader read it, its types with
/// the type variables of the declaration (`a`, `b`, ...), its constraints naming the traits the
/// registered sources declare.
fn one(e: &crate::parse::reader::Extern, module: Sym, types: &mut ReadTypes) -> Result<Sig, String> {
    let name = e.name;
    let mut pure = false;
    for a in &e.attrs {
        match a.as_str() {
            "pure" => pure = true,
            _ => return Err(format!("unknown attribute @{a}; known: @pure")),
        }
    }
    let mut vars = Vec::new();
    let mut params = Vec::new();
    for (i, (n, t, many)) in e.params.iter().enumerate() {
        if e.literals.contains(&i) {
            params.push(Param { name: *n, ty: Ty::Nothing, rep: Rep::One, tail: false, literal: true });
            continue;
        }
        let ty = parse_type(*t, &mut vars, types).map_err(|e| format!("{name}: {e}, in {n}:{t}"))?;
        params.push(Param { name: *n, ty, rep: if *many { Rep::Many } else { Rep::One }, tail: e.tails.contains(&i), literal: e.literals.contains(&i) });
    }
    let result = match &e.result {
        Some(r) => Some(parse_type(*r, &mut vars, types).map_err(|e| format!("{name}: {e}"))?),
        None => None,
    };
    let mut wheres = Vec::new();
    for (v, ts) in &e.wheres {
        let Some(k) = vars.iter().position(|c| v.len() == 1 && v.starts_with(*c)) else { return Err(format!("{name}: unknown type {v} in where")) };
        for t in ts {
            let t = crate::types::traits::registered_named(t, &module).ok_or_else(|| format!("{name}: unknown trait {t}"))?;
            wheres.push((k as u32, t));
        }
    }
    let wheres = crate::types::traits::sorted(wheres);
    if params.iter().any(|p| p.literal) && (params.len() != 1 || !pure || result.is_none() || crate::parse::lexer::is_operator_name(&name)) {
        return Err(format!("{name}: a function with a @literal parameter is @pure, takes that one parameter and gives a value"));
    }
    for p in params.iter().filter(|p| p.tail) {
        let n = &p.name;
        match (&p.ty, &result) {
            (Ty::Fn(_, r), Some(t)) if **r == *t => {}
            (Ty::Fn(..), _) => return Err(format!("{name}: @tail {n}: a @tail parameter gives what the function gives, and {n} gives another type")),
            _ => return Err(format!("{name}: @tail {n}: only a function parameter is @tail, and {n} is a value")),
        }
    }
    let sig = |params, last, result| Sig { name, params, last, result, pure, doc: crate::types::no_doc(), module, wheres: wheres.clone(), settles: Default::default() };
    let Some(result) = result else {
        let s = sig(params, None, Ty::Nothing);
        let each = s.each().map(|_| s.params.len() - 1);
        if s.params.iter().enumerate().any(|(i, p)| (!p.ty.is_argument() || p.rep == Rep::Many) && Some(i) != each) {
            return Err(format!("{name}: a function without a result takes values and a last x:a... of a type of its own"));
        }
        return Ok(s);
    };
    if crate::parse::lexer::is_operator_name(&name) {
        return operator(sig(params, None, result));
    }
    if params.is_empty() {
        return Ok(sig(params, None, result));
    }
    let last = params.pop().unwrap();
    if last.rep != Rep::One || matches!(last.ty, Ty::Fn(..)) {
        return Err(format!("{name}: the last parameter {last} is a value, written once"));
    }
    if matches!(result, Ty::Returned(_)) {
        return Err(format!("{name}: a function gives a value"));
    }
    for p in &params {
        match &p.ty {
            t @ Ty::Fn(..) if !t.is_function() => return Err(format!("{name}: {p}: a function takes values and gives one")),
            t if p.rep == Rep::Many && !matches!(t, Ty::Fn(..)) => return Err(format!("{name}: {p}: only function parameters take ..., and a last parameter x:a... of a function without a result")),
            _ => {}
        }
    }
    Ok(sig(params, Some(last), result))
}

/// The declaration of a function named by an operator's symbol: a call writes all its operands,
/// so it has no last parameter; each operand is a value, written once.
fn operator(sig: Sig) -> Result<Sig, String> {
    let name = crate::parse::lexer::written_name(&sig.name);
    if !sig.params.iter().all(|p| p.ty.is_argument() && p.rep == Rep::One) {
        return Err(format!("{name}: an operator declared extern takes values, each written once"));
    }
    operands(&sig.name, sig.params.len()).map_err(|e| format!("{name}: {e}"))?;
    Ok(sig)
}

/// Checks that the function the operator `name` names takes `n` operands: one written before
/// it (`@prefix`), else two.
pub(crate) fn operands(name: &str, n: usize) -> Result<(), String> {
    match (crate::parse::lexer::is_prefix(name), n) {
        (true, 1) | (false, 2) => Ok(()),
        (true, _) => Err("a prefix operator takes one operand".into()),
        (false, _) => Err("an infix operator takes two operands; one written before its operand is @prefix".into()),
    }
}

/// Every declaration, in the order of the sources, and the position of each by its full name,
/// and by its name in no module where no other module declares it.
type Table = (Vec<Sig>, Vec<Full>, FastMap<Full, usize>);

static TABLE: LazyLock<Result<Table, String>> = LazyLock::new(|| {
    let mut sigs = Vec::new();
    let mut fulls = Vec::new();
    for s in super::registry::installed().sources() {
        let module = s.module;
        for (sig, full) in sigs_of(&s.items, Sym::of_static(module)).map_err(|e| format!("the source of {module}: {e}"))? {
            sigs.push(sig);
            fulls.push(full);
        }
    }
    let mut index: FastMap<Full, usize> = FastMap::default();
    index.extend(sigs.iter().enumerate().map(|(i, s)| (s.full_name(), i)));
    let mut count: FastMap<Sym, usize> = Default::default();
    sigs.iter().for_each(|s| *count.entry(s.name).or_default() += 1);
    for (i, s) in sigs.iter().enumerate() {
        if count[&s.name] == 1 {
            index.insert(Full::new(Sym::EMPTY, s.name), i);
        }
    }
    Ok((sigs, fulls, index))
});

/// The declarations of the installed sources, or the error of reading them.
pub(crate) fn read_table() -> Result<(), String> {
    TABLE.as_ref().map(|_| ()).map_err(String::clone)
}

fn table() -> &'static Table {
    TABLE.as_ref().expect("install reads the declarations")
}

/// The full name of each of `all`.
pub(crate) fn fulls() -> &'static [Full] {
    &table().1
}

/// The modules that declare a built-in function `n`.
pub fn modules_of(n: Sym) -> &'static [Sym] {
    static MODULES: LazyLock<FastMap<Sym, Vec<Sym>>> = LazyLock::new(|| {
        let mut m: FastMap<Sym, Vec<Sym>> = Default::default();
        all().iter().for_each(|s| m.entry(s.name).or_default().push(s.module));
        m
    });
    MODULES.get(&n).map_or(&[], Vec::as_slice)
}

/// Every built-in function, in the order of the sources.
pub fn all() -> &'static [Sig] {
    &table().0
}

/// The built-in function of the full name `name`, or of the name where only one module
/// declares it.
pub fn get(name: Full) -> Option<SigOf> {
    builtin(name).map(SigOf)
}

/// The declaration of a built-in function, held with it.
pub struct SigOf(BuiltinRef);

impl std::fmt::Display for SigOf {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        self.0.sig.fmt(f)
    }
}

impl std::ops::Deref for SigOf {
    type Target = Sig;

    fn deref(&self) -> &Sig {
        &self.0.sig
    }
}

/// The position of the built-in function `name` (`get`) in `all`.
pub fn index(name: Full) -> Option<usize> {
    table().2.get(&name).copied()
}

/// The names of the built-in functions a call writes by name, for error messages.
pub fn names() -> impl Iterator<Item = &'static str> {
    all().iter().filter(|s| !s.is_op()).map(|s| s.name.as_str())
}

/// How a built-in function runs.
#[derive(Clone)]
pub(crate) enum Impl {
    /// Declared but not implemented, which parsing a call reports.
    Missing,
    /// The Rust code, given the call (`Call`: its arguments, for its function parameters, and
    /// the values of the arguments of its value parameters) and the value of the declared last
    /// parameter's type (`Value::Nothing` without one), giving a value of the declared result
    /// type; `apply` feeds it as the check decided (`ast::Joint`).
    Native(NativeFn),
    /// A `case`: its arguments are its branches, then the value it takes apart where written.
    Case(Arc<crate::types::sums::Cases>),
    /// The method at this place of its trait, run by the implementation the call's dictionary
    /// holds.
    Method(usize),
    /// Declared by a library without code (`Library::declared`): read, checked and lowered, not run.
    Declared,
}

/// The Rust code of a built-in: the call and its last parameter to the result.
#[derive(Clone)]
pub struct NativeFn(Arc<Code<Run>>);

/// What a built-in's code runs: the call and its last parameter to the result.
type Run = dyn Fn(&Call, Last<'_>) -> Result<Value, Error> + Send + Sync;

/// What `NativeFn` holds, in one allocation, the code it runs last.
struct Code<F: ?Sized> {
    typed: Option<Typed>,
    tail: Option<Arc<Choose>>,
    words: Option<Words>,
    run: F,
}

/// A typed host function whose parameters and result are all words and that takes no context,
/// on words: called on them (`call`), or its call made one code with the code of its operands
/// (`code`), the function inlined there.
pub(crate) struct Words {
    pub(crate) call: Box<WordCall>,
    pub(crate) code: Box<WordCode>,
}

/// The code of a built-in whose result is the value of one of its `@tail` parameters
/// (`NativeFn::with_tail`): the parameter's position and the value to call it on.
pub(crate) type WordCall = dyn Fn(&[u64]) -> Result<u64, Error> + Send + Sync;

pub(crate) type WordCode = dyn Fn(Vec<crate::interp::exec::W>) -> crate::interp::exec::W + Send + Sync;

pub(crate) type Choose = dyn Fn(&Call, Last<'_>) -> Result<(usize, Value), Error> + Send + Sync;

impl NativeFn {
    /// The code `f`, given the call and the value of the declared last parameter's type
    /// (`Value::Nothing` without one), giving a value of the declared result type.
    pub(crate) fn new(
        f: impl Fn(&Call, Last<'_>) -> Result<Value, Error> + Send + Sync + 'static,
    ) -> NativeFn {
        NativeFn(Arc::new(Code { typed: None, tail: None, words: None, run: f }))
    }

    /// The code of a built-in whose result is what one of its `@tail` function parameters gives:
    /// `choose` gives that parameter's position and the value to call it on, and the code that
    /// called the built-in makes the call, so it can be a tail call.
    pub(crate) fn with_tail(
        choose: impl Fn(&Call, Last<'_>) -> Result<(usize, Value), Error> + Send + Sync + 'static,
        typed: Typed,
    ) -> NativeFn {
        let f = Arc::new(choose);
        let c = f.clone();
        let run = move |call: &Call, last: Last<'_>| {
            let (i, v) = c(call, last)?;
            call.run(i, v)
        };
        NativeFn(Arc::new(Code { typed: Some(typed), tail: Some(f), words: None, run }))
    }

    /// `new` for the plain Rust function `typed` that `f` runs.
    pub(crate) fn with_typed(
        f: impl Fn(&Call, Last<'_>) -> Result<Value, Error> + Send + Sync + 'static,
        typed: Typed,
    ) -> NativeFn {
        NativeFn(Arc::new(Code { typed: Some(typed), tail: None, words: None, run: f }))
    }

    /// It with its code on words; `self` was just made.
    pub(crate) fn with_words(mut self, words: Option<Words>) -> NativeFn {
        Arc::get_mut(&mut self.0).expect("a code just made").words = words;
        self
    }

    /// Its code on words, where it is a typed host function on words.
    #[inline]
    pub(crate) fn words(&self) -> Option<&Words> {
        self.0.words.as_ref()
    }

    /// Runs the code on the call `c` and the value of its last parameter.
    #[inline]
    pub(crate) fn call(&self, c: &Call, last: Last) -> Result<Value, Error> {
        (self.0.run)(c, last)
    }

    /// What code that calls it without making values needs of the plain Rust function it runs,
    /// where it was made from one (`NativeFn::of`).
    pub fn typed(&self) -> Option<&Typed> {
        self.0.typed.as_ref()
    }

    /// Where its host function gives a `Tail`, the code that chooses the parameter to call.
    #[inline]
    pub(crate) fn choose(&self) -> Option<&Arc<Choose>> {
        self.0.tail.as_ref()
    }
}

/// The plain Rust function a built-in runs (`NativeFn::of`), as code that calls it without
/// making its arguments and result values needs it.
pub struct Typed {
    /// Its Rust path, as `typed!` gives it.
    pub path: &'static str,
    /// `std::any::type_name` of its signature as a `fn` type.
    pub sig: &'static str,
    /// What it takes, the last parameter last, and what it gives: after the context, a
    /// `Shape::Dict` for each dictionary, then one shape for each declared parameter.
    pub params: Vec<super::rep::Shape>,
    /// The parameters of `params` it borrows rather than takes, by bit.
    pub borrowed: u32,
    pub result: super::rep::Shape,
    /// It gives a `Result`.
    pub fallible: bool,
    /// It takes the run's context first, which `params` leaves out.
    pub takes_cx: bool,
}

impl Impl {
    pub(crate) fn native(
        f: impl Fn(&Call, Last<'_>) -> Result<Value, Error> + Send + Sync + 'static,
    ) -> Impl {
        Impl::Native(NativeFn::new(f))
    }
}

/// A built-in function: its declaration and how it runs.
pub struct Builtin {
    pub name: Sym,
    pub module: Sym,
    pub sig: Sig,
    /// Its position in `BUILTINS`, for tables a library keeps beside it.
    pub id: usize,
    pub(crate) imp: Impl,
    /// Its signature has constraints, so a call passes dictionaries.
    pub(crate) constrained: bool,
    /// For a function with a last parameter after a fixed number of others (not an operator,
    /// not `parse`), that number: an argument past them is the last parameter written
    /// (`(size (main r))`, `(list.index i r)`).
    last_at: Option<usize>,
    /// The arguments a call evaluates before running it, by position (`Sig::param`): those of
    /// its value parameters, not of function parameters or of one whose arguments each have a
    /// type of their own (`Sig::each`), which `print` formats.
    values: u32,
}

impl Builtin {
    /// What code that calls it without making values needs of the plain Rust function it runs,
    /// where it was made from one (`NativeFn::of`).
    pub fn typed(&self) -> Option<&Typed> {
        match &self.imp {
            Impl::Native(f) => f.typed(),
            _ => None,
        }
    }

    /// The name as the parse under way writes it (`names::shown`).
    pub(crate) fn shown(&self) -> String {
        crate::parse::names::shown(self.module, self.name)
    }

    /// The position of the last parameter written in the arguments `args`; `None` where it is
    /// left to the previous step's output.
    pub(crate) fn last_at(&self, args: &[Pipe]) -> Option<usize> {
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
        f.write_str(&self.name)
    }
}

/// Every built-in function, in the order of the sources, with its implementation.
pub static BUILTINS: LazyLock<Vec<Builtin>> = LazyLock::new(|| {
    let imp = |id: usize| implementation(fulls()[id]).unwrap_or(Impl::Missing);
    let builtin = |(id, sig): (usize, &'static Sig)| {
        let each = sig.each().map(|_| sig.params.len() - 1);
        let value = |i: usize| sig.param(i).is_some_and(|p| !matches!(p.ty, Ty::Fn(..))) && each.is_none_or(|e| i < e);
        Builtin {
            name: sig.name,
            module: sig.module,
            sig: sig.clone(),
            id,
            imp: imp(id),
            constrained: !sig.wheres.is_empty(),
            last_at: (sig.last.is_some() && sig.params.iter().all(|p| p.rep == crate::types::Rep::One)).then_some(sig.params.len()),
            values: (0..32).filter(|i| value(*i)).fold(0, |m, i| m | 1 << i),
        }
    };
    all().iter().enumerate().map(builtin).collect()
});

/// The built-in function `name` (`get`).
pub fn builtin(name: Full) -> Option<BuiltinRef> {
    match index(name) {
        Some(i) => Some(BuiltinRef::of(&BUILTINS[i])),
        None => crate::types::sums::ctor_of(name).or_else(|| crate::types::traits::method(name)),
    }
}

/// A built-in function as a node holds it: one of `BUILTINS`, or one made while a program is
/// read (`made`), which lives while something holds it.
#[derive(Clone)]
pub struct BuiltinRef(Held);

#[derive(Clone)]
enum Held {
    Static(&'static Builtin),
    Made(Arc<Made>),
}

/// A built-in made while a program is read.
struct Made(Builtin);

impl Drop for Made {
    fn drop(&mut self) {
        crate::interp::live::freed(crate::interp::live::Kind::Builtin);
    }
}

impl BuiltinRef {
    pub(crate) fn of(b: &'static Builtin) -> BuiltinRef {
        BuiltinRef(Held::Static(b))
    }

    /// The built-in where it is one of `BUILTINS`.
    pub(crate) fn as_static(&self) -> Option<&'static Builtin> {
        match self.0 {
            Held::Static(b) => Some(b),
            Held::Made(_) => None,
        }
    }
}

impl std::ops::Deref for BuiltinRef {
    type Target = Builtin;

    #[inline]
    fn deref(&self) -> &Builtin {
        match &self.0 {
            Held::Static(b) => b,
            Held::Made(m) => &m.0,
        }
    }
}

impl PartialEq for BuiltinRef {
    fn eq(&self, o: &BuiltinRef) -> bool {
        std::ptr::eq::<Builtin>(&**self, &**o)
    }
}

impl std::fmt::Debug for BuiltinRef {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        (**self).fmt(f)
    }
}

/// What tells apart the built-ins `made` makes besides their signatures.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) enum Maker {
    /// The constructor of a tag.
    Tag(Sym),
    /// A `case` of the branches (tag, form, pattern, binds) and whether it is idle.
    Case(Vec<(Option<Sym>, crate::types::sums::Form, String, bool)>, bool),
    /// The method `k` of the trait of the number `seq` (`Trait::seq`), whatever its signature.
    Method(usize, u64),
}

/// The built-in function of the signature `sig` that `imp` runs, made while a program is read
/// (a tag's constructor, a `case`, a method of a trait); one made before by the same `maker` for
/// a signature written the same (`Debug`, its types' hints too) that is still held is given again.
pub(crate) fn made(maker: Maker, sig: Sig, imp: impl FnOnce() -> Impl, values: bool) -> BuiltinRef {
    struct Entry {
        made: std::sync::Weak<Made>,
        /// Its signature written, once compared.
        written: Option<String>,
    }
    type Table = FastMap<(Maker, u64), Vec<Entry>>;
    static MADE: std::sync::Mutex<Option<(Table, usize)>> = std::sync::Mutex::new(None);
    let mut made = MADE.lock().unwrap_or_else(|e| e.into_inner());
    let (made, sweep) = made.get_or_insert_with(|| (Default::default(), 64));
    let by_sig = !matches!(maker, Maker::Method(..));
    let key = (maker, if by_sig { sig_hash(&sig) } else { 0 });
    if let Some(entries) = made.get_mut(&key) {
        let mut written = None;
        for e in entries.iter_mut() {
            let Some(m) = e.made.upgrade() else { continue };
            if !by_sig {
                return BuiltinRef(Held::Made(m));
            }
            let old = e.written.get_or_insert_with(|| format!("{:?}", m.0.sig));
            if *old == *written.get_or_insert_with(|| format!("{sig:?}")) {
                return BuiltinRef(Held::Made(m));
            }
        }
    }
    if made.len() >= *sweep {
        made.retain(|_, es| {
            es.retain(|e| e.made.strong_count() > 0);
            !es.is_empty()
        });
        *sweep = (made.len() * 2).max(64);
    }
    let value = |i: usize| values && sig.param(i).is_some_and(|p| !matches!(p.ty, Ty::Fn(..)));
    let b = Builtin {
        name: sig.name,
        module: sig.module,
        id: usize::MAX,
        imp: imp(),
        constrained: !sig.wheres.is_empty(),
        last_at: sig.last.as_ref().map(|_| sig.params.len()),
        values: (0..32).filter(|i| value(*i)).fold(0, |m, i| m | 1 << i),
        sig,
    };
    crate::interp::live::made(crate::interp::live::Kind::Builtin);
    let m = Arc::new(Made(b));
    made.entry(key).or_default().push(Entry { made: Arc::downgrade(&m), written: None });
    BuiltinRef(Held::Made(m))
}

/// A hash of the signature `sig` that signatures written the same share.
fn sig_hash(sig: &Sig) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut h = rustc_hash::FxHasher::default();
    let param = |h: &mut rustc_hash::FxHasher, p: &Param| {
        (p.name, p.ty.shape_hash(), p.rep == Rep::Many, p.tail, p.literal).hash(h);
    };
    (sig.name, sig.module, sig.params.len(), sig.result.shape_hash(), sig.pure, &*sig.doc, sig.wheres.len()).hash(&mut h);
    sig.params.iter().chain(&sig.last).for_each(|p| param(&mut h, p));
    h.finish()
}

/// The Rust code of the built-in function of full name `full`.
pub(crate) fn implementation(full: Full) -> Option<Impl> {
    super::registry::installed().implementation(full)
}

/// Whether the built-in of full name `f` converts literals (`Sig::converts_literals`).
pub(crate) fn converts_literals(f: Full) -> bool {
    static CONVERTERS: LazyLock<Vec<Full>> = LazyLock::new(|| BUILTINS.iter().filter(|b| b.sig.converts_literals()).map(|b| b.sig.full_name()).collect());
    CONVERTERS.contains(&f)
}

/// The step a built-in function `name` called without arguments is.
pub fn resolve(name: Full) -> Option<Pipe> {
    let b = builtin(name).filter(|b| !matches!(b.imp, Impl::Missing) && !b.sig.required())?;
    Some(Pipe::App(Fun::Builtin(b), Vec::new().into()))
}

/// The value `v` as the implementations of `show` that are structural write it: a word in
/// decimal, a float as Rust's `{:?}` writes it, a text as it is, a foreign value as its type shows it, a tuple as `(a, b, ...)`, a
/// value of a sum as its tag or `(TAG VALUE)`.
pub(crate) fn shown(v: &Value) -> String {
    match v {
        Value::Word(n) => n.to_string(),
        Value::Float(x) => format!("{x:?}"),
        Value::Seq(_) => unreachable!("a list is written by its show"),
        Value::Obj(o) => o.show(),
        Value::Nothing => unreachable!("no value is shown"),
        Value::Str(t) => t.to_string(),
        Value::Fn(_) => unreachable!("a function value has no show"),
        _ if crate::interp::eval::run_low() => crate::interp::eval::on_new_stack(|| shown(v)),
        Value::Tuple(vs) => format!("({})", vs.iter().map(shown).collect::<Vec<_>>().join(", ")),
        Value::Sum(t, None) => t.to_string(),
        Value::Sum(t, Some(v)) => format!("({t} {})", shown(v)),
    }
}
