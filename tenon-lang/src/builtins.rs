//! The built-in functions of Tenon: their signatures, declared by the
//! `extern` items of the sources the language and the host register, each in the module of its
//! source (`tenon-lang/docs/std.md`), which elaboration reads calls by and the
//! checks read the attributes of; the dispatch table `BUILTINS`, which pairs each with its
//! implementation, the language's modules' (`std`) or the host's.

use super::ast::{Fun, Lit, Pipe};
use super::call::Call;
use super::error::Error;
use super::eval::{Run, Last, Value};
use super::hash::FastMap;
use super::types::{Param, Rep, Sig, Ty};
use std::sync::{Arc, LazyLock};

/// The declarations of the module `module` in its source `text`, in order: the items
/// `(extern [@ATTR ...] (NAME PARAM:TYPE ... LAST:TYPE) RESULT)`, each after a comment line
/// that describes it; the other items are read with the module's definitions.
#[cfg(test)]
pub fn parse(text: &str, module: &str) -> Result<Vec<Sig>, String> {
    let mut items = super::registry::Items::of(text)?;
    items.read_externs()?;
    sigs_of(&items, module)
}

/// The declarations of the `extern` items of `items`, read (`Items::read_externs`), of the module
/// `module` (`parse`).
pub(crate) fn sigs_of(items: &super::registry::Items, module: &str) -> Result<Vec<Sig>, String> {
    let mut out: Vec<Sig> = Vec::new();
    for ((n, doc, _), decl) in items.externs.iter().zip(&items.read) {
        let at = |e: String| format!("line {n}: {e}");
        let mut sig = one(decl, module).map_err(at)?;
        sig.module = module.to_string();
        let write = "write one comment line right before it";
        let undescribed = || at(format!("{} has no description: {write}", sig.name));
        sig.doc = doc.clone().ok_or_else(undescribed)?;
        if out.iter().any(|s| s.name == sig.name) {
            return Err(at(format!("{} is declared twice", sig.name)));
        }
        out.push(sig);
    }
    Ok(out)
}

/// The declaration `e` of the module `module`, as the language's reader read it, its types with
/// the type variables of the declaration (`a`, `b`, ...), its constraints naming the traits the
/// registered sources declare.
fn one(e: &super::reader::Extern, module: &str) -> Result<Sig, String> {
    let name = e.name.clone();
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
        let ty = Ty::parse_in(t, Some(&mut vars)).map_err(|e| format!("{name}: {e}, in {n}:{t}"))?;
        params.push(Param { name: n.clone(), ty, rep: if *many { Rep::Many } else { Rep::One }, tail: e.tails.contains(&i) });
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
    for p in params.iter().filter(|p| p.tail) {
        let n = &p.name;
        match (&p.ty, &result) {
            (Ty::Fn(_, r), Some(t)) if **r == *t => {}
            (Ty::Fn(..), _) => return Err(format!("{name}: @tail {n}: a @tail parameter gives what the function gives, and {n} gives another type")),
            _ => return Err(format!("{name}: @tail {n}: only a function parameter is @tail, and {n} is a value")),
        }
    }
    let sig = |params, last, result| Sig { name: name.clone(), params, last, result, pure, doc: String::new(), module: String::new(), wheres: wheres.clone(), settles: Default::default() };
    let Some(result) = result else {
        let s = sig(params, None, Ty::Nothing);
        let each = s.each().map(|_| s.params.len() - 1);
        if s.params.iter().enumerate().any(|(i, p)| (!p.ty.is_argument() || p.rep == Rep::Many) && Some(i) != each) {
            return Err(format!("{name}: a function without a result takes values and a last x:a... of a type of its own"));
        }
        return Ok(s);
    };
    if super::lexer::is_operator(&name) {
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
/// so it has no last parameter; each operand is a value, written once, but the last may be a
/// function `a->r...` of the value of the step the call is in (`&&`, `||`).
fn operator(sig: Sig) -> Result<Sig, String> {
    let n = sig.params.len();
    let operand = |(i, p): (usize, &Param)| p.ty.is_argument() && p.rep == Rep::One || i + 1 == n && p.rep == Rep::Many && p.ty.reads_given();
    if n == 0 || !sig.params.iter().enumerate().all(operand) {
        return Err(format!("{}: an operator takes values, each written once, and only its last operand may be a function of one value written ...", sig.name));
    }
    Ok(sig)
}

/// Every declaration, in the order of the sources, and the position of each by its full name,
/// and by its name where no other module declares it.
static TABLE: LazyLock<(Vec<Sig>, FastMap<String, usize>)> = LazyLock::new(|| {
    let mut sigs = Vec::new();
    for s in super::registry::installed().sources() {
        let module = s.module;
        let read = sigs_of(&s.items, module);
        sigs.extend(read.unwrap_or_else(|e| panic!("the source of {module}: {e}")));
    }
    let mut index: FastMap<String, usize> = FastMap::default();
    index.extend(sigs.iter().enumerate().map(|(i, s)| (s.full(), i)));
    let mut count: FastMap<&str, usize> = Default::default();
    sigs.iter().for_each(|s| *count.entry(s.name.as_str()).or_default() += 1);
    for (i, s) in sigs.iter().enumerate() {
        if count[s.name.as_str()] == 1 {
            index.insert(s.name.clone(), i);
        }
    }
    (sigs, index)
});

/// The modules that declare a built-in function `n`.
pub fn modules_of(n: &str) -> &'static [&'static str] {
    static MODULES: LazyLock<FastMap<&'static str, Vec<&'static str>>> = LazyLock::new(|| {
        let mut m: FastMap<&'static str, Vec<&'static str>> = Default::default();
        all().iter().for_each(|s| m.entry(s.name.as_str()).or_default().push(s.module.as_str()));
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
pub fn get(name: &str) -> Option<SigOf> {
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
        self.0.sig
    }
}

/// The position of the built-in function `name` (`get`) in `all`.
pub fn index(name: &str) -> Option<usize> {
    TABLE.1.get(name).copied()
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
    /// Like `Native`, for the method of a language trait (`eq`, `show`) that does not compare
    /// as `Value::same` or write as `shown` does, which a structural dictionary does instead.
    Unstructural(NativeFn),
    /// Code that evaluates a call in place on words (`compile::fast_word`), without the steps of a
    /// call: it evaluates the operands itself, a later one only where it needs it.
    Operator(super::std::Operator),
    /// A `case`: its arguments are its branches, then the value it takes apart where written.
    Case(Arc<super::sums::Cases>),
    /// The method at this place of its trait, run by the implementation the call's dictionary
    /// holds.
    Method(usize),
    /// Declared by a library without code (`Library::declared`): read, checked and lowered, not run.
    Declared,
}

/// The Rust code of a built-in: the call and its last parameter to the result.
#[derive(Clone)]
pub struct NativeFn {
    run: Arc<dyn Fn(&Call, Last<'_>) -> Result<Value, Error> + Send + Sync>,
    typed: Option<Arc<Typed>>,
    tail: Option<Arc<Choose>>,
}

/// The code of a built-in whose result is the value of one of its `@tail` parameters
/// (`NativeFn::with_tail`): the parameter's position and the value to call it on.
pub(crate) type Choose = dyn Fn(&Call, Last<'_>) -> Result<(usize, Value), Error> + Send + Sync;

impl NativeFn {
    /// The code `f`, given the call and the value of the declared last parameter's type
    /// (`Value::Nothing` without one), giving a value of the declared result type.
    pub(crate) fn new(
        f: impl Fn(&Call, Last<'_>) -> Result<Value, Error> + Send + Sync + 'static,
    ) -> NativeFn {
        NativeFn { run: Arc::new(f), typed: None, tail: None }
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
        NativeFn { run: Arc::new(run), typed: Some(Arc::new(typed)), tail: Some(f) }
    }

    /// `new` for code that takes the value of its last parameter owned.
    pub(crate) fn owned(
        f: impl Fn(&Call, Value) -> Result<Value, Error> + Send + Sync + 'static,
    ) -> NativeFn {
        NativeFn::new(move |c, last| f(c, last.value()))
    }

    /// `new` for the plain Rust function `typed` that `f` runs.
    pub(crate) fn with_typed(
        f: impl Fn(&Call, Last<'_>) -> Result<Value, Error> + Send + Sync + 'static,
        typed: Typed,
    ) -> NativeFn {
        NativeFn { run: Arc::new(f), typed: Some(Arc::new(typed)), tail: None }
    }

    /// Runs the code on the call `c` and the value of its last parameter.
    #[inline]
    pub(crate) fn call(&self, c: &Call, last: Last) -> Result<Value, Error> {
        (self.run)(c, last)
    }

    /// The plain Rust function it runs, where it was made from one (`NativeFn::of`), for code
    /// that calls it without making values.
    pub fn typed(&self) -> Option<&Typed> {
        self.typed.as_deref()
    }

    /// Where its host function gives a `Tail`, the code that chooses the parameter to call.
    #[inline]
    pub(crate) fn choose(&self) -> Option<&Arc<Choose>> {
        self.tail.as_ref()
    }
}

/// The plain Rust function a built-in runs (`NativeFn::of`), for code that calls it without
/// making its arguments and result values.
pub struct Typed {
    /// The function, of the type `path` names.
    pub f: Arc<dyn std::any::Any + Send + Sync>,
    /// Its Rust path, as registered (`native!`).
    pub path: &'static str,
    /// `std::any::type_name` of its signature as a `fn` type.
    pub sig: &'static str,
    /// What it takes, the last parameter last, and what it gives.
    pub params: Vec<super::rep::Shape>,
    /// The parameters it borrows rather than takes, by bit, the last parameter last.
    pub borrowed: u32,
    pub result: super::rep::Shape,
    /// It gives a `Result`.
    pub fallible: bool,
    /// It takes the run's context first, which `params` leaves out.
    pub takes_cx: bool,
}

/// What the Rust function a built-in's code on values calls takes and gives (std's list and
/// pipe functions, whose code is not a typed host function), the last parameter last; what the
/// IR marks ownership by.
#[cfg(feature = "ir")]
pub(crate) struct Shaped {
    pub(crate) params: Vec<super::rep::Shape>,
    /// The parameters it borrows rather than takes, by bit.
    pub(crate) borrowed: u32,
    pub(crate) result: super::rep::Shape,
}

impl Impl {
    pub(crate) fn native(
        f: impl Fn(&Call, Last<'_>) -> Result<Value, Error> + Send + Sync + 'static,
    ) -> Impl {
        Impl::Native(NativeFn::new(f))
    }

    /// `native` for a method of a language trait that is not structural (`Unstructural`).
    pub(crate) fn unstructural(
        f: impl Fn(&Call, Last<'_>) -> Result<Value, Error> + Send + Sync + 'static,
    ) -> Impl {
        Impl::Unstructural(NativeFn { run: Arc::new(f), typed: None, tail: None })
    }

    /// `native` for code that takes the value of its last parameter owned.
    pub(crate) fn owned(
        f: impl Fn(&Call, Value) -> Result<Value, Error> + Send + Sync + 'static,
    ) -> Impl {
        Impl::Native(NativeFn::owned(f))
    }
}

/// A built-in function: its declaration and how it runs.
pub struct Builtin {
    pub name: &'static str,
    pub module: &'static str,
    pub sig: &'static Sig,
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
    /// What `constant` gives, once computed.
    folded: std::sync::OnceLock<Option<Lit>>,
}

impl Builtin {
    /// The plain Rust function it runs, where it was made from one (`NativeFn::of`), for code
    /// that calls it without making values.
    pub fn typed(&self) -> Option<&Typed> {
        match &self.imp {
            Impl::Native(f) | Impl::Unstructural(f) => f.typed(),
            _ => None,
        }
    }

    /// The name as the parse under way writes it (`names::shown`).
    pub(crate) fn shown(&self) -> String {
        super::names::shown(self.module, self.name)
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
            constrained: !sig.wheres.is_empty(),
            last_at: (sig.last.is_some() && sig.params.iter().all(|p| p.rep == super::types::Rep::One)).then_some(sig.params.len()),
            values: (0..32).filter(|i| value(*i)).fold(0, |m, i| m | 1 << i),
            folded: Default::default(),
        }
    };
    all().iter().enumerate().map(builtin).collect()
});

/// The built-in function `name` (`get`).
pub fn builtin(name: &str) -> Option<BuiltinRef> {
    match index(name) {
        Some(i) => Some(BuiltinRef::of(&BUILTINS[i])),
        None => super::sums::ctor(name).or_else(|| super::traits::method(name)),
    }
}

/// A built-in function as a node holds it: one of `BUILTINS`, or one made while a program is
/// read (`made`), which lives while something holds it.
pub struct BuiltinRef(std::ptr::NonNull<Builtin>);

// SAFETY: it is a `&'static Builtin` or an `Arc<Made>`, both `Send` and `Sync`.
unsafe impl Send for BuiltinRef {}
unsafe impl Sync for BuiltinRef {}

/// A built-in made while a program is read, with the declaration its `sig`, `name` and `module`
/// borrow, which never moves or changes while it lives.
#[repr(C)]
struct Made {
    b: Builtin,
    _sig: Box<Sig>,
}

impl Drop for Made {
    fn drop(&mut self) {
        super::live::freed(super::live::Kind::Builtin);
    }
}

impl BuiltinRef {
    const MADE: usize = 1;

    pub(crate) fn of(b: &'static Builtin) -> BuiltinRef {
        BuiltinRef(std::ptr::NonNull::from(b))
    }

    fn made(m: Arc<Made>) -> BuiltinRef {
        let p = Arc::into_raw(m).cast_mut().cast::<Builtin>();
        BuiltinRef(std::ptr::NonNull::new(p.map_addr(|a| a | BuiltinRef::MADE)).expect("a pointer"))
    }

    fn is_made(&self) -> bool {
        self.0.addr().get() & BuiltinRef::MADE != 0
    }

    fn ptr(&self) -> *const Builtin {
        self.0.as_ptr().map_addr(|a| a & !BuiltinRef::MADE)
    }

    /// The built-in where it is one of `BUILTINS`.
    pub(crate) fn as_static(&self) -> Option<&'static Builtin> {
        // SAFETY: one not made is a `&'static Builtin`.
        (!self.is_made()).then(|| unsafe { &*self.ptr() })
    }
}

impl std::ops::Deref for BuiltinRef {
    type Target = Builtin;

    #[inline]
    fn deref(&self) -> &Builtin {
        // SAFETY: a `&'static Builtin`, or the first field of an `Arc<Made>` this holds a count of.
        unsafe { &*self.ptr() }
    }
}

impl Clone for BuiltinRef {
    #[inline]
    fn clone(&self) -> BuiltinRef {
        if self.is_made() {
            // SAFETY: as in `deref`.
            unsafe { Arc::increment_strong_count(self.ptr().cast::<Made>()) };
        }
        BuiltinRef(self.0)
    }
}

impl Drop for BuiltinRef {
    #[inline]
    fn drop(&mut self) {
        if self.is_made() {
            // SAFETY: as in `deref`; this count is given back.
            unsafe { Arc::decrement_strong_count(self.ptr().cast::<Made>()) };
        }
    }
}

impl PartialEq for BuiltinRef {
    fn eq(&self, o: &BuiltinRef) -> bool {
        std::ptr::eq(self.ptr(), o.ptr())
    }
}

impl std::fmt::Debug for BuiltinRef {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        (**self).fmt(f)
    }
}

/// The built-in function of the signature `sig` that `imp` runs, made while a program is read
/// (a tag's constructor, a `case`, a method of a trait); one made before for an equal signature
/// and implementation `key` that is still held is given again.
pub(crate) fn made(key: String, sig: Sig, imp: impl FnOnce() -> Impl, values: bool) -> BuiltinRef {
    type Made_ = FastMap<String, std::sync::Weak<Made>>;
    static MADE: std::sync::Mutex<Option<(Made_, usize)>> = std::sync::Mutex::new(None);
    let mut made = MADE.lock().unwrap_or_else(|e| e.into_inner());
    let (made, sweep) = made.get_or_insert_with(|| (Default::default(), 64));
    if let Some(m) = made.get(&key).and_then(std::sync::Weak::upgrade) {
        return BuiltinRef::made(m);
    }
    if made.len() >= *sweep {
        made.retain(|_, m| m.strong_count() > 0);
        *sweep = (made.len() * 2).max(64);
    }
    let sig = Box::new(sig);
    // SAFETY: the box is `Made::_sig`, which lives as long as the `Builtin` that borrows it and
    // is never changed.
    let s: &'static Sig = unsafe { &*std::ptr::from_ref::<Sig>(&*sig) };
    let value = |i: usize| values && s.param(i).is_some_and(|p| !matches!(p.ty, Ty::Fn(..)));
    let b = Builtin {
        name: s.name.as_str(),
        module: s.module.as_str(),
        sig: s,
        id: usize::MAX,
        imp: imp(),
        constrained: !s.wheres.is_empty(),
        last_at: s.last.as_ref().map(|_| s.params.len()),
        values: (0..32).filter(|i| value(*i)).fold(0, |m, i| m | 1 << i),
        folded: Default::default(),
    };
    super::live::made(super::live::Kind::Builtin);
    let m = Arc::new(Made { b, _sig: sig });
    made.insert(key, Arc::downgrade(&m));
    BuiltinRef::made(m)
}

/// The Rust code of the built-in function `sig`, registered by its full name.
pub(crate) fn implementation(sig: &'static Sig) -> Option<Impl> {
    super::registry::installed().implementation(sig)
}

/// The value of a call of `b` where it is computed before the run: `b` is `@pure`, has no
/// parameters and gives the type of the literals of its result's carrier, which the literal
/// then has too.
pub(crate) fn constant(b: &Builtin) -> Option<Lit> {
    let s = b.sig;
    if !s.pure || !s.params.is_empty() || s.last.is_some() {
        return None;
    }
    b.folded
        .get_or_init(|| {
            let literal = |t: &Ty| matches!(t, Ty::Foreign(e, _) if super::types::Spelling::of(e.ty().carrier).and_then(super::types::Spelling::ty) == Some(t));
            match &b.imp {
                Impl::Native(f) if literal(&s.result) => alone(f, Value::Nothing).ok().and_then(|v| Lit::of(v).ok()),
                _ => None,
            }
        })
        .clone()
}

/// The native function `f` run on `x` without arguments, outside a program.
pub(crate) fn alone(f: &NativeFn, x: Value) -> Result<Value, Error> {
    thread_local! {
        static NONE: super::program::Compiled = super::program::Compiled::default();
    }
    NONE.with(|p| f.call(&Call::new(&super::compile::NO_SITE, &[], &Run::new(p, super::run::DEFAULT_MAX_DEPTH)), Last::Own(x)))
}

/// The text of the literal `l` in source: a string quoted; an integer as the `show` of the type
/// declared `@integers` writes it.
pub(crate) fn literal_text(l: &Lit) -> String {
    let n = match l {
        Lit::Str(t) => return super::lexer::quoted(t),
        Lit::Word(n) => *n,
    };
    let shown = super::types::Spelling::Integers.ty().and_then(super::traits::show_native).and_then(|f| match alone(&f, Value::Word(n)) {
        Ok(Value::Str(s)) => Some(s.to_string()),
        _ => None,
    });
    shown.unwrap_or_else(|| n.to_string())
}

/// The step a built-in function `name` called without arguments is.
pub fn resolve(name: &str) -> Option<Pipe> {
    let b = builtin(name).filter(|b| !matches!(b.imp, Impl::Missing) && !b.sig.required())?;
    Some(Pipe::App(Fun::Builtin(b), Vec::new().into()))
}

/// The word `v` holds, where the check made it a value of a type carried as one.
pub(crate) fn word_of(v: &Value) -> u64 {
    match v {
        Value::Word(n) => *n,
        v => unreachable!("{} is no word, which the check rules out", shown(v)),
    }
}

/// The value `v` as the implementations of `show` that are structural write it: a word in
/// decimal, a text as it is, a list as `[a, b, ...]`, an element as its type shows it, a tuple
/// as `(a, b, ...)`, a value of a sum as its tag or `(TAG VALUE)`.
pub(crate) fn shown(v: &Value) -> String {
    match v {
        Value::Word(n) => n.to_string(),
        Value::Seq(g) => format!("[{}]", g.iter().map(shown).collect::<Vec<_>>().join(", ")),
        Value::Obj(o) => o.show(),
        Value::Nothing => unreachable!("no value is shown"),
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
