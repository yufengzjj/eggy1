//! Traits (`tenon-lang/docs/traits.md`): the items `(trait ...)` and `(impl ...)`, the methods as
//! functions of their module, the constraints of signatures, how they are settled once a source
//! is read (`solve`), and the dictionaries a run passes to the functions with constraints.

use crate::sema::ast::{Cell, Pipe};
use crate::host::builtins::Impl;
use crate::error::Error;
use crate::parse::lexer::{Tok, Token};
use crate::host::rep::Carrier;
use crate::interp::eval::{Run, Last, Steps, Value};
use crate::parse::source::{Written, shown};
use crate::sym::{Full, Sym};
use crate::types::{Param, Rep, Sig, Ty};
use std::rc::Rc;
use std::sync::{Arc, OnceLock, RwLock};

/// The operands of a method on words a dictionary calls it with on the stack, at most.
const WORDS: usize = 8;

/// A trait: its methods, each a function of its module whose signature has the constraint
/// `a: NAME` on its variable 0, the trait's parameter.
pub struct Trait {
    pub name: Sym,
    pub module: Sym,
    pub letter: char,
    pub methods: Vec<crate::host::builtins::BuiltinRef>,
    pub item: Written,
    pub seq: u64,
    /// The role its attribute gives it (`Core::of`).
    pub core: Option<Core>,
    /// The Rust trait its `@rust PATH` declares, which the host functions it constrains take
    /// dictionaries of (`tenon-lang/docs/host.md` 3), and the Rust name of each method.
    pub rust: Option<RustTrait>,
}

/// The Rust trait a registered source declares for a trait: its path and its methods' names.
#[derive(Clone, Debug)]
pub struct RustTrait {
    pub path: Sym,
    pub methods: Vec<Sym>,
}

/// The roles a registered source gives a trait by an attribute: `@equality` (its method `==`
/// compares, as `distinct` does), `@order` (its methods `<` and `<=`) and `@display` (its method
/// writes a value for `print` and the program's value). Tuples have them by a rule of the language, and
/// `@derive` makes them for an alias.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Core {
    Eq,
    Ord,
    Show,
}

impl Core {
    const NAMES: [(Core, &'static str); 3] = [(Core::Eq, "equality"), (Core::Ord, "order"), (Core::Show, "display")];

    /// The role the attributes `attrs` of the trait `name` give it.
    fn of(attrs: &[Sym], name: &str) -> Result<Option<Core>, String> {
        let mut out = None;
        for a in attrs {
            let Some((c, _)) = Core::NAMES.iter().find(|(_, n)| *a == *n) else {
                let known: Vec<String> = Core::NAMES.iter().map(|(_, n)| format!("@{n}")).collect();
                return Err(format!("unknown attribute @{a}; known: {}", known.join(" ")));
            };
            if let Some(o) = out.replace(*c) {
                return Err(format!("trait {name} has one role; found @{} and @{a}", o.name()));
            }
        }
        Ok(out)
    }

    fn name(self) -> &'static str {
        Core::NAMES.iter().find(|(c, _)| *c == self).map(|(_, n)| *n).unwrap()
    }

    /// Whether `sigs` are the methods a trait of this role has: for `@equality` one operator on
    /// two values of its type giving a type carried as `word`, for `@order` two such (before,
    /// and before or equal), for `@display` one function of a value of its type giving a type
    /// carried as `str`.
    fn fits(self, sigs: &[Sig]) -> bool {
        let a = Ty::Var(0);
        let compares = |s: &Sig| s.last.is_none() && s.params.len() == 2 && s.params.iter().all(|p| p.ty == a) && s.result.carrier() == Some(Carrier::Word);
        match (self, sigs) {
            (Core::Eq, [s]) => compares(s),
            (Core::Ord, [s, t]) => compares(s) && compares(t),
            (Core::Show, [s]) => s.params.is_empty() && s.last.as_ref().is_some_and(|p| p.ty == a) && s.result.carrier() == Some(Carrier::Str),
            _ => false,
        }
    }
}

impl Trait {
    pub fn full(&self) -> String {
        self.full_name().to_string()
    }

    pub fn full_name(&self) -> Full {
        Full::new(self.module, self.name)
    }

    /// The trait as the parse under way writes its name.
    pub fn shown(&self) -> String {
        crate::parse::names::with(|s| s.shown_trait(self.full_name()))
    }
}

impl std::fmt::Debug for Trait {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str(&self.full())
    }
}

impl PartialEq for Trait {
    fn eq(&self, o: &Trait) -> bool {
        self.module == o.module && self.name == o.name
    }
}

/// The constraints of a signature: each variable and the trait it needs an implementation of,
/// by variable and then by the trait's full name.
pub type Wheres = Vec<(u32, Arc<Trait>)>;

/// `ws` in their order: by variable, then by the trait's full name.
pub fn sorted(mut ws: Wheres) -> Wheres {
    ws.sort_by(|(a, s), (b, t)| a.cmp(b).then_with(|| s.full_name().cmp_dotted(t.full_name())));
    ws.dedup_by(|(a, s), (b, t)| a == b && s == t);
    ws
}

/// The constraints of a `def`, which a source settles once it is read; shared by the copies of
/// the definition.
#[derive(Clone, Default)]
pub struct WhereCell(Arc<RwLock<Wheres>>, Arc<std::sync::atomic::AtomicBool>);

impl WhereCell {
    pub fn get(&self) -> Wheres {
        self.0.read().map(|w| w.clone()).unwrap_or_default()
    }

    pub fn set(&self, w: Wheres) {
        if let Ok(mut s) = self.0.write() {
            *s = w;
        }
    }

    /// Whether its source has yet to settle it.
    pub(crate) fn pending(&self) -> bool {
        self.1.load(std::sync::atomic::Ordering::Relaxed)
    }

    pub(crate) fn set_pending(&self, pending: bool) {
        self.1.store(pending, std::sync::atomic::Ordering::Relaxed);
    }
}

impl std::fmt::Debug for WhereCell {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "{:?}", self.get())
    }
}

impl PartialEq for WhereCell {
    fn eq(&self, o: &WhereCell) -> bool {
        Arc::ptr_eq(&self.0, &o.0) || self.get() == o.get()
    }
}

/// The implementations of every module read, in the order read, and the places of each trait's.
#[derive(Clone, Default)]
pub(crate) struct Impls {
    all: Vec<Arc<ImplDef>>,
    by_trait: crate::hash::FastMap<Full, Vec<u32>>,
}

impl PartialEq for Impls {
    fn eq(&self, o: &Impls) -> bool {
        self.all == o.all
    }
}

impl std::fmt::Debug for Impls {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.all.fmt(f)
    }
}

impl Impls {
    pub(crate) fn push(&mut self, i: Arc<ImplDef>) {
        self.by_trait.entry(Full::new(i.tr.module, i.tr.name)).or_default().push(self.all.len() as u32);
        self.all.push(i);
    }

    pub(crate) fn iter(&self) -> std::slice::Iter<'_, Arc<ImplDef>> {
        self.all.iter()
    }

    /// The implementations of `t`, in the order read.
    pub(crate) fn of<'a>(&'a self, t: &Trait) -> impl Iterator<Item = &'a Arc<ImplDef>> {
        self.by_trait.get(&Full::new(t.module, t.name)).into_iter().flatten().map(|k| &self.all[*k as usize])
    }
}

/// An implementation `(impl (TRAIT TYPE) ...)`: the type with its letters as variables 0, 1,
/// ..., and a method for each of the trait's.
pub struct ImplDef {
    pub tr: Arc<Trait>,
    pub module: Sym,
    pub head: Ty,
    pub letters: Vec<char>,
    /// Its methods, read where `lazy` waits until a run or a lowering first asks for one.
    methods: OnceLock<Vec<Method>>,
    lazy: Option<Box<Lazy>>,
    pub item: Written,
    pub seq: u64,
    /// The constraints on the letters the methods need, settled with the source it is in.
    context: WhereCell,
    /// Made by `@derive` on the alias of its type.
    pub derived: bool,
    /// Written `@structural`: its `extern` method compares or writes as the carrier does.
    marked: bool,
    structural: OnceLock<bool>,
    _count: crate::interp::live::Counted,
}

/// The methods `extern` of an implementation in a registered source, kept to be read when one
/// is first asked for: the item's tokens and text, the `extern` items `install` read of it, for
/// each method of the trait the place of its part and of its `extern`, and the names seen where
/// the item stands, which its types are read with.
struct Lazy {
    item: &'static str,
    toks: &'static [Token<'static>],
    externs: &'static [crate::parse::reader::ExternHead],
    picks: Vec<(usize, usize)>,
    head_text: Sym,
    own: Sym,
    space: crate::parse::names::Space,
}

/// The implementations whose methods are not read yet (`Lazy`).
static LAZY: std::sync::Mutex<Vec<Arc<ImplDef>>> = std::sync::Mutex::new(Vec::new());

/// Reads the methods of every implementation that waits; the first error of one.
pub(crate) fn read_all() -> Result<(), String> {
    let waiting = std::mem::take(&mut *LAZY.lock().unwrap_or_else(|e| e.into_inner()));
    for i in waiting {
        if let (None, Some(l)) = (i.methods.get(), &i.lazy) {
            let read = i.read_lazy(l).map_err(|e| format!("{}: {e}", shown(l.item)))?;
            let _ = i.methods.set(read);
        }
    }
    Ok(())
}

/// How a method of an implementation runs.
pub(crate) enum Method {
    /// A `def`: `call` is a call of it whose cell holds the dictionaries of the implementation's
    /// context its constraints are (`vars` maps the variables of its signature to the letters).
    Def { def: Arc<crate::sema::defs::Def>, vars: Vec<u32>, call: Pipe },
    /// An `extern`: its declaration, its constraints on the letters.
    Extern { sig: &'static Sig, imp: Impl },
    /// The method of `eq` or `show` that `@derive` makes, by each tag and the type it carries:
    /// it runs the implementation for that type, which `recipes` gives by the tag's place once
    /// the source is settled.
    Derived { tags: Vec<(Sym, Option<Ty>)>, recipes: OnceLock<Vec<Option<DictSrc>>> },
}

impl ImplDef {
    /// Its methods, in the order of its trait's.
    pub(crate) fn methods(&self) -> &[Method] {
        self.methods.get_or_init(|| {
            let l = self.lazy.as_ref().expect("an implementation without its methods reads them later");
            self.read_lazy(l).unwrap_or_else(|e| panic!("{}: {e}", shown(l.item)))
        })
    }

    fn read_lazy(&self, l: &Lazy) -> Result<Vec<Method>, String> {
        let parts = inner_tokens(l.toks, 1);
        let texts = std::cell::OnceCell::new();
        let text = |j: usize| texts.get_or_init(|| inner_items(l.item, 1))[j];
        let mut names = crate::interp::vars::Parsed::default();
        names.space = l.space.clone();
        crate::interp::vars::parsing(&mut names, || {
            let picks = l.picks.iter().zip(&self.tr.methods);
            picks.enumerate().map(|(k, (&(j, _), b))| extern_method(|| text(j), parts[j], l.item, &b.sig, &self.head, &self.letters, &self.tr, l.head_text, &l.own, (self.seq, k))).collect()
        })
    }

    /// Its context: what the methods need of the types its letters stand for.
    pub fn context(&self) -> Wheres {
        self.context.get()
    }

    /// The context the methods need now, as far as their constraints are settled.
    fn needs(&self) -> Result<Wheres, String> {
        let mut out = Vec::new();
        if let (None, Some(l)) = (self.methods.get(), &self.lazy) {
            for &(_, e) in &l.picks {
                for (v, ts) in &l.externs[e].wheres {
                    let Some(k) = self.letters.iter().position(|c| v.len() == 1 && v.starts_with(*c)) else { return Err(format!("unknown type {v} in {}", shown(l.item))) };
                    for t in ts {
                        out.push((k as u32, lookup(*t)?.ok_or_else(|| format!("unknown trait {t}"))?));
                    }
                }
            }
            return Ok(sorted(out));
        }
        for m in self.methods() {
            match m {
                Method::Def { def, vars, .. } => out.extend(def.wheres.get().into_iter().map(|(k, t)| (vars[k as usize], t))),
                Method::Extern { sig, .. } => out.extend(sig.wheres.iter().cloned()),
                Method::Derived { tags, .. } => {
                    let who = Deriving(&self.tr, &self.head);
                    tags.iter().filter_map(|(_, c)| c.as_ref()).try_for_each(|c| need(&self.tr, c, &mut out, &who))?;
                }
            }
        }
        Ok(sorted(out))
    }

    /// Whether its method does what `Value::same` or `builtins::shown` does where the
    /// implementations for its letters do: one its source writes `@structural`, or one `@derive`
    /// makes whose tags carry such types.
    pub fn structural(self: &Arc<ImplDef>) -> bool {
        let mut seen = Vec::new();
        let b = self.structural_with(&mut seen);
        if b {
            seen.iter().for_each(|i| _ = i.structural.set(true));
        }
        b
    }

    /// `structural`, the implementations of `seen` taken as structural: a derived one may carry
    /// itself. Where the walk from the first gives true, every one it met is structural.
    fn structural_with(self: &Arc<ImplDef>, seen: &mut Vec<Arc<ImplDef>>) -> bool {
        if let Some(b) = self.structural.get() {
            return *b;
        }
        if seen.iter().any(|i| Arc::ptr_eq(i, self)) {
            return true;
        }
        seen.push(self.clone());
        if self.methods.get().is_none() && self.lazy.is_some() {
            let b = self.marked && self.tr.methods.len() == 1;
            let _ = self.structural.set(b);
            return b;
        }
        let b = match self.methods() {
            [Method::Extern { .. }] => self.marked,
            [Method::Derived { recipes, .. }] => recipes.get().is_some_and(|rs| rs.iter().flatten().all(|r| r.structural_with(seen))),
            _ => false,
        };
        if !b {
            let _ = self.structural.set(false);
        }
        b
    }
}

impl std::fmt::Debug for ImplDef {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "{} in {}", shown(self.item.as_str()), self.module)
    }
}

impl PartialEq for ImplDef {
    fn eq(&self, o: &ImplDef) -> bool {
        self.tr == o.tr && self.module == o.module && self.item == o.item
    }
}

/// The implementation a run passes for a constraint, with the dictionaries of its context; for
/// a tuple, the language's rule with those of its positions.
#[derive(Clone)]
pub struct Dict(Arc<DictBody>);

struct DictBody {
    tr: Arc<Trait>,
    imp: ImplRef,
    subs: Arc<[Dict]>,
    structural: OnceLock<bool>,
}

impl Dict {
    fn of(tr: Arc<Trait>, imp: ImplRef, subs: Arc<[Dict]>) -> Dict {
        Dict(Arc::new(DictBody { tr, imp, subs, structural: OnceLock::new() }))
    }

    /// Whether `Value::same` compares as its `==` does, or `builtins::shown` writes as its `show`
    /// does.
    pub fn structural(&self) -> bool {
        *self.0.structural.get_or_init(|| crate::interp::eval::deep(|| self.0.imp.get().as_ref().is_none_or(ImplDef::structural) && self.0.subs.iter().all(Dict::structural)))
    }

    fn structural_with(&self, seen: &mut Vec<Arc<ImplDef>>) -> bool {
        if let Some(b) = self.0.structural.get() {
            return *b;
        }
        crate::interp::eval::deep(|| self.0.imp.get().is_none_or(|i| i.structural_with(seen)) && self.0.subs.iter().all(|d| d.structural_with(seen)))
    }

    /// The method `m` of its trait on the values `vals` (function values for its function
    /// parameters) and `last`, in the run of `env`.
    pub(crate) fn run(&self, m: usize, vals: &[Value], last: Last, env: &Run) -> Steps {
        if crate::interp::eval::run_low() {
            return crate::interp::eval::on_new_stack(|| self.run(m, vals, last, env));
        }
        let Some(imp) = &self.0.imp.get() else {
            return match self.0.tr.core {
                Some(Core::Eq) => Ok(Value::Word(self.tuple_eq(env, &vals[0], last.get())? as u64)),
                Some(Core::Ord) => Ok(Value::Word(self.tuple_before(env, &vals[0], last.get(), m == 1)? as u64)),
                _ => Ok(Value::Str(Rc::new(self.tuple_show(env, last.get())?.into()))),
            };
        };
        match &imp.methods()[m] {
            Method::Def { .. } => crate::interp::exec::run_method(env, self, m, vals, last.value()),
            Method::Extern { sig, imp: run } => {
                let ctx = imp.context();
                let mine: Arc<[Dict]> = sig.wheres.iter().map(|w| self.0.subs[ctx.iter().position(|c| c == w).expect("a constraint of the context")].clone()).collect();
                match run {
                    Impl::Native(f) if mine.is_empty() => match f.words() {
                        Some(w) if vals.len() < WORDS => {
                            let mut ws = [0; WORDS];
                            for (k, v) in vals.iter().chain([last.get()]).enumerate() {
                                ws[k] = crate::host::rep::word(v);
                            }
                            (w.call)(&ws[..=vals.len()]).map(Value::Word)
                        }
                        _ => crate::interp::exec::call_native(f, env, vals, last),
                    },
                    Impl::Native(f) => env.with_state(std::rc::Rc::new(WhereDicts(mine)), || crate::interp::exec::call_native(f, env, vals, last)),
                    Impl::Declared => Err(Error::new(format!("{} is declared without code, which a program read to be lowered does not run", sig.name))),
                    _ => unreachable!("an extern method is native"),
                }
            }
            Method::Derived { tags, recipes } => {
                let recipes = recipes.get().expect("the recipes of a settled source");
                let carried = |t: Sym| {
                    let k = tags.iter().position(|(id, _)| *id == t).expect("a tag of the sum");
                    recipes[k].as_ref().expect("a tag that carries a value").get(Some(&self.0.subs))
                };
                match self.0.tr.core {
                    Some(Core::Eq) => Ok(Value::Word(match (&vals[0], last.get()) {
                        (Value::Sum(s, x), Value::Sum(t, y)) if s == t => match (x, y) {
                            (Some(x), Some(y)) => carried(*s).eq(env, x, y)?,
                            _ => true,
                        },
                        _ => false,
                    } as u64)),
                    Some(Core::Ord) => Ok(Value::Word(match (&vals[0], last.get()) {
                        (Value::Sum(s, Some(x)), Value::Sum(t, Some(y))) if s == t && m == 1 => carried(*s).le(env, x, y)?,
                        (Value::Sum(s, Some(x)), Value::Sum(t, Some(y))) if s == t => carried(*s).lt(env, x, y)?,
                        (Value::Sum(s, _), Value::Sum(t, _)) if s == t => m == 1,
                        (Value::Sum(s, _), Value::Sum(t, _)) => s.as_str() < t.as_str(),
                        _ => false,
                    } as u64)),
                    _ => Ok(Value::Str(Rc::new(match last.get() {
                        Value::Sum(t, None) => t.to_string(),
                        Value::Sum(t, Some(v)) => format!("({t} {})", carried(*t).show(env, v)?),
                        v => unreachable!("a derived show of a sum, not {}", crate::host::builtins::shown(v)),
                    }
                    .into()))),
                }
            }
        }
    }

    fn tuple_eq(&self, env: &Run, x: &Value, y: &Value) -> Result<bool, Error> {
        match (x, y) {
            (Value::Tuple(a), Value::Tuple(b)) => {
                for ((d, a), b) in self.0.subs.iter().zip(a.iter()).zip(b.iter()) {
                    if !d.eq(env, a, b)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    /// Whether the tuple `x` comes before `y`, or with `or_equal` before or equal to it: by its
    /// first position, then by the next where those are equal, each by the dictionary of `ord`
    /// of its position; positions neither before, after nor equal (NaN) end it with 0.
    fn tuple_before(&self, env: &Run, x: &Value, y: &Value, or_equal: bool) -> Result<bool, Error> {
        if let (Value::Tuple(a), Value::Tuple(b)) = (x, y) {
            for ((d, a), b) in self.0.subs.iter().zip(a.iter()).zip(b.iter()) {
                if d.lt(env, a, b)? {
                    return Ok(true);
                }
                if !d.le(env, a, b)? {
                    return Ok(false);
                }
            }
        }
        Ok(or_equal)
    }

    fn tuple_show(&self, env: &Run, x: &Value) -> Result<String, Error> {
        match x {
            Value::Tuple(vs) => Ok(format!("({})", self.0.subs.iter().zip(vs.iter()).map(|(d, v)| d.show(env, v)).collect::<Result<Vec<_>, _>>()?.join(", "))),
            v => unreachable!("a tuple, not {}", crate::host::builtins::shown(v)),
        }
    }

    /// The method `m` of its trait on the values `vals` and `last`, called from Rust.
    #[cfg(test)]
    pub fn call(&self, m: usize, vals: Vec<Value>, last: Value, env: &Run) -> Steps {
        self.run(m, &vals, Last::Own(last), env)
    }

    /// `x == y` by this dictionary of `eq`.
    pub fn eq(&self, env: &Run, x: &Value, y: &Value) -> Result<bool, Error> {
        if self.structural() {
            return Ok(x.same(y));
        }
        Ok(crate::host::rep::word(&self.run(0, std::slice::from_ref(x), Last::Ref(y), env)?) != 0)
    }

    /// `x < y` by this dictionary of `ord`.
    pub fn lt(&self, env: &Run, x: &Value, y: &Value) -> Result<bool, Error> {
        Ok(crate::host::rep::word(&self.run(0, std::slice::from_ref(x), Last::Ref(y), env)?) != 0)
    }

    /// `x <= y` by this dictionary of `ord`.
    pub fn le(&self, env: &Run, x: &Value, y: &Value) -> Result<bool, Error> {
        Ok(crate::host::rep::word(&self.run(1, std::slice::from_ref(x), Last::Ref(y), env)?) != 0)
    }

    /// `x` as this dictionary of `show` writes it.
    pub fn show(&self, env: &Run, x: &Value) -> Result<String, Error> {
        if self.structural() {
            return Ok(crate::host::builtins::shown(x));
        }
        match self.run(0, &[], Last::Ref(x), env)? {
            Value::Str(t) => Ok(t.to_string()),
            v => unreachable!("show gives a text, not {}", crate::host::builtins::shown(&v)),
        }
    }
}

impl Dict {
    /// The method `m` of its trait on the values `vals` and `last`, as a host function's
    /// dictionary calls it (`RunDict`): `==` of a structural `eq` is `Value::same`, `show` of a
    /// structural one `builtins::shown`.
    pub(crate) fn apply(&self, m: usize, vals: &[Value], last: &Value, env: &Run) -> Steps {
        if self.structural() {
            match self.0.tr.core {
                Some(Core::Eq) => return Ok(Value::Word(vals[0].same(last) as u64)),
                Some(Core::Show) => return Ok(Value::Str(Rc::new(crate::host::builtins::shown(last).into()))),
                _ => {}
            }
        }
        self.run(m, vals, Last::Ref(last), env)
    }
}

/// The dictionaries of the constraints of the native function that runs, by its `where`.
pub(crate) struct WhereDicts(pub(crate) Arc<[Dict]>);

/// How a call gets the dictionary of one constraint: made before the run, the run's own at a
/// position, or an implementation of the trait (none for a tuple, by the language's rule) with
/// dictionaries got so.
pub enum DictSrc {
    Built(Dict),
    Slot(u32),
    Impl(Arc<Trait>, ImplRef, Box<[DictSrc]>),
}

/// The implementation a dictionary runs (none for a tuple's), held by the program that has it:
/// one held here would hold itself through the cells of its methods' bodies.
#[derive(Clone)]
pub struct ImplRef(Option<std::sync::Weak<ImplDef>>);

impl ImplRef {
    fn of(i: Option<&Arc<ImplDef>>) -> ImplRef {
        ImplRef(i.map(Arc::downgrade))
    }

    fn get(&self) -> Option<Arc<ImplDef>> {
        self.0.as_ref().map(|w| w.upgrade().expect("an implementation of a program that is held"))
    }

    fn same(&self, other: &ImplRef) -> bool {
        match (&self.0, &other.0) {
            (Some(a), Some(b)) => std::sync::Weak::ptr_eq(a, b),
            (a, b) => a.is_none() && b.is_none(),
        }
    }
}

impl Dict {
    /// The dictionary of `tr` by the implementation `imp` (none for a tuple's), the dictionaries
    /// of its context `subs`.
    pub(crate) fn make(tr: Arc<Trait>, imp: Option<&Arc<ImplDef>>, subs: Arc<[Dict]>) -> Dict {
        Dict::of(tr, ImplRef::of(imp), subs)
    }

    /// Its trait, its implementation (none for a tuple's) and the dictionaries of its context.
    pub(crate) fn parts(&self) -> (&Arc<Trait>, Option<Arc<ImplDef>>, &Arc<[Dict]>) {
        (&self.0.tr, self.0.imp.get(), &self.0.subs)
    }

    /// The type it is a dictionary for, as far as its implementations and theirs tell: a letter
    /// of an implementation no constraint of its context names is `Nothing`.
    pub(crate) fn ty(&self) -> Ty {
        crate::interp::eval::deep(|| match self.0.imp.get() {
            Some(i) => {
                let ls = i.letter_tys(&self.0.subs);
                i.head.map_vars(&mut |k| ls.get(k as usize).cloned().unwrap_or(Ty::Nothing))
            }
            None => Ty::Tuple(self.0.subs.iter().map(Dict::ty).collect()),
        })
    }

    /// The types the variables of the method `m` stand for where it is a `def` of its
    /// implementation (`Method::Def::vars`), `Nothing` where the implementation does not tell.
    pub(crate) fn method_types(&self, m: usize) -> Vec<Ty> {
        let Some(i) = self.0.imp.get() else { return Vec::new() };
        let Method::Def { vars, .. } = &i.methods()[m] else { return Vec::new() };
        let ls = i.letter_tys(&self.0.subs);
        vars.iter().map(|l| ls.get(*l as usize).cloned().unwrap_or(Ty::Nothing)).collect()
    }
}

impl PartialEq for Dict {
    fn eq(&self, other: &Dict) -> bool {
        Arc::ptr_eq(&self.0, &other.0) || (Arc::ptr_eq(&self.0.tr, &other.0.tr) && self.0.imp.same(&other.0.imp) && self.0.subs == other.0.subs)
    }
}

impl Eq for Dict {}

impl std::hash::Hash for Dict {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        Arc::as_ptr(&self.0.tr).hash(h);
        self.0.imp.0.as_ref().map(std::sync::Weak::as_ptr).hash(h);
        self.0.subs.hash(h);
    }
}

impl ImplDef {
    /// The type each letter stands for, given the dictionaries `subs` of its context: that of
    /// the first constraint on it, else `Nothing`.
    fn letter_tys(&self, subs: &[Dict]) -> Vec<Ty> {
        let mut out: Vec<Option<Ty>> = vec![None; self.letters.len()];
        for ((l, _), d) in self.context().iter().zip(subs) {
            if let Some(t) = out.get_mut(*l as usize).filter(|t| t.is_none()) {
                *t = Some(d.ty());
            }
        }
        out.into_iter().map(|t| t.unwrap_or(Ty::Nothing)).collect()
    }
}

impl ImplRef {
    /// The implementation; none for a tuple's.
    pub(crate) fn imp(&self) -> Option<Arc<ImplDef>> {
        self.get()
    }
}

impl DictSrc {
    /// The dictionary, `run` the dictionaries of the run the call is in.
    pub fn get(&self, run: Option<&[Dict]>) -> Dict {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.get(run));
        }
        match self {
            DictSrc::Built(d) => d.clone(),
            DictSrc::Slot(i) => run.expect("the dictionaries of the run")[*i as usize].clone(),
            DictSrc::Impl(t, i, subs) => Dict::of(t.clone(), i.clone(), subs.iter().map(|s| s.get(run)).collect()),
        }
    }

    /// Whether it reads the run's dictionaries.
    pub fn reads_run(&self) -> bool {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.reads_run());
        }
        match self {
            DictSrc::Built(_) => false,
            DictSrc::Slot(_) => true,
            DictSrc::Impl(_, _, subs) => subs.iter().any(DictSrc::reads_run),
        }
    }

    /// Whether the dictionary it gives is structural where those of the run's constraints are,
    /// the implementations of `seen` taken as structural.
    fn structural_with(&self, seen: &mut Vec<Arc<ImplDef>>) -> bool {
        crate::interp::eval::deep(|| match self {
            DictSrc::Slot(_) => true,
            DictSrc::Built(d) => d.structural_with(seen),
            DictSrc::Impl(_, i, subs) => i.get().is_none_or(|i| i.structural_with(seen)) && subs.iter().all(|s| s.structural_with(seen)),
        })
    }
}

/// The variables of an obligation past this one are not of the signature: a type nothing tells.
pub(crate) const FREE: u32 = 1 << 24;

/// What an obligation needs: an implementation of a trait for its one type, or those a `def`'s
/// constraints need for the types its variables stand for.
#[derive(Clone)]
pub(crate) enum Want {
    Trait(Arc<Trait>),
    /// `eq` for a comparison `==`, whose cell holds no dictionary where it is structural: the
    /// run compares by `Value::same` then.
    Compare,
    Def(WhereCell),
}

/// A need of a call (`cell`, of the function `who`), its types in the variables of the signature
/// of the function it is in (past `FREE` those of no variable of it).
#[derive(Clone)]
pub(crate) struct Ob {
    pub(crate) want: Want,
    pub(crate) args: Vec<Ty>,
    pub(crate) cell: Cell,
    pub(crate) who: crate::sema::infer::Who,
}

/// A function whose constraints a source settles: what it is for errors, its constraints, the
/// needs of its calls, and the constraints of the definition it replaces.
#[derive(Clone)]
pub(crate) struct Owner {
    pub(crate) what: String,
    pub(crate) wheres: WhereCell,
    pub(crate) obs: Vec<Ob>,
    pub(crate) before: Option<(WhereCell, Sig, Sig)>,
}

/// Settles the constraints of the functions `owners` and the contexts of the implementations
/// `impls` read with them: the least ones their needs hold with; then writes the dictionaries
/// each call passes.
pub(crate) fn solve(owners: &[Owner], impls: &[Arc<ImplDef>]) -> Result<(), String> {
    loop {
        let mut changed = false;
        for i in impls {
            let w = i.needs()?;
            if w != i.context() {
                i.context.set(w);
                changed = true;
            }
        }
        for o in owners {
            let mut set = Vec::new();
            for ob in &o.obs {
                needs(ob, &mut set).map_err(|e| at(o, e))?;
            }
            let set = sorted(set);
            if set != o.wheres.get() {
                o.wheres.set(set);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    for o in owners {
        if let Some((before, old, new)) = &o.before {
            let (was, now) = (before.get(), o.wheres.get());
            if now.iter().any(|w| !was.contains(w)) {
                let new = Sig { wheres: now, ..new.clone() };
                return Err(at(o, format!("{} is defined before as {old}; a later definition replaces it only with the same signature, not {new}", old.name)));
            }
            o.wheres.set(was);
        }
    }
    for i in impls.iter().filter(|i| i.lazy.is_none()) {
        for m in i.methods() {
            match m {
                Method::Def { def, vars, call: Pipe::App(_, args), .. } => {
                    let ctx = i.context();
                    let srcs: Arc<[DictSrc]> = def.wheres.get().iter().map(|(k, t)| DictSrc::Slot(ctx.iter().position(|(j, s)| *j == vars[*k as usize] && s == t).expect("a constraint of the context") as u32)).collect();
                    if !srcs.is_empty() {
                        args.cell.set_dicts(srcs);
                    }
                }
                Method::Derived { tags, recipes } => {
                    let who = Deriving(&i.tr, &i.head);
                    let made = tags.iter().map(|(_, c)| c.as_ref().map(|c| src(&i.tr, c, &i.context(), &who)).transpose()).collect::<Result<Vec<_>, _>>()?;
                    let _ = recipes.set(made);
                }
                _ => {}
            }
        }
    }
    for o in owners {
        write(&o.obs, &o.wheres.get()).map_err(|e| at(o, e))?;
    }
    Ok(())
}

/// `solve` for the messages of a source whose reading failed: the constraints its needs give as
/// far as they hold, each kept once found; nothing reported, no dictionaries written.
pub(crate) fn settle(owners: &[Owner], impls: &[Arc<ImplDef>]) -> Result<(), String> {
    let grow = |cell: &WhereCell, found: Wheres| {
        let all = sorted(cell.get().into_iter().chain(found).collect());
        let changed = all != cell.get();
        cell.set(all);
        changed
    };
    loop {
        let mut changed = false;
        for i in impls {
            if let Ok(w) = i.needs() {
                changed |= grow(&i.context, w);
            }
        }
        for o in owners {
            let mut set = Vec::new();
            for ob in &o.obs {
                let _ = needs(ob, &mut set);
            }
            changed |= grow(&o.wheres, set);
        }
        if !changed {
            break;
        }
    }
    for (before, now) in owners.iter().filter_map(|o| Some((&o.before.as_ref()?.0, &o.wheres))) {
        let was = before.get();
        if now.get().iter().all(|w| was.contains(w)) {
            now.set(was);
        }
    }
    Ok(())
}

fn at(o: &Owner, e: String) -> String {
    match o.what.is_empty() {
        true => e,
        false => format!("{}: {e}", o.what),
    }
}

/// The dictionaries of each call of `obs`, the run's constraints `wheres`.
fn write(obs: &[Ob], wheres: &Wheres) -> Result<(), String> {
    let mut cells: Vec<(Cell, Vec<DictSrc>)> = Vec::new();
    let mut at: crate::hash::FastMap<usize, usize> = Default::default();
    for ob in obs {
        let srcs = match &ob.want {
            Want::Trait(t) => vec![src(t, &ob.args[0], wheres, &ob.who)?],
            Want::Compare => match src(&core_for(Core::Eq, &ob.who)?, &ob.args[0], wheres, &ob.who)? {
                DictSrc::Built(d) if d.structural() => {
                    ob.cell.set_compares_structurally();
                    Vec::new()
                }
                s => vec![s],
            },
            Want::Def(w) => w.get().iter().map(|(k, t)| src(t, &ob.args[*k as usize], wheres, &ob.who)).collect::<Result<_, _>>()?,
        };
        if srcs.is_empty() {
            continue;
        }
        match at.get(&ob.cell.addr()) {
            Some(&i) => cells[i].1.extend(srcs),
            None => {
                at.insert(ob.cell.addr(), cells.len());
                cells.push((ob.cell.clone(), srcs));
            }
        }
    }
    for (c, srcs) in cells {
        c.set_dicts(srcs.into());
    }
    Ok(())
}

/// How a call in a run with the constraints `wheres` gets the dictionary of `t` for `ty`.
fn src(t: &Arc<Trait>, ty: &Ty, wheres: &Wheres, who: &(impl std::fmt::Display + ?Sized)) -> Result<DictSrc, String> {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| src(t, ty, wheres, who));
    }
    if let Ty::Var(k) = ty {
        return wheres.iter().position(|(j, s)| j == k && s == t).map(|i| DictSrc::Slot(i as u32)).ok_or_else(|| ambiguous(t, who));
    }
    let (imp, subs) = match ty {
        Ty::Tuple(ts) if t.core.is_some() => (None, ts.iter().map(|u| src(t, u, wheres, who)).collect::<Result<Vec<_>, _>>()?),
        _ => {
            let (imp, args) = find_for(t, ty, who)?;
            let subs = imp.context().iter().map(|(j, s)| src(s, letter(&args, *j, s, who)?, wheres, who)).collect::<Result<Vec<_>, _>>()?;
            (Some(imp), subs)
        }
    };
    let made = DictSrc::Impl(t.clone(), ImplRef::of(imp.as_ref()), subs.into());
    Ok(match made.reads_run() {
        true => made,
        false => DictSrc::Built(made.get(None)),
    })
}

/// Adds to `set` the constraints on the signature's variables the obligation `ob` needs.
fn needs(ob: &Ob, set: &mut Wheres) -> Result<(), String> {
    match &ob.want {
        Want::Trait(t) => need(t, &ob.args[0], set, &ob.who),
        Want::Compare => need(&core_for(Core::Eq, &ob.who)?, &ob.args[0], set, &ob.who),
        Want::Def(w) => w.get().iter().try_for_each(|(k, t)| need(t, &ob.args[*k as usize], set, &ob.who)),
    }
}

fn need(t: &Arc<Trait>, ty: &Ty, set: &mut Wheres, who: &(impl std::fmt::Display + ?Sized)) -> Result<(), String> {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| need(t, ty, set, who));
    }
    if let Ty::Var(k) = ty {
        if *k >= FREE {
            return Err(ambiguous(t, who));
        }
        set.push((*k, t.clone()));
        return Ok(());
    }
    if let (Ty::Tuple(ts), Some(_)) = (ty, t.core) {
        return ts.iter().try_for_each(|u| need(t, u, set, who));
    }
    let (imp, args) = find_for(t, ty, who)?;
    imp.context().iter().try_for_each(|(j, s)| need(s, letter(&args, *j, s, who)?, set, who))
}

/// The type the letter `j` of an implementation stands for (`find`), which needs `t`.
fn letter<'t>(args: &'t [Option<Ty>], j: u32, t: &Trait, who: &(impl std::fmt::Display + ?Sized)) -> Result<&'t Ty, String> {
    args[j as usize].as_ref().ok_or_else(|| ambiguous(t, who))
}

/// The trait `0` derived for the type `1`, as the errors of deriving it write it.
struct Deriving<'a>(&'a Trait, &'a Ty);

impl std::fmt::Display for Deriving<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "cannot derive {} for {}", self.0.shown(), pattern(self.1))
    }
}

fn ambiguous(t: &Trait, who: &(impl std::fmt::Display + ?Sized)) -> String {
    format!("{who} needs {} for a type nothing tells: write the type of a parameter, as in x:TYPE", t.shown())
}

/// The implementation of `t` for `ty` and the types its letters stand for there; the error
/// where there is none.
fn find_for(t: &Arc<Trait>, ty: &Ty, who: &(impl std::fmt::Display + ?Sized)) -> Result<(Arc<ImplDef>, Vec<Option<Ty>>), String> {
    if let Some(f) = find(t, ty) {
        return Ok(f);
    }
    let (tn, shown) = (t.shown(), ty.to_string());
    Err(match ty {
        Ty::Fn(_, r) if **r == Ty::Nothing => format!("{who}: a function without a result has no {tn}: function values have no impls"),
        Ty::Fn(..) => format!("{who}: {shown} has no {tn}: function values have no impls"),
        Ty::Tuple(_) => format!("{who}: {shown} has no {tn}: a tuple has no impls"),
        Ty::Sum(s) | Ty::Rec(s) if s.hint.0.is_none() => format!("{who}: {shown} has no {tn}: write (impl ({tn} ALIAS) ...) for an alias of it"),
        _ => format!("{who}: {shown} has no {tn}: write (impl ({tn} {}) ...)", pattern(ty)),
    })
}

/// The implementation of `t` for `ty` among those of the modules read, and the types its
/// letters stand for; `None` for a letter no part of `ty` fixes.
pub(crate) fn find(t: &Arc<Trait>, ty: &Ty) -> Option<(Arc<ImplDef>, Vec<Option<Ty>>)> {
    crate::parse::names::with(|s| {
        s.impls.of(t).find_map(|i| {
            let mut got = vec![None; i.letters.len()];
            matches(&i.head, ty, &mut got).then(|| (i.clone(), got))
        })
    })
}

/// Whether `ty` is `head` with its variables standing for the types `got` gives them.
fn matches(head: &Ty, ty: &Ty, got: &mut Vec<Option<Ty>>) -> bool {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| matches(head, ty, got));
    }
    match (head, ty) {
        (Ty::Var(k), t) => match &got[*k as usize] {
            Some(u) => u == t,
            None => {
                got[*k as usize] = Some(t.clone());
                true
            }
        },
        (Ty::Returned(a), Ty::Returned(b)) => matches(a, b, got),
        (Ty::Fn(a, b), Ty::Fn(c, d)) => matches(a, c, got) && matches(b, d, got),
        (Ty::Tuple(xs), Ty::Tuple(ys)) => xs.len() == ys.len() && xs.iter().zip(ys.iter()).all(|(x, y)| matches(x, y, got)),
        (Ty::Foreign(e, xs), Ty::Foreign(f, ys)) => e == f && xs.len() == ys.len() && xs.iter().zip(ys.iter()).all(|(x, y)| matches(x, y, got)),
        (Ty::Sum(a), Ty::Sum(b)) | (Ty::Rec(a), Ty::Rec(b)) => a.same_tags(b) && a.tags.iter().zip(b.tags.iter()).all(|(x, y)| match (&x.1, &y.1) {
            (Some(x), Some(y)) => matches(x, y, got),
            _ => true,
        }),
        (a, b) => a == b,
    }
}

/// Whether the heads `a` and `b` of two implementations have an instance in common.
fn overlaps(a: &Ty, b: &Ty) -> bool {
    match (a, b) {
        (Ty::Foreign(e, _), Ty::Foreign(f, _)) if e != f => false,
        (Ty::Foreign(..), Ty::Sum(_) | Ty::Rec(_)) | (Ty::Sum(_) | Ty::Rec(_), Ty::Foreign(..)) => false,
        _ => crate::sema::flow::unifiable(a, b),
    }
}

/// The type of an implementation for a type like `t`: `num`, `(opt a)`, `[a]`, `a?`.
fn pattern(t: &Ty) -> String {
    let letters = |n: usize| (0..n).map(|i| ((b'a' + i as u8) as char).to_string()).collect::<Vec<_>>().join(" ");
    match t {
        t if t.is_list() => "[a]".into(),
        Ty::Foreign(e, ts) if !ts.is_empty() => format!("({} {})", e.name(), letters(ts.len())),
        Ty::Sum(s) | Ty::Rec(s) => match &s.hint.0 {
            Some(h) if super::sums::is_postfix_alias(h.0) => "a?".into(),
            Some(h) if h.1.is_empty() => super::sums::shown_alias(h.0),
            Some(h) => format!("({} {})", super::sums::shown_alias(h.0), letters(h.1.len())),
            None => t.to_string(),
        },
        t => t.to_string(),
    }
}

/// The method of full name `f`.
pub fn method(f: Full) -> Option<crate::host::builtins::BuiltinRef> {
    crate::parse::names::with(|s| s.methods.get(&f).cloned())
}

/// The trait the written name `w` names where this parse sees it.
pub fn lookup(w: Sym) -> Result<Option<Arc<Trait>>, String> {
    crate::parse::names::with(|s| s.resolve_type(w).map(|f| f.and_then(|f| s.traits.get(&f).cloned())))
}

/// The items of the traits and implementations the module `m` defines, in the order read; the
/// implementations `@derive` makes are written by the alias.
pub fn items_of(m: &str) -> Vec<String> {
    let mut all: Vec<(u64, String)> = crate::parse::names::with(|s| {
        let traits = s.traits.values().filter(|t| t.module == m).map(|t| (t.seq, without_rust(&shown(t.item.as_str()))));
        traits.chain(s.impls.iter().filter(|i| i.module == m && !i.derived).map(|i| (i.seq, without_rust(&shown(i.item.as_str()))))).collect()
    });
    all.sort();
    all.into_iter().map(|(_, i)| i).collect()
}

/// The item `item` without its attributes `@rust PATH` and `@rust NAME`, which only the registry
/// and the Rust backend read.
fn without_rust(item: &str) -> String {
    let mut out = String::with_capacity(item.len());
    let mut rest = item;
    while let Some(at) = rest.find("@rust ") {
        out += &rest[..at];
        let path = rest[at + "@rust ".len()..].trim_start();
        let mut depth = 0;
        let end = path.find(|c: char| {
            match c {
                '<' => depth += 1,
                '>' => depth -= 1,
                _ => return depth == 0 && !(c.is_ascii_alphanumeric() || c == '_' || c == ':'),
            }
            false
        });
        rest = path[end.unwrap_or(path.len())..].trim_start();
    }
    out + rest
}

fn next_seq() -> u64 {
    static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
}

/// Reads the item `(trait ...)` of the module of the parse under way: the trait, its methods as
/// functions of the module; in a source the language or the host registers (`registered`), the
/// trait made before its declarations were read (`registered_trait`).
pub(crate) fn trait_item(item: &str, toks: Option<&[Token<'_>]>, defs: &crate::sema::defs::Defs, registered: bool) -> Result<(), String> {
    let toks = match toks {
        Some(t) => std::borrow::Cow::Borrowed(t),
        None => std::borrow::Cow::Owned(crate::parse::lexer::lex(item)?),
    };
    let crate::parse::reader::TraitDecl { attrs, rust, name, params, methods } = crate::parse::reader::trait_item(&toks, item)?;
    let rusts = rust.iter().chain(methods.iter().filter_map(|m| m.rust.as_ref())).map(|_| Sym::RUST);
    if !registered && let Some(a) = attrs.into_iter().chain(rusts).next() {
        return Err(format!("trait {name}: @{a} is written only in the sources the language and the host register"));
    }
    let own = crate::parse::names::own();
    if !crate::parse::names::is_part(&name) {
        return Err(format!("a trait is defined in its own module: write (trait ({} a) ...)", crate::parse::names::split(&name).1));
    }
    let letter = letter_of(&name, &params)?;
    let full = Full::new(own, name);
    if crate::parse::names::with(|s| s.aliases.contains_key(&full)) {
        return Err(format!("{name} is defined in module {own} as a type and as a trait"));
    }
    if crate::parse::names::with(|s| s.traits.contains_key(&full)) {
        return Err(format!("trait {name} is defined twice in module {own}"));
    }
    let known = registered.then(|| registered_trait(full)).flatten();
    let sigs = match known {
        Some(_) => Vec::new(),
        None => method_sigs(&name, own, letter, &methods, item)?,
    };
    for m in &methods {
        let mf = Full::new(own, m.name);
        let taken = crate::parse::names::with(|s| s.has(own, mf.name)) || crate::interp::vars::position(mf).is_some();
        if taken {
            let kind = match () {
                _ if super::sums::ctor_of(mf).is_some() => "a tag".to_string(),
                _ if defs.get_full(mf).is_some() => "a def".to_string(),
                _ if let Some(b) = method(mf) => format!("a method of {}", b.sig.wheres.first().map_or("", |(_, t)| t.name.as_str())),
                _ if crate::interp::vars::position(mf).is_some() => "a variable".to_string(),
                _ => "a function".to_string(),
            };
            return Err(format!("{} is defined in module {own} as a method of {name} and as {kind}", m.name));
        }
    }
    let tr = match known {
        Some(t) => t,
        None => made(name, own, letter, sigs, item, None, None),
    };
    crate::parse::names::parsed_mut(|p| p.space.add_trait(own, tr));
    Ok(())
}

/// The letter of the trait `name` whose head writes the parameters `params`.
fn letter_of(name: &str, params: &[Sym]) -> Result<char, String> {
    let letter = match params {
        [p] if p.len() == 1 && p.as_bytes()[0].is_ascii_lowercase() => p.chars().next().unwrap(),
        _ => return Err(format!("{name}: the parameter of a trait is one letter, as in ({name} a); found ({name} {})", params.iter().map(|p| p.as_str()).collect::<Vec<_>>().join(" "))),
    };
    if crate::types::Elem::named(name).is_some() {
        return Err(format!("trait {name} has the name of a type"));
    }
    Ok(letter)
}

/// The signatures of the methods `methods` of the trait `name` of the module `module`, whose
/// item is `item`; a method named by an operator's symbol is that operator (`num.==`).
fn method_sigs(name: &str, module: Sym, letter: char, methods: &[crate::parse::reader::MethodDecl], item: &str) -> Result<Vec<Sig>, String> {
    let mut built = Vec::new();
    for (i, m) in methods.iter().enumerate() {
        if methods[..i].iter().any(|n| n.name == m.name) {
            return Err(format!("{name} has two methods named {}", m.name));
        }
        if let Some(a) = m.attrs.iter().find(|a| **a != "pure") {
            return Err(format!("a method is @pure or has no attribute; found @{a}"));
        }
        let op = crate::parse::lexer::is_operator_name(&m.name);
        let mut vars = vec![letter];
        let mut params = Vec::new();
        for (n, t, many) in &m.params {
            if *many {
                return Err(format!("{}: a method's parameter is written once, not {n}:{t}...", m.name));
            }
            let ty = Ty::parse_sym(*t, Some(&mut vars)).map_err(|e| known_in(e, item))?;
            params.push(Param { name: *n, ty, rep: Rep::One, tail: false, literal: false });
        }
        let result = match &m.result {
            Some(r) => Ty::parse_sym(*r, Some(&mut vars)).map_err(|e| known_in(e, item))?,
            None => return Err(format!("{}: a method gives a value: write its type after ({} ...)", m.name, m.name)),
        };
        if let Some(c) = vars.get(1) {
            return Err(format!("unknown type {c} in {}", shown(item)));
        }
        if op {
            crate::host::builtins::operands(&m.name, params.len()).map_err(|e| format!("{}: {e}", crate::parse::lexer::written_name(&m.name)))?;
        }
        let last = if op { None } else { params.pop() };
        built.push(Sig { name: m.name, module, params, last, result, pure: m.attrs.iter().any(|a| *a == "pure"), doc: format!("A method of {name}.").into(), wheres: Vec::new(), settles: Default::default() });
    }
    Ok(built)
}

/// The trait `name` of the module `module` with the methods `sigs`; `core` for the language's.
fn made(name: Sym, module: Sym, letter: char, sigs: Vec<Sig>, item: &str, core: Option<Core>, rust: Option<RustTrait>) -> Arc<Trait> {
    let seq = next_seq();
    let light = Arc::new(Trait { name, module, letter, methods: Vec::new(), item: crate::parse::source::written(item), seq, core, rust: rust.clone() });
    let methods: Vec<crate::host::builtins::BuiltinRef> = sigs
        .into_iter()
        .enumerate()
        .map(|(k, mut sig)| {
            sig.wheres = vec![(0, light.clone())];
            let key = format!("method {} {seq} {k}", sig.name);
            crate::host::builtins::made(key, sig, || Impl::Method(k), true)
        })
        .collect();
    Arc::new(Trait { methods, name, module, letter, item: light.item.clone(), seq, core, rust })
}

/// The traits the sources the language and the host register declare, made once, before their
/// `extern` declarations are read, which name them in `where`.
static REGISTERED: std::sync::LazyLock<Result<Vec<Arc<Trait>>, String>> = std::sync::LazyLock::new(|| {
    let mut out = Vec::new();
    for s in crate::host::registry::installed().sources() {
        let module = s.module;
        for (n, _, item) in &s.items.traits {
            let read = || -> Result<Arc<Trait>, String> {
                // The item as written where the source lexed, else on one line (`item`).
                let lexed = s.items.lexed.items.binary_search_by_key(n, |(l, _)| *l).ok().map(|k| s.items.lexed.items[k].1).and_then(|t| Some((s.items.lexed.at(t.as_ptr() as usize - s.text.as_ptr() as usize)?, t)));
                let decl = match lexed {
                    Some((toks, text)) => crate::parse::reader::trait_item_static(toks, text)?,
                    None => crate::parse::reader::trait_item_static(&crate::parse::lexer::lex(item)?, item)?,
                };
                let crate::parse::reader::TraitDecl { attrs, rust, name, params, methods } = decl;
                let letter = letter_of(&name, &params)?;
                let sigs = method_sigs(&name, Sym::of_static(module), letter, &methods, item)?;
                let rust = match rust {
                    Some(path) => {
                        let mut names = Vec::new();
                        for m in &methods {
                            let n = m.rust.unwrap_or(m.name);
                            if !is_rust_name(&n) {
                                return Err(format!("trait {name}: {n} is no Rust name: write @rust NAME before the method"));
                            }
                            names.push(n);
                        }
                        Some(RustTrait { path, methods: names })
                    }
                    None if let Some(m) = methods.iter().find(|m| m.rust.is_some()) => {
                        return Err(format!("trait {name}: {} has a Rust name, and the trait no @rust PATH", m.name));
                    }
                    None => None,
                };
                let core = Core::of(&attrs, &name)?;
                if let Some(c) = core.filter(|c| !c.fits(&sigs)) {
                    return Err(format!("trait {name}: @{} is on a trait whose methods are (== x:a y:a), or (< x:a y:a) and (<= x:a y:a), giving a type carried as word, or (show x:a) giving one carried as str", c.name()));
                }
                if let Some(t) = out.iter().find(|t: &&Arc<Trait>| t.core.is_some() && t.core == core) {
                    return Err(format!("@{} is declared on {} and on {name}: one trait has it", core.unwrap().name(), t.name));
                }
                Ok(made(name, Sym::of_static(module), letter, sigs, &item.split_whitespace().collect::<Vec<_>>().join(" "), core, rust))
            };
            out.push(read().map_err(|e| format!("the source of {module}, line {n}: {e}"))?);
        }
    }
    Ok(out)
});

fn is_rust_name(n: &str) -> bool {
    n.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') && n.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

/// The traits of the installed sources, or the error of reading them.
pub(crate) fn read_registered() -> Result<(), String> {
    REGISTERED.as_ref().map(|_| ()).map_err(String::clone)
}

/// The traits the registered sources declare.
pub(crate) fn registered() -> &'static [Arc<Trait>] {
    REGISTERED.as_ref().expect("install reads the traits")
}

/// The trait of full name `full` a registered source declares.
fn registered_trait(full: Full) -> Option<Arc<Trait>> {
    registered().iter().find(|t| t.full_name() == full).cloned()
}

/// The trait a `where` of a declaration of the registered source of module `module` names
/// `w`: by its full name, or by its name in that module or a module every program opens.
pub(crate) fn registered_named(w: &str, module: &str) -> Option<Arc<Trait>> {
    match w.contains('.') {
        true => registered_trait(Full::find(w)?),
        false => {
            let visible = |m: &str| m == module || crate::parse::names::core().iter().any(|c| *c == m);
            registered().iter().find(|t| t.name == w && visible(&t.module)).cloned()
        }
    }
}

/// The trait of the role `c`, where an installed source declares one.
pub(crate) fn core(c: Core) -> Option<Arc<Trait>> {
    registered().iter().find(|t| t.core == Some(c)).cloned()
}

/// The trait of the role `c`, else the error that `what` needs one.
pub(crate) fn core_for(c: Core, what: &(impl std::fmt::Display + ?Sized)) -> Result<Arc<Trait>, String> {
    core(c).ok_or_else(|| format!("{what}: no installed source declares a trait @{}", c.name()))
}

fn known_in(e: String, item: &str) -> String {
    match e.split_once("; known:") {
        Some((a, b)) if e.starts_with("unknown type") => format!("{a} in {}; known:{b}", shown(item)),
        None if e.starts_with("unknown type") => format!("{e} in {}", shown(item)),
        _ => e,
    }
}

/// The item `(impl (TRAIT TYPE) ...)` up to the end of its head `(TRAIT TYPE)`, which
/// `reader::impl_head` reads.
pub(crate) fn impl_head_part(item: &str) -> &str {
    let (mut depth, mut at) = (0, 0);
    for line in item.split_inclusive('\n') {
        for (i, c) in crate::parse::lexer::code_part(line).bytes().enumerate() {
            match c {
                b'(' => depth += 1,
                b')' if depth == 2 => return &item[..=at + i],
                b')' => depth -= 1,
                _ => {}
            }
        }
        at += line.len();
    }
    item
}

/// The items inside the parentheses of `item` after its first `skip` items, as written.
pub(crate) fn inner_items(item: &str, skip: usize) -> Vec<&str> {
    let (mut out, mut depth, mut start, mut seen) = (Vec::new(), 0i32, 0, 0);
    let (mut in_str, mut esc, mut comment) = (false, false, false);
    for (i, c) in item.bytes().enumerate() {
        if comment {
            comment = c != b'\n';
            continue;
        }
        if in_str {
            match c {
                _ if esc => esc = false,
                b'\\' => esc = true,
                b'"' => in_str = false,
                _ => {}
            }
            continue;
        }
        match c {
            b'"' => in_str = true,
            b'#' => comment = true,
            b'(' => {
                if depth == 1 {
                    start = i;
                }
                depth += 1;
            }
            b')' => {
                depth -= 1;
                if depth == 1 {
                    seen += 1;
                    if seen > skip {
                        out.push(&item[start..=i]);
                    }
                }
            }
            _ => {}
        }
    }
    out
}

/// Whether white space follows a `(` in `item`; where none does, a sub-item's text starts with
/// `(extern` where its tokens do (`starts_extern`).
pub(crate) fn spaced(item: &str) -> bool {
    item.split('(').skip(1).any(|r| r.starts_with(|c: char| c.is_ascii_whitespace()))
}

/// `spaced` of the text the tokens `toks` are lexed from: a `(` whose next token does not start
/// right after it.
pub(crate) fn spaced_tokens(toks: &[Token<'_>]) -> bool {
    toks.iter().enumerate().any(|(i, t)| matches!(t.tok, Tok::Open) && toks.get(i + 1).is_none_or(|n| n.start != t.end))
}

/// Whether the tokens `toks` of a sub-item start `(extern`, as its text does where it is not
/// `spaced`.
pub(crate) fn starts_extern(toks: &[Token<'_>]) -> bool {
    matches!(toks.get(1).map(|t| &t.tok), Some(Tok::Name(n) | Tok::Path(n) | Tok::Sym(n, _)) if n.starts_with("extern"))
}

/// The tokens of the items `inner_items` finds in the item lexed as `toks`.
pub(crate) fn inner_tokens<'a, 's>(toks: &'a [Token<'s>], skip: usize) -> Vec<&'a [Token<'s>]> {
    inner_token_ranges(toks, skip).into_iter().map(|r| &toks[r]).collect()
}

/// The places in `toks` of `inner_tokens`.
pub(crate) fn inner_token_ranges(toks: &[Token<'_>], skip: usize) -> Vec<std::ops::Range<usize>> {
    let (mut out, mut depth, mut start, mut seen) = (Vec::new(), 0i32, 0, 0);
    for (i, t) in toks.iter().enumerate() {
        match t.tok {
            Tok::Open => {
                if depth == 1 {
                    start = i;
                }
                depth += 1;
            }
            Tok::Close => {
                depth -= 1;
                if depth == 1 {
                    seen += 1;
                    if seen > skip {
                        out.push(start..i + 1);
                    }
                }
            }
            _ => {}
        }
    }
    out
}

/// An implementation read: it, and the definitions of its methods written as `def`, which the
/// program holds at their places, with what the source settles of each.
pub(crate) struct Read {
    pub(crate) imp: Arc<ImplDef>,
    pub(crate) defs: Vec<(Arc<crate::sema::defs::Def>, Owner)>,
}

/// Reads the item `(impl ...)` of the module of the parse under way, its `def` methods to be
/// held from the place `slot` of the program; `registered` where the source may write
/// `extern` methods; the names of the functions its methods use are added to `used`.
pub(crate) fn impl_item(item: &str, toks: Option<&[Token<'_>]>, defs: &crate::sema::defs::Defs, slot: usize, registered: bool, used: &mut Vec<Sym>) -> Result<Read, String> {
    // What `install` read of an item of a registered source: its head and parts as read here.
    let installed = toks.filter(|_| registered).and_then(|t| crate::host::registry::impl_read(t, item));
    let (toks, (attrs, tname, head_text)) = match installed {
        Some((r, _)) => (Some(&r.toks[..]), (r.attrs.clone(), r.tr, r.head)),
        None => {
            let head_part = impl_head_part(item);
            // Where a string in the head could set its parentheses apart from the text's, the parts are lexed apart.
            let toks = toks.filter(|_| !head_part.contains('"'));
            let lexed;
            let head_toks = match toks {
                Some(t) => t,
                None => {
                    lexed = crate::parse::lexer::lex(head_part)?;
                    &lexed[..]
                }
            };
            (toks, crate::parse::reader::impl_head(head_toks, if toks.is_some() { item } else { head_part })?)
        }
    };
    let own = crate::parse::names::own();
    let tr = match lookup(tname)? {
        Some(t) => t,
        None => {
            let known: Vec<String> = crate::parse::names::with(|s| s.traits.values().map(|t| t.name.to_string()).collect());
            return Err(crate::sema::warn::unknown(format!("unknown trait {tname}"), &tname, known.iter().map(String::as_str)));
        }
    };
    let mut letters = Vec::new();
    let head = Ty::parse_sym(head_text, Some(&mut letters)).map_err(|e| known_in(e, item))?;
    let shown_text = std::cell::OnceCell::new();
    let shown = || shown_text.get_or_init(|| format!("(impl ({} {head_text}))", tr.shown())).as_str();
    let marked = match &attrs[..] {
        [] => false,
        [a] if *a == "structural" => true,
        [a] => return Err(format!("{}: unknown attribute @{a}; known: @structural", shown())),
        _ => return Err(format!("{}: an impl takes one attribute, @structural", shown())),
    };
    if marked && !matches!(tr.core, Some(Core::Eq | Core::Show)) {
        return Err(format!("{}: @structural marks an implementation of a trait @equality or @display, which a run may compare or write by the values' carrier", shown()));
    }
    let bad = || format!("the type of an impl is a type with distinct letters as its parameters, as in (opt a); found {head_text}");
    let distinct = |ts: &[Ty]| ts.len() == letters.len() && ts.iter().enumerate().all(|(i, t)| *t == Ty::Var(i as u32));
    let module = match &head {
        Ty::Foreign(e, ts) if distinct(ts) => e.ty().module,
        Ty::Sum(s) | Ty::Rec(s) => match &s.hint.0 {
            Some(h) if distinct(&h.1) => h.0.module,
            _ => return Err(bad()),
        },
        _ => return Err(bad()),
    };
    if own != tr.module && own != module {
        return Err(format!("{} is written in module {own}; an impl is written in the module of {} ({}) or of {head_text} ({module})", shown(), tr.shown(), tr.module));
    }
    if let Some(o) = crate::parse::names::with(|s| s.impls.of(&tr).find(|i| overlaps(&i.head, &head)).cloned()) {
        return Err(format!("{} {} is implemented in {} and in {own}: one impl for a type", tr.shown(), pattern(&head), o.module));
    }
    let seq = next_seq();
    let names: Vec<&str> = tr.methods.iter().map(|b| b.name.as_str()).collect();
    let mut written: Vec<Option<WrittenMethod<'_, '_>>> = vec![None; tr.methods.len()];
    let texts = std::cell::OnceCell::new();
    let text = |j: usize| texts.get_or_init(|| inner_items(item, 1))[j];
    let parts = match installed {
        Some((r, _)) => Some(r.parts.iter().map(|p| &r.toks[p.clone()]).collect()),
        None => toks.map(|t| inner_tokens(t, 1)),
    };
    let spaced = match installed {
        Some((r, _)) => r.spaced,
        None => toks.is_none_or(spaced_tokens),
    };
    let is_extern = |j: usize, stoks: &[Token<'_>]| match parts.is_some() && !spaced {
        true => starts_extern(stoks),
        false => text(j).starts_with("(extern"),
    };
    let mut read = installed.map(|(r, _)| r.externs.iter());
    let count = parts.as_ref().map_or_else(|| texts.get_or_init(|| inner_items(item, 1)).len(), Vec::len);
    for j in 0..count {
        let stoks = match &parts {
            Some(p) => std::borrow::Cow::Borrowed(p[j]),
            None => std::borrow::Cow::Owned(crate::parse::lexer::lex(text(j))?),
        };
        let found = || format!("expected (def (METHOD PARAM ...) BODY) in {}, found {}", shown(), crate::parse::source::shown(text(j)));
        let (method, prefix) = match stoks.get(1).map(|t| &t.tok) {
            Some(Tok::Name(k)) if *k == "def" || *k == "extern" => {
                let i = crate::parse::reader::after_attrs(&stoks, 2);
                let prefix = stoks[2..i].windows(2).any(|w| matches!(w[0].tok, Tok::At) && matches!(&w[1].tok, Tok::Name(a) if *a == "prefix"));
                match (stoks.get(i).map(|t| &t.tok), stoks.get(i + 1).map(|t| &t.tok)) {
                    (Some(Tok::Open), Some(Tok::Name(n))) => (*n, false),
                    (Some(Tok::Open), Some(Tok::Sym(n, _))) => (*n, prefix),
                    _ => return Err(found()),
                }
            }
            _ => return Err(found()),
        };
        let is = |n: &str| match prefix {
            true => n.strip_suffix(crate::parse::lexer::PREFIX_MARK) == Some(method),
            false => n == method,
        };
        let name = || match prefix {
            true => format!("{method}{}", crate::parse::lexer::PREFIX_MARK),
            false => method.to_string(),
        };
        let Some(k) = names.iter().position(|n| is(n)) else {
            let name = name();
            return Err(format!("{name} is no method of {}; its methods: {}", tr.shown(), names.join(" ")));
        };
        if written[k].is_some() {
            return Err(format!("{} writes {} twice", shown(), name()));
        }
        let e = match is_extern(j, &stoks) {
            true => read.as_mut().and_then(Iterator::next),
            false => None,
        };
        written[k] = Some((j, stoks, e));
    }
    if let Some(lazy) = installed.and_then(|i| lazy_methods(i, &written, head_text, own)) {
        let imp = Arc::new(ImplDef { tr, module: own, head, letters, methods: OnceLock::new(), lazy: Some(Box::new(lazy)), item: crate::parse::source::written(item), seq, context: WhereCell::default(), derived: false, marked, structural: OnceLock::new(), _count: crate::interp::live::Counted::new(crate::interp::live::Kind::ImplDef) });
        LAZY.lock().unwrap_or_else(|e| e.into_inner()).push(imp.clone());
        crate::parse::names::parsed_mut(|p| p.space.add_impl(imp.clone()));
        return Ok(Read { imp, defs: Vec::new() });
    }
    let mut methods = Vec::with_capacity(names.len());
    let mut out = Vec::new();
    for (k, (b, sub)) in tr.methods.iter().zip(written).enumerate() {
        let Some((j, stoks, _)) = sub else {
            let ps: Vec<&str> = b.sig.params.iter().chain(&b.sig.last).map(|p| p.name.as_str()).collect();
            let (name, attr) = match crate::parse::lexer::is_prefix(&b.name) {
                true => (crate::parse::lexer::written_name(&b.name), "@prefix "),
                false => (b.name.as_str(), ""),
            };
            return Err(format!("{} has no {name}: write (def {attr}({name} {}) ...)", shown(), ps.join(" ")));
        };
        if is_extern(j, &stoks) {
            if !registered {
                return Err(crate::parse::lexer::NO_EXTERN.into());
            }
            let src = match &stoks {
                std::borrow::Cow::Borrowed(_) => item,
                std::borrow::Cow::Owned(_) => text(j),
            };
            methods.push(extern_method(|| text(j), &stoks, src, &b.sig, &head, &letters, &tr, head_text, &own, (seq, k))?);
            continue;
        }
        let sig = instance(&b.sig, &head);
        if marked {
            return Err(format!("{}: @structural marks an implementation whose method is an extern", shown()));
        }
        let (d, vars) = crate::sema::defs::method_definition(text(j), defs, &sig, shown(), used)?;
        let body = d.pipe.clone();
        let what = format!("def ({}) in {}", std::iter::once(d.name.as_str()).chain(d.params.iter().map(|p| p.name.as_str())).chain(d.last.as_deref()).collect::<Vec<_>>().join(" "), shown());
        let def = Arc::new(crate::sema::defs::Def { method: true, ..crate::sema::defs::Def::of(&d, Arc::new(body), Some(slot + out.len())) });
        if sig.pure && !crate::sema::check::pure_body(&def.body, &[]) {
            return Err(format!("{}: {} is @pure in {}, and its body is not pure", shown(), b.name, tr.shown()));
        }
        let args: Vec<Pipe> = (0..sig.params.len()).map(|i| Pipe::Var(crate::sema::ast::Slot::Given(i))).collect();
        let call = Pipe::App(crate::sema::ast::Fun::Def(Arc::new(crate::sema::defs::Call::new(&def, &args)?)), args.into());
        out.push((def.clone(), Owner { what, wheres: def.wheres.clone(), obs: d.obs, before: None }));
        methods.push(Method::Def { def, vars, call });
    }
    let imp = Arc::new(ImplDef { tr, module: own, head, letters, methods: OnceLock::from(methods), lazy: None, item: crate::parse::source::written(item), seq, context: WhereCell::default(), derived: false, marked, structural: OnceLock::new(), _count: crate::interp::live::Counted::new(crate::interp::live::Kind::ImplDef) });
    crate::parse::names::parsed_mut(|p| p.space.add_impl(imp.clone()));
    Ok(Read { imp, defs: out })
}

/// A method an `impl` item writes: the place of its part, its tokens and, for an `extern` one
/// `install` read, that.
type WrittenMethod<'a, 's> = (usize, std::borrow::Cow<'a, [Token<'s>]>, Option<&'a crate::parse::reader::ExternHead>);

/// The methods of an `impl` item of a registered source to be read when first asked for, where
/// each is an `extern` that `install` read, its tokens and text the installed source's: for each
/// method of the trait (`written`, all of them) the place of its part and of its `extern`.
fn lazy_methods(installed: (&'static crate::host::registry::ImplRead, &'static str), written: &[Option<WrittenMethod<'_, '_>>], head_text: Sym, own: Sym) -> Option<Lazy> {
    let (read, item) = installed;
    let (toks, externs) = (&read.toks[..], &read.externs[..]);
    let at = |e: &crate::parse::reader::ExternHead| externs.iter().position(|x| std::ptr::eq(x, e));
    let picks = written.iter().map(|w| w.as_ref().and_then(|(j, _, e)| Some((*j, at((*e)?)?)))).collect::<Option<Vec<_>>>()?;
    // Reading an `extern` method reads no implementation; without them the space shares none, so
    // the next `add_impl` copies none.
    let space = crate::parse::names::with(|s| {
        let mut space = s.clone();
        space.impls = Default::default();
        space
    });
    Some(Lazy { item, toks, externs, picks, head_text, own, space })
}

/// The signature `s` of a method of a trait for the type `head`.
fn instance(s: &Sig, head: &Ty) -> Sig {
    let on = |t: &Ty| super::sums::subst(t, std::slice::from_ref(head));
    let param = |p: &Param| Param { name: p.name, ty: on(&p.ty), rep: p.rep, tail: p.tail, literal: p.literal };
    Sig { name: s.name, module: s.module, params: s.params.iter().map(param).collect(), last: s.last.as_ref().map(param), result: on(&s.result), pure: s.pure, doc: s.doc.clone(), wheres: Vec::new(), settles: s.settles.clone() }
}

/// The `extern` method whose text `sub` gives, lexed `toks` from `src`, of the implementation of
/// `tr` for `head_ty`, written `head`, whose signature is to be `trait_sig` for it, its letters
/// `letters`.
#[allow(clippy::too_many_arguments)]
fn extern_method<'s>(sub: impl Fn() -> &'s str, toks: &[Token<'_>], src: &str, trait_sig: &Sig, head_ty: &Ty, letters: &[char], tr: &Trait, head: Sym, own: &str, at: (u64, usize)) -> Result<Method, String> {
    let e = &crate::parse::reader::extern_item(toks, src)?;
    if !e.tails.is_empty() {
        return Err(format!("{}: @tail: the parameters of a method take no attributes", e.name));
    }
    let mut vars = letters.to_vec();
    let mut params = Vec::new();
    for (n, t, many) in &e.params {
        params.push(Param { name: *n, ty: Ty::parse_sym(*t, Some(&mut vars))?, rep: if *many { Rep::Many } else { Rep::One }, tail: false, literal: false });
    }
    let result = match &e.result {
        Some(r) => Ty::parse_sym(*r, Some(&mut vars))?,
        None => Ty::Nothing,
    };
    let last = if crate::parse::lexer::is_operator_name(&e.name) { None } else { params.pop() };
    let mut wheres = Vec::new();
    for (v, ts) in &e.wheres {
        let Some(k) = vars.iter().position(|c| v.len() == 1 && v.starts_with(*c)) else { return Err(format!("unknown type {v} in {}", crate::parse::source::shown(sub()))) };
        for t in ts {
            let t = lookup(*t)?.ok_or_else(|| format!("unknown trait {t}"))?;
            wheres.push((k as u32, t));
        }
    }
    let name = Sym::of_fmt(format_args!("({} {head}).{}", tr.name, e.name));
    let full = Full::new(Sym::of(own), name);
    let got = Sig { name, module: full.module, params, last, result, pure: e.attrs.iter().any(|a| *a == "pure"), doc: crate::types::no_doc(), wheres: sorted(wheres), settles: Default::default() };
    if !got.same_shape_on(trait_sig, std::slice::from_ref(head_ty)) {
        return Err(format!("{}: the method {} of ({} {head}) is declared {}", sub(), e.name, tr.name, instance(trait_sig, head_ty)));
    }
    if trait_sig.pure && !got.pure {
        return Err(format!("(impl ({} {head})): {} is @pure in {}, and its extern is not", tr.name, e.name, tr.name));
    }
    let sig = registered_sig(got, name, at);
    let imp = crate::host::builtins::implementation(full).ok_or_else(|| format!("{}: no implementation", sig.full()))?;
    crate::host::registry::check_rust(sig, full, &imp, crate::host::registry::installed().paths())?;
    Ok(Method::Extern { sig, imp })
}

/// The declarations `registered_sig` keeps, by the place of their implementation (`ImplDef::seq`)
/// and of their method, so that the order is the order read whenever a lazy one is read.
static SIGS: std::sync::Mutex<Vec<((u64, usize), &'static Sig)>> = std::sync::Mutex::new(Vec::new());

static SIGS_NAMED: std::sync::LazyLock<std::sync::Mutex<crate::hash::FastMap<Sym, Vec<&'static Sig>>>> = std::sync::LazyLock::new(Default::default);

/// The declaration `s`, named `name`, of a method `extern` in a registered source, for the rest
/// of the process: the code registered for it takes one so; the same source read again gives the
/// same.
fn registered_sig(s: Sig, name: Sym, at: (u64, usize)) -> &'static Sig {
    let mut named = SIGS_NAMED.lock().unwrap_or_else(|e| e.into_inner());
    let same = named.entry(name).or_default();
    if let Some(&k) = same.iter().find(|k| k.module == s.module && **k == &s) {
        return k;
    }
    let k = Box::leak(Box::new(s));
    same.push(k);
    let mut sigs = SIGS.lock().unwrap_or_else(|e| e.into_inner());
    let i = sigs.partition_point(|(a, _)| *a < at);
    sigs.insert(i, (at, k));
    k
}

/// The declarations `registered_sig` keeps, every implementation's methods read first.
fn sigs() -> std::sync::MutexGuard<'static, Vec<((u64, usize), &'static Sig)>> {
    read_all().unwrap_or_else(|e| panic!("{e}"));
    SIGS.lock().unwrap_or_else(|e| e.into_inner())
}

/// The declarations of the `extern` methods of the trait named `name` the sources read, by
/// their full names.
pub(crate) fn extern_methods_of(name: &str) -> Vec<&'static Sig> {
    let head = format!("({name} ");
    sigs().iter().map(|(_, k)| *k).filter(|k| k.name.starts_with(&head)).collect()
}

/// The declarations of the methods `extern` of the implementations the source of `module` writes,
/// in the order read.
pub(crate) fn method_sigs_of(module: Sym) -> Vec<&'static Sig> {
    sigs().iter().map(|(_, k)| *k).filter(|k| k.module == module).collect()
}

/// The declaration of the method `extern` of full name `full` a source read.
pub(crate) fn method_sig(full: Full) -> Option<&'static Sig> {
    sigs().iter().map(|(_, k)| *k).find(|k| k.full_name() == full)
}

/// The implementation of the trait the alias item `alias` names `w` after `@derive`, for its
/// type `head` (its letters `letters`) whose tags carry `tags` (the alias itself where it refers
/// to itself): by the tag, then by the implementations for the types they carry. An alias of
/// the same type with an implementation `@derive` made has that one; none is made again.
pub(crate) fn derive(w: Sym, alias: &str, head: &Ty, letters: &[char], tags: Vec<(Sym, Option<Ty>)>) -> Result<Option<Arc<ImplDef>>, String> {
    let tr = match lookup(w)? {
        Some(t) => t,
        None => {
            let known: Vec<String> = crate::parse::names::with(|s| s.traits.values().map(|t| t.name.to_string()).collect());
            return Err(crate::sema::warn::unknown(format!("unknown trait {w}"), &w, known.iter().map(String::as_str)));
        }
    };
    if tr.core.is_none() {
        let mut roles: Vec<String> = crate::parse::names::with(|s| s.traits.values().filter(|t| t.core.is_some()).map(|t| t.name.to_string()).collect());
        roles.sort();
        roles.dedup();
        let takes = match roles.split_last() {
            None => "no trait: no installed source declares one of a role".to_string(),
            Some((last, [])) => last.clone(),
            Some((last, rest)) => format!("{} or {last}", rest.join(", ")),
        };
        return Err(format!("@derive takes {takes}; found {w}: write (impl ({w} {alias}) ...)"));
    }
    if let Some(o) = crate::parse::names::with(|s| s.impls.of(&tr).find(|i| overlaps(&i.head, head)).cloned()) {
        return match o.derived {
            true => Ok(None),
            false => Err(format!("{} {} is implemented in {} and by @derive in {}: one impl for a type", tr.shown(), pattern(head), o.module, crate::parse::names::own())),
        };
    }
    let imp = Arc::new(ImplDef {
        tr: tr.clone(),
        module: crate::parse::names::own(),
        head: head.clone(),
        letters: letters.to_vec(),
        methods: OnceLock::from(tr.methods.iter().map(|_| Method::Derived { tags: tags.clone(), recipes: OnceLock::new() }).collect::<Vec<_>>()),
        lazy: None,
        item: format!("(impl ({} {alias}))", tr.shown()).as_str().into(),
        seq: next_seq(),
        context: WhereCell::default(),
        derived: true,
        marked: false,
        structural: OnceLock::new(),
        _count: crate::interp::live::Counted::new(crate::interp::live::Kind::ImplDef),
    });
    crate::parse::names::parsed_mut(|p| p.space.add_impl(imp.clone()));
    Ok(Some(imp))
}
