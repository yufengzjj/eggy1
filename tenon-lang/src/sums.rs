//! Sum types (`tenon-lang/docs/sums.md`): the aliases `(type NAME STRUCT)` that name them, the
//! constructors of their tags, `case`, which takes their values apart, and the tags of the
//! values at run time.

use super::ast::{Fun, Holds, Pipe, Slot};
use super::builtins::{Builtin, Impl};
use super::defs::Defs;
use super::eval::{Last, Value};
#[cfg(feature = "testing")]
use super::{ast::Args, eval::{Env, Steps, step}};
use super::hash::FastMap;
use super::syntax::{Node, Syn};
use super::types::{Hint, Param, Rep, Sig, Sum, Ty};
use std::rc::Rc;
use std::sync::{Arc, Mutex};

/// An alias `(type (NAME a ...) <...>)`: its type, `Ty::Sum` or `Ty::Rec`, its parameters the
/// type variables in order, and its tags in the order of the sum.
pub struct Alias {
    pub name: String,
    pub module: String,
    pub params: Vec<char>,
    pub ty: Ty,
    pub tags: Vec<TagDef>,
    /// The item that defines it, and its place among the aliases of the process.
    pub item: String,
    pub seq: u64,
    /// The full name of the function its `@default` names, which the hint for a value of it
    /// where what it holds is needed writes: `(else D X)`.
    pub default: Option<String>,
}

/// A tag of an alias: the type of the value it carries, unfolded (a `Rec` alias in place of
/// its reference to itself), and its constructor.
pub struct TagDef {
    pub name: Arc<str>,
    pub carries: Option<Ty>,
    pub ctor: super::builtins::BuiltinRef,
}

impl std::fmt::Debug for Alias {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "(type {} {:?})", self.full(), self.ty)
    }
}

impl PartialEq for Alias {
    fn eq(&self, o: &Alias) -> bool {
        self.full() == o.full() && self.ty == o.ty
    }
}

impl Alias {
    /// `MODULE.NAME`.
    pub fn full(&self) -> String {
        super::names::full(&self.module, &self.name)
    }

    /// Its type given the arguments `args` for its parameters.
    pub fn instance(&self, args: &[Ty]) -> Ty {
        subst(&self.ty, args)
    }

    /// The alias as its item writes it, `(opt a)`, its parameters the variables.
    pub fn shown(&self) -> String {
        self.ty.to_string()
    }
}

/// `t` with each type variable `k` replaced by `args[k]`, moved past the `Rec`s around it.
pub(crate) fn subst(t: &Ty, args: &[Ty]) -> Ty {
    if !t.has_vars() {
        return t.clone();
    }
    t.walk(0, &mut |t, d| match t {
        Ty::Var(k) => Some(shift(&args[*k as usize], d)),
        _ => None,
    })
}

/// `t` put inside `by` more `Rec`s: its references to sums outside it moved out by `by`.
fn shift(t: &Ty, by: u32) -> Ty {
    if by == 0 {
        return t.clone();
    }
    t.walk(0, &mut |t, d| match t {
        Ty::RecVar(k) if *k >= d => Some(Ty::RecVar(k + by)),
        _ => None,
    })
}

/// The type `t` holds where it is a value of an alias with a `@default`, `X` of `X?`, and the
/// full name of that function: the alias its hint names, else one of the same structure.
pub fn defaulted(t: &Ty) -> Option<(Ty, String)> {
    let Ty::Sum(s) = t else { return None };
    let named = s.hint.0.as_ref().map(|h| h.0.clone());
    super::names::with(|sp| {
        let with_default = |a: &&Arc<Alias>| a.default.is_some() && a.params.len() == 1;
        let hinted = named.and_then(|n| sp.aliases.get(&*n)).filter(with_default);
        let mut all = hinted.into_iter().chain(sp.aliases.values().filter(with_default));
        all.find_map(|a| {
            let mut x = None;
            match holds(&a.ty, t, &mut x) {
                true => Some((x?, a.default.clone()?)),
                false => None,
            }
        })
    })
}

/// An error where the `@default` of an alias names no function of a default and a value of
/// the alias giving what it holds, `(F d:a x:(T a)) a`; an `@inline` one by its two parameters.
pub(crate) fn check_defaults(defs: &[Arc<super::defs::Def>]) -> Result<(), String> {
    let mut aliases: Vec<Arc<Alias>> = super::names::with(|s| s.aliases.values().filter(|a| a.default.is_some()).cloned().collect());
    aliases.sort_by_key(|a| a.seq);
    for a in aliases {
        let f = a.default.as_deref().expect("an alias with a @default");
        let (m, n) = super::names::split(f);
        let shown = super::names::shown(m, n);
        let want = Ty::function(&[Ty::Var(0), a.ty.clone()], Ty::Var(0));
        let fits = |s: &super::types::Sig| {
            let ps: Vec<Ty> = s.params.iter().chain(&s.last).map(|p| p.ty.clone()).collect();
            ps.len() == 2 && super::select::instance_of(&want, &Ty::function(&ps, s.result.clone()))
        };
        let found = match defs.iter().rfind(|d| d.is(f) && d.role.is_none()) {
            Some(d) if d.inline => {
                let names: Vec<&str> = d.params.iter().map(|p| p.name.as_str()).chain(d.last.as_deref()).collect();
                Some((names.len() == 2, format!("(def @inline ({shown} {}))", names.join(" "))))
            }
            Some(d) => Some((fits(&d.sig), d.sig.to_string())),
            None => super::builtins::builtin(f).map(|b| (fits(b.sig), b.sig.to_string())),
        };
        let wanted = format!("@default names a function ({shown} D X) of a default and a value of {}, giving what X holds, else D", a.name);
        match found {
            Some((true, _)) => {}
            Some((false, is)) => return Err(format!("{}: @default {shown} is {is}; {wanted}", a.name)),
            None => return Err(format!("{}: @default {shown} names no function; {wanted}", a.name)),
        }
    }
    Ok(())
}

/// Whether `t` is the type `pat` of an alias of one parameter, `x` the type that parameter
/// stands for.
fn holds(pat: &Ty, t: &Ty, x: &mut Option<Ty>) -> bool {
    match (pat, t) {
        (Ty::Var(0), t) => match x {
            Some(u) => u == t,
            None => {
                *x = Some(t.clone());
                true
            }
        },
        (Ty::Sum(a), Ty::Sum(b)) | (Ty::Rec(a), Ty::Rec(b)) => {
            a.same_tags(b)
                && a.tags.iter().zip(b.tags.iter()).all(|(p, q)| match (&p.1, &q.1) {
                    (Some(p), Some(q)) => holds(p, q, x),
                    _ => true,
                })
        }
        (Ty::Tuple(ps), Ty::Tuple(qs)) | (Ty::Foreign(_, ps), Ty::Foreign(_, qs)) if ps.len() == qs.len() => {
            let same = match (pat, t) {
                (Ty::Foreign(e, _), Ty::Foreign(f, _)) => e == f,
                _ => true,
            };
            same && ps.iter().zip(qs.iter()).all(|(p, q)| holds(p, q, x))
        }
        (Ty::Fn(a, b), Ty::Fn(c, d)) => holds(a, c, x) && holds(b, d, x),
        (p, t) => p == t,
    }
}

/// The items of the aliases the module `m` defines, in the order they were read.
pub fn items_of(m: &str) -> Vec<String> {
    let mut all: Vec<(u64, String)> = super::names::with(|s| s.aliases.values().filter(|a| a.module == m).map(|a| (a.seq, a.item.clone())).collect());
    all.sort();
    all.into_iter().map(|(_, i)| i).collect()
}

/// The alias the written name `w` names where this parse sees it.
pub fn lookup(w: &str) -> Result<Option<Arc<Alias>>, String> {
    super::names::with(|s| s.resolve_type(w).map(|f| f.and_then(|f| s.aliases.get(&f).cloned())))
}

/// How the alias of full name `f` is written here.
pub fn shown_alias(f: &str) -> String {
    super::names::with(|s| s.shown_type(f))
}

/// The constructor of the tag of full name `f`.
pub fn ctor(f: &str) -> Option<super::builtins::BuiltinRef> {
    if !f.contains('.') {
        return None;
    }
    super::names::with(|s| s.tags.get(f).map(|(a, i)| a.tags[*i].ctor.clone()))
}

/// The tag of full name `f`: its alias and its place there.
fn tag_of(f: &str) -> Option<(Arc<Alias>, usize)> {
    super::names::with(|s| s.tags.get(f).cloned())
}

struct Tags {
    names: Vec<Arc<str>>,
    ids: FastMap<Arc<str>, u32>,
}

static TAGS: Mutex<Option<Tags>> = Mutex::new(None);

/// The number of the tag name `n` in this process, which values hold.
pub fn tag_id(n: &str) -> u32 {
    let mut t = TAGS.lock().unwrap();
    let t = t.get_or_insert_with(|| Tags { names: Vec::new(), ids: FastMap::default() });
    if let Some(k) = t.ids.get(n) {
        return *k;
    }
    let k = t.names.len() as u32;
    let n: Arc<str> = n.into();
    t.names.push(n.clone());
    t.ids.insert(n, k);
    k
}

/// The tag name of number `k`.
pub fn tag_name(k: u32) -> Arc<str> {
    TAGS.lock().unwrap().as_ref().expect("a tag made").names[k as usize].clone()
}

/// The alias marked `@postfix`, which `X?` writes and prints: its full name and short name, its
/// tag that carries the value and the one that carries none, and the place of the first among
/// the sorted tags. A registered source declares it; it is read before any signature, which may
/// write `X?`.
pub struct Postfix {
    pub full: Arc<str>,
    pub name: String,
    pub value: Arc<str>,
    pub empty: Arc<str>,
    pub value_at: usize,
}

/// The `@postfix` alias of the registered sources.
pub fn postfix() -> &'static Postfix {
    static P: std::sync::LazyLock<Postfix> = std::sync::LazyLock::new(|| {
        let mut found: Option<Postfix> = None;
        for s in super::registry::installed().sources() {
            let module = s.module;
            for (n, _, item) in &s.items.types {
                let read = || -> Result<Option<Postfix>, String> {
                    let t = super::reader::type_item(&super::lexer::lex(item)?)?;
                    if !t.postfix {
                        return Ok(None);
                    }
                    if let Some(o) = &found {
                        return Err(format!("@postfix is declared on {} and on {}: one type has it", o.name, t.name));
                    }
                    postfix_of(&t, module).map(Some)
                };
                if let Some(p) = read().unwrap_or_else(|e| panic!("the source of {module}, line {n}: {e}")) {
                    found = Some(p);
                }
            }
        }
        found.expect("a registered source declares a type @postfix, which X? writes")
    });
    &P
}

/// The `Postfix` of the item `t` of the module `module`: an alias of one parameter naming a sum
/// of two tags, one carrying that parameter and one carrying nothing.
fn postfix_of(t: &super::reader::TypeItem, module: &str) -> Result<Postfix, String> {
    let name = &t.name;
    let bad = || format!("{name}: @postfix is on a type of one parameter naming two tags, one carrying the parameter and one nothing, as in ({name} a) <none | some: a>");
    let [p] = &t.params[..] else { return Err(bad()) };
    let letter: Vec<char> = p.chars().collect();
    let (ty, recursive) = Ty::parse_alias(&t.body, name, &letter)?;
    let tags = match &ty {
        Ty::Sum(s) if !recursive => &s.tags,
        _ => return Err(bad()),
    };
    let value_at = match &tags[..] {
        [(_, None), (_, Some(Ty::Var(0)))] => 1,
        [(_, Some(Ty::Var(0))), (_, None)] => 0,
        _ => return Err(bad()),
    };
    Ok(Postfix { full: super::names::full(module, name).into(), name: name.clone(), value: tags[value_at].0.clone(), empty: tags[1 - value_at].0.clone(), value_at })
}

/// The tags of the `@postfix` alias in this process: the one that carries nothing, and the one
/// that carries the value.
#[inline]
pub fn opt_ids() -> (u32, u32) {
    static IDS: std::sync::LazyLock<(u32, u32)> = std::sync::LazyLock::new(|| (tag_id(&postfix().empty), tag_id(&postfix().value)));
    *IDS
}

/// Whether a value of `t` can be made of finitely many tags, a reference to the sum `depth`
/// `Rec`s out taken as none.
fn inhabited(t: &Ty, depth: u32) -> bool {
    match t {
        Ty::RecVar(k) => *k != depth,
        Ty::Tuple(ts) => ts.iter().all(|t| inhabited(t, depth)),
        Ty::Sum(s) => s.tags.iter().any(|(_, c)| c.as_ref().is_none_or(|c| inhabited(c, depth))),
        Ty::Rec(s) => s.tags.iter().any(|(_, c)| c.as_ref().is_none_or(|c| inhabited(c, depth + 1))),
        _ => true,
    }
}

/// Reads the item `(type ...)` of the module of the parse under way, `registered` where a
/// registered source writes it: the alias, its tags as functions of the module; the
/// implementations its `@derive` attributes make.
pub(crate) fn item(item: &str, defs: &Defs, registered: bool) -> Result<Vec<Arc<super::traits::ImplDef>>, String> {
    let toks = super::lexer::lex(item)?;
    let super::reader::TypeItem { name, params, body, derives, postfix: marked, default } = super::reader::type_item(&toks)?;
    let own = super::names::own();
    if !super::names::is_part(&name) {
        return Err(format!("a type is defined in its own module: write (type {} ...)", super::names::split(&name).1));
    }
    let written = match params.is_empty() {
        true => name.clone(),
        false => format!("({name} {})", params.join(" ")),
    };
    let letters: Vec<char> = params.iter().filter_map(|p| p.chars().next()).collect();
    if let Some(p) = params.iter().enumerate().find(|(i, p)| !(p.len() == 1 && p.as_bytes()[0].is_ascii_lowercase()) || params[..*i].contains(p)).map(|(_, p)| p) {
        return Err(format!("{name}: the parameters of a type are distinct letters, as in ({name} a), not {p}"));
    }
    if super::types::Elem::named(&name).is_some() {
        return Err(format!("type {name} is a foreign type"));
    }
    if let Some(f) = default.as_ref().filter(|_| params.len() != 1) {
        return Err(format!("{name}: @default {f} is on a type of one parameter, whose value the function gives with a default, as in (type @default {f} ({name} a) ...)"));
    }
    let default = default.map(|f| match f.contains('.') {
        true => f,
        false => super::names::full(&own, &f),
    });
    if super::names::with(|s| s.aliases.contains_key(&super::names::full(&own, &name))) {
        return Err(format!("type {name} is defined twice in module {own}"));
    }
    let (ty, recursive) = Ty::parse_alias(&body, &name, &letters).map_err(|e| match e.split_once("; known:") {
        Some((a, b)) if e.starts_with("unknown type") => format!("{a} in {item}; known:{b}"),
        None if e.starts_with("unknown type") => format!("{e} in {item}"),
        _ => e,
    })?;
    let sum = match ty {
        Ty::Sum(s) => s,
        _ if recursive => return Err(format!("{name} refers to itself outside a sum: {item}")),
        t => return Err(format!("a type alias names a sum <...>; {t} is no sum")),
    };
    let full = super::names::full(&own, &name);
    if marked && !(registered && *postfix().full == *full) {
        return Err(format!("@postfix is declared on {} and on {name}: one type has it", postfix().name));
    }
    let vars: Arc<[Ty]> = (0..letters.len() as u32).map(Ty::Var).collect();
    let sum = Sum { tags: sum.tags.clone(), hint: Hint(Some(Arc::new((full.as_str().into(), vars)))) };
    let ty = if recursive { Ty::Rec(Arc::new(sum.clone())) } else { Ty::Sum(Arc::new(sum.clone())) };
    if recursive && !inhabited(&Ty::Sum(Arc::new(sum.clone())), 0) {
        return Err(format!("{name} has no finite value: some tag must carry no {name}"));
    }
    let mut tags = Vec::with_capacity(sum.tags.len());
    let mut derived = Vec::with_capacity(sum.tags.len());
    for (t, c) in sum.tags.iter() {
        if c.as_ref().is_some_and(Ty::has_fn) {
            return Err(format!("tag {t} carries a function, which a tag does not carry yet: {item}"));
        }
        if super::names::with(|s| s.has(&own, t)) {
            let kind = match () {
                _ if let Some((a, _)) = tag_of(&super::names::full(&own, t)) => format!("a tag of {}", a.name),
                _ if defs.get_full(&super::names::full(&own, t)).is_some() => "a def".to_string(),
                _ if let Some(b) = super::traits::method(&super::names::full(&own, t)) => format!("a method of {}", b.sig.wheres.first().map_or("", |(_, w)| w.name.as_str())),
                _ if super::vars::position(&super::names::full(&own, t)).is_some() => "a variable".to_string(),
                _ => "a function".to_string(),
            };
            return Err(format!("{t} is defined in module {own} as a tag of {name} and as {kind}"));
        }
        let carries = c.as_ref().map(|c| match recursive {
            true => c.walk(0, &mut |u, d| matches!(u, Ty::RecVar(k) if *k == d).then(|| ty.clone())),
            false => c.clone(),
        });
        let sig = Sig { name: t.to_string(), module: own.clone(), params: Vec::new(), last: carries.clone().map(|ty| Param { name: "v".into(), ty, rep: Rep::One }), result: ty.clone(), pure: true, doc: format!("The tag {t} of {written}."), wheres: Vec::new(), settles: Default::default() };
        let id = tag_id(t);
        let some = carries.is_some();
        let key = format!("tag {t} {sig:?}");
        let ctor = super::builtins::made(key, sig, || match some {
            true => Impl::native(move |_, x: Last| Ok(Value::Sum(id, Some(Rc::new(x.value()))))),
            false => Impl::native(move |_, _| Ok(Value::Sum(id, None))),
        }, true);
        derived.push((id, carries.clone()));
        tags.push(TagDef { name: t.clone(), carries, ctor });
    }
    static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let alias = Arc::new(Alias { name, module: own.clone(), params: letters.clone(), ty: ty.clone(), tags, item: item.trim().to_string(), seq, default });
    super::names::parsed_mut(|p| p.space.add_alias(&own, alias));
    let mut made = Vec::new();
    for (i, w) in derives.iter().enumerate() {
        if derives[..i].contains(w) {
            return Err(format!("{written} derives {w} twice"));
        }
        made.extend(super::traits::derive(w, &written, &ty, &letters, derived.clone())?);
    }
    Ok(made)
}

/// What a branch of a `case` runs on: the value its tag carries, nothing, or the whole value
/// (`_`).
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Form {
    Carried,
    Bare,
    Whole,
}

/// A branch of a `case`: its tag (`None` for `_`), what it runs on, its pattern as written, and
/// whether its argument starts with the binding the pattern makes.
#[derive(Debug)]
pub struct Branch {
    pub tag: Option<u32>,
    pub form: Form,
    pub pat: String,
    pub binds: bool,
}

/// A `case` of one shape: its branches, whether they give no value (`case` then passes on
/// what it is given), and whether `_` takes no tag.
#[derive(Debug)]
pub struct Cases {
    pub branches: Vec<Branch>,
    pub nothing: bool,
    pub idle: bool,
}

impl Cases {
    /// The branch for `x`, run on what it takes; the branches are `args`, the value taken apart
    /// after them where written and the branches give no value.
    #[cfg(feature = "testing")]
    pub(crate) fn run(&self, args: &Args, last: Last, env: &Env) -> Steps {
        let n = self.branches.len();
        let x = match args.get(n).filter(|_| self.nothing) {
            Some(a) => env.conv(args.cell.wrap(n), env.list_of(a, last.get()))?,
            None => last.value(),
        };
        let Value::Sum(t, carried) = &x else {
            let msg = "internal error: case takes apart a value of no sum";
            return Err(super::error::Error::new(msg));
        };
        let i = self.branches.iter().position(|b| b.tag == Some(*t)).or_else(|| self.branches.iter().position(|b| b.tag.is_none())).expect("a branch for each tag");
        match self.branches[i].form {
            Form::Carried => step(&args[i], carried.as_deref().cloned().expect("a tag that carries a value"), env),
            Form::Bare => step(&args[i], Value::Nothing, env),
            Form::Whole => step(&args[i], x.clone(), env),
        }
    }
}

/// The `Cases` of the built-in `b`, where it is a `case`.
pub(crate) fn cases(b: &Builtin) -> Option<&Cases> {
    match &b.imp {
        Impl::Case(c) => Some(c),
        _ => None,
    }
}

/// `(case PAT BODY ... X)` as written, for the call `args` of the `case` `c`.
pub(crate) fn shown(c: &Cases, args: &[Pipe], arg: &dyn Fn(&Pipe) -> String) -> String {
    let mut s = String::from("(case");
    for (b, a) in c.branches.iter().zip(args) {
        let body = match (b.binds, a) {
            (true, Pipe::Seq(ps)) => super::elab::seq_of(ps[1..].to_vec()),
            _ => a.clone(),
        };
        s += &format!(" {} {}", b.pat, arg(&body));
    }
    if let Some(x) = args.get(c.branches.len()) {
        s += &format!(" {}", arg(x));
    }
    s + ")"
}

/// A pattern of a `case` as read.
struct Pat<'s> {
    tag: Option<(String, Arc<Alias>, usize)>,
    /// The names bound, each with the type written for it, which makes it a function variable.
    binds: Vec<(&'s str, Option<&'s str>)>,
    tuple: bool,
    text: String,
}

/// A branch's names are renamed apart per `case`, so each holds its own type.
static RENAMED: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// The name a branch of a `case` binds as `n` (`v` or `v#c1`) renamed apart from all others.
pub(crate) fn apart(n: &str) -> String {
    let base = n.split_once('#').map_or(n, |(b, _)| b);
    format!("{base}#c{}", RENAMED.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
}

/// The name `n` (`v`, `v#c1`) of a local of an `@inline` body has in a copy of it for a call.
pub(crate) fn copied(n: &str) -> String {
    let base = n.split_once('#').map_or(n, |(b, _)| b);
    format!("{base}#i{}", RENAMED.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
}

/// Whether the local name `n` is one a branch of a `case` binds, or a local of an `@inline` body
/// copied for a call (`copied`).
pub(crate) fn branch_local(n: &str) -> bool {
    n.split_once('#').is_some_and(|(_, k)| k.starts_with('c') || k.starts_with('i'))
}

/// Whether the local name `n` is one of a copy of an `@inline` body, which holds what the body
/// gives at the call, a function value too.
pub(crate) fn copy_local(n: &str) -> bool {
    n.split_once('#').is_some_and(|(_, k)| k.starts_with('i'))
}

impl<'a> super::elab::Elab<'a> {
    /// The item that starts at token `at` as written.
    fn item_text(&self, at: usize) -> String {
        let mut s = String::new();
        let mut depth = 0;
        for k in at.. {
            let t = self.tok(k);
            match t.as_str() {
                "(" => depth += 1,
                ")" => depth -= 1,
                _ => {}
            }
            if !(s.is_empty() || s.ends_with('(') || t == ")" || t == ",") {
                s.push(' ');
            }
            s += &t;
            if depth <= 0 {
                return s;
            }
        }
        s
    }

    /// The pattern `x` of a branch of a `case`.
    fn pattern<'s>(&self, x: &'s Syn<'s>) -> Result<Pat<'s>, String> {
        let bad = || format!("expected a branch of case: TAG, (TAG NAME) or _; found {}", self.item_text(x.at));
        let (tag, binds, tuple) = match &x.node {
            Node::Name("_") => return Ok(Pat { tag: None, binds: Vec::new(), tuple: false, text: "_".into() }),
            Node::Name(t) => (*t, Vec::new(), false),
            Node::Paren(_) => match x.head_stage().map(|s| &s.items[..]) {
                Some([t, v]) => match (&t.node, &v.node) {
                    (Node::Name(t), Node::Name(v)) => (*t, vec![(*v, None)], false),
                    (Node::Name(t), Node::Typed(v, ty)) => (*t, vec![(*v, Some(ty.as_str()))], false),
                    (Node::Name(t), Node::Tuple(ps)) => {
                        let mut ns = Vec::new();
                        for p in ps {
                            match p.single().map(|x| &x.node) {
                                Some(Node::Name(n)) => ns.push((*n, None)),
                                Some(Node::Typed(n, ty)) => ns.push((*n, Some(ty.as_str()))),
                                _ => return Err(format!("expected a name in ({t} (a, b, ...)), found {}", self.tok(p.stages[0].items[0].at))),
                            }
                        }
                        (*t, ns, true)
                    }
                    _ => return Err(bad()),
                },
                _ => return Err(bad()),
            },
            _ => return Err(bad()),
        };
        let full = super::names::with(|s| s.resolve_tag(tag))?;
        let found = full.as_deref().and_then(tag_of);
        if found.is_none() && super::names::resolve(tag).is_some() {
            return Err(format!("{tag} is no tag: expected a branch of case: TAG, (TAG NAME) or _"));
        }
        let Some((alias, i)) = found else {
            let all: Vec<String> = super::names::with(|s| s.tags.keys().map(|k| super::names::split(k).1.to_string()).collect());
            return Err(super::warn::unknown(format!("unknown name {tag}"), tag, all.iter().map(String::as_str)));
        };
        let written = |(n, t): &(&str, Option<&str>)| t.map_or_else(|| n.to_string(), |t| format!("{n}:{t}"));
        let text = match (binds.as_slice(), tuple) {
            ([], _) => tag.to_string(),
            (_, true) => format!("({tag} ({}))", binds.iter().map(written).collect::<Vec<_>>().join(", ")),
            ([v], false) => format!("({tag} {})", written(v)),
            _ => unreachable!("one name or a tuple"),
        };
        Ok(Pat { tag: Some((full.unwrap().to_string(), alias, i)), binds, tuple, text })
    }

    /// The variable a branch of a `case` (written `pat`) binds as `n`: a value variable, or a
    /// function variable where the function type `t` is written for it.
    fn branch_slot(&mut self, n: &str, t: Option<&str>, pat: &str) -> Result<Slot, String> {
        self.local_name(n)?;
        let Some(t) = t else {
            if !self.values.iter().any(|v| v == n) {
                self.values.push(n.to_string());
            }
            return Ok(Slot::Local(n.to_string(), Holds::Value));
        };
        let ty = match Ty::parse(t) {
            Ok(ty) if ty.is_function() => ty,
            _ => return Err(format!("{n}:{t} in {pat}: a name there takes a type where it holds a function value, as in (some f:num->num)")),
        };
        if let Some(k) = self.local_kind(n).filter(|k| *k != "function") {
            return Err(format!("{n} is a {k} variable, so it cannot hold a function value"));
        }
        self.fns.push((n.to_string(), ty.clone()));
        Ok(Slot::Local(n.to_string(), Holds::Fn(ty, Default::default())))
    }

    /// `(case PAT BODY ... [X])`, the items after `case` in `x`.
    pub(crate) fn case_form(&mut self, x: &Syn) -> Result<Pipe, String> {
        let items = &x.head_stage().expect("a call").items[1..];
        let whole = || "case needs a branch for a tag, which tells the type it takes apart".to_string();
        let (branches, value) = match items.len() % 2 {
            1 => (&items[..items.len() - 1], items.last()),
            _ => (items, None),
        };
        let mut pats = Vec::with_capacity(branches.len() / 2);
        for pair in branches.chunks(2) {
            pats.push(self.pattern(&pair[0])?);
        }
        let Some((_, alias, _)) = pats.iter().find_map(|p| p.tag.clone()) else { return Err(whole()) };
        let sum = alias.ty.sum().expect("an alias names a sum");
        let names: Vec<&str> = sum.tags.iter().map(|(n, _)| &**n).collect();
        let mut seen: Vec<usize> = Vec::new();
        for (k, p) in pats.iter().enumerate() {
            let Some((_, a, i)) = &p.tag else {
                if k + 1 < pats.len() {
                    return Err("the branch _ of case comes last".into());
                }
                continue;
            };
            let t = &a.tags[*i].name;
            let at = names.iter().position(|n| *n == &**t);
            let Some(at) = at.filter(|_| a.ty == alias.ty) else {
                return Err(format!("case takes {}; {t} is not one of its tags: {}", alias.shown(), names.join(" ")));
            };
            if seen.contains(&at) {
                return Err(format!("case has two branches for {t}"));
            }
            seen.push(at);
            if sum.tags[at].1.is_none() && !p.binds.is_empty() {
                return Err(format!("{t} carries no value: write {t}, not {}", p.text));
            }
        }
        let default = pats.last().is_some_and(|p| p.tag.is_none());
        let missing: Vec<&str> = names.iter().enumerate().filter(|(i, _)| !seen.contains(i)).map(|(_, n)| *n).collect();
        if !default && let Some(first) = missing.first() {
            return Err(format!("case on {} has no branch for {}: write {first} BODY, or _ BODY", alias.shown(), missing.join(" and ")));
        }
        let r = Ty::Var(alias.params.len() as u32);
        let outer = self.has_previous;
        let (values, fns) = (self.values.len(), self.fns.len());
        let mut out = Vec::with_capacity(pats.len() + 1);
        let mut params = Vec::with_capacity(pats.len() + 1);
        let mut shape = Vec::with_capacity(pats.len());
        for (p, pair) in pats.iter().zip(branches.chunks(2)) {
            let carries = p.tag.as_ref().map(|(_, a, i)| alias.tags[names.iter().position(|n| *n == &*a.tags[*i].name).expect("a tag of the sum")].carries.clone());
            let (form, on) = match &carries {
                Some(Some(c)) => (Form::Carried, Some(c.clone())),
                Some(None) => (Form::Bare, None),
                None => (Form::Whole, Some(alias.ty.clone())),
            };
            let mut steps = Vec::new();
            let mut renamed = Vec::new();
            match (p.binds.as_slice(), p.tuple) {
                ([], _) => {}
                (ns, true) => {
                    let mut slots = Vec::with_capacity(ns.len());
                    for (n, t) in ns {
                        slots.push(self.branch_slot(n, *t, &p.text)?);
                        renamed.push((n.to_string(), apart(n)));
                    }
                    steps.push(Pipe::Unpack(slots.into(), Arc::new(super::ast::given_value())));
                }
                ([(v, None)], false) => {
                    steps.push(self.bind(v, super::ast::given_value())?);
                    renamed.push((v.to_string(), apart(v)));
                }
                ([(v, Some(t))], false) => {
                    let slot = self.branch_slot(v, Some(t), &p.text)?;
                    steps.push(Pipe::Bind(slot, Arc::new(super::ast::given_value()), Default::default()));
                    renamed.push((v.to_string(), apart(v)));
                }
                _ => unreachable!("one name or a tuple"),
            }
            self.has_previous = on.is_some();
            let body = match form {
                Form::Bare => self.value_item(&pair[1], &r),
                _ => self.inside(|e| e.item_steps(&pair[1])),
            };
            self.has_previous = outer;
            steps.push(body?);
            let binds = steps.len() > 1;
            let body = super::defs::renamed(&super::elab::seq_of(steps), renamed)?;
            self.values.truncate(values);
            self.fns.truncate(fns);
            let name = p.tag.as_ref().map_or("_".into(), |(_, a, i)| a.tags[*i].name.to_string());
            params.push(Param { name, ty: on.map_or(r.clone(), |t| Ty::func(t, r.clone())), rep: Rep::One });
            shape.push((p.tag.as_ref().map(|(_, a, i)| super::sums::tag_id(&a.tags[*i].name)), form, p.text.clone(), binds));
            out.push(body);
        }
        let nothing_at: Vec<bool> = out.iter().map(|b| super::eval::step_kind(b) == super::eval::StepKind::Nothing).collect();
        let nothing = nothing_at.iter().all(|n| *n);
        if !nothing && let Some(k) = nothing_at.iter().position(|n| *n) {
            return Err(format!("the branch {} of case gives no value, where the others give one", shape[k].2));
        }
        let idle = default && missing.is_empty();
        let x = Param { name: "x".into(), ty: alias.ty.clone(), rep: Rep::One };
        let (last, result) = match nothing {
            true => {
                params.push(x);
                (None, Ty::Nothing)
            }
            false => (Some(x), r),
        };
        let sig = Sig { name: "case".into(), module: String::new(), params, last, result, pure: true, doc: String::new(), wheres: Vec::new(), settles: Default::default() };
        let key = format!("case {sig:?} {shape:?} {idle}");
        let branches = shape.into_iter().map(|(tag, form, pat, binds)| Branch { tag, form, pat, binds }).collect();
        let cases = Arc::new(Cases { branches, nothing, idle });
        let b = super::builtins::made(key, sig, move || Impl::Case(cases), false);
        if let Some(v) = value {
            out.push(self.value_item(v, &alias.ty)?);
            return Ok(Pipe::App(Fun::Builtin(b), out.into()));
        }
        let call = Pipe::App(Fun::Builtin(b.clone()), out.into());
        if self.has_previous {
            return Ok(call);
        }
        if nothing {
            return Ok(Pipe::FnValue(Arc::new(call)));
        }
        let x = b.sig.last.clone().expect("the value case takes apart");
        let apply = super::ast::Apply { head: super::ast::Head::Call { call: call.clone(), written: call, arity: b.sig.params.len() + 1, on_set: true }, holes: vec![x], takes_previous: false, result: b.sig.result.clone(), feed: Default::default() };
        Ok(Pipe::Apply(Arc::new(apply)))
    }
}
