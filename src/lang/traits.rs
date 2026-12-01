//! Traits (`docs/lang/traits.md`): the items `(trait ...)` and `(impl ...)`, the methods as
//! functions of their module, the constraints of signatures, how they are settled once a source
//! is read (`solve`), and the dictionaries a run passes to the functions with constraints.

use super::ast::{Args, Cell, Pipe};
use super::builtins::{Builtin, Impl};
use super::eval::{Env, In, Steps, Value};
use super::types::{Param, Rep, Sig, Ty};
use std::sync::{Arc, RwLock};

/// A trait: its methods, each a function of its module whose signature has the constraint
/// `a: NAME` on its variable 0, the trait's parameter.
pub struct Trait {
    pub name: String,
    pub module: String,
    pub letter: char,
    pub methods: Vec<&'static Builtin>,
    pub item: String,
    pub seq: u64,
}

impl Trait {
    pub fn full(&self) -> String {
        super::names::full(&self.module, &self.name)
    }

    /// The trait as the parse under way writes its name.
    pub fn shown(&self) -> String {
        super::names::with(|s| s.shown_trait(&self.full()))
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
    ws.sort_by(|(a, s), (b, t)| a.cmp(b).then_with(|| s.full().cmp(&t.full())));
    ws.dedup_by(|(a, s), (b, t)| a == b && s == t);
    ws
}

/// The constraints of a `def`, which a source settles once it is read; shared by the copies of
/// the definition.
#[derive(Clone, Default)]
pub struct WhereCell(Arc<RwLock<Wheres>>);

impl WhereCell {
    pub fn get(&self) -> Wheres {
        self.0.read().map(|w| w.clone()).unwrap_or_default()
    }

    pub fn set(&self, w: Wheres) {
        if let Ok(mut s) = self.0.write() {
            *s = w;
        }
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

/// An implementation `(impl (TRAIT TYPE) ...)`: the type with its letters as variables 0, 1,
/// ..., and a method for each of the trait's.
pub struct ImplDef {
    pub tr: Arc<Trait>,
    pub module: String,
    pub head: Ty,
    pub letters: Vec<char>,
    pub(crate) methods: Vec<Method>,
    pub item: String,
    pub seq: u64,
    /// The constraints on the letters the methods need, settled with the source it is in.
    context: WhereCell,
}

/// How a method of an implementation runs.
pub(crate) enum Method {
    /// A `def`: `call` calls it with its arguments given (`Slot::Given(i)`) and passes it the
    /// dictionaries of the implementation's context its constraints are (`vars` maps the
    /// variables of its signature to the letters).
    Def { def: Arc<super::defs::Def>, vars: Vec<u32>, call: Pipe, functions: Vec<bool> },
    /// An `extern`: its declaration, its constraints on the letters.
    Extern { sig: &'static Sig, imp: Impl },
}

impl ImplDef {
    /// `(TRAIT TYPE)` as its item writes it.
    pub fn shown(&self) -> String {
        format!("({} {})", self.tr.shown(), pattern(&self.head))
    }

    /// Its context: what the methods need of the types its letters stand for.
    pub fn context(&self) -> Wheres {
        self.context.get()
    }

    /// The context the methods need now, as far as their constraints are settled.
    fn needs(&self) -> Wheres {
        let mut out = Vec::new();
        for m in &self.methods {
            match m {
                Method::Def { def, vars, .. } => out.extend(def.wheres.get().into_iter().map(|(k, t)| (vars[k as usize], t))),
                Method::Extern { sig, .. } => out.extend(sig.wheres.iter().cloned()),
            }
        }
        sorted(out)
    }
}

impl std::fmt::Debug for ImplDef {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "{} in {}", self.item, self.module)
    }
}

impl PartialEq for ImplDef {
    fn eq(&self, o: &ImplDef) -> bool {
        self.seq == o.seq
    }
}

/// The implementation a run passes for a constraint, with the dictionaries of its context.
#[derive(Clone)]
pub struct Dict(Arc<(Arc<ImplDef>, Arc<[Dict]>)>);

impl Dict {
    pub fn implementation(&self) -> &ImplDef {
        &self.0.0
    }

    /// The method `m` of its trait on the values `vals` (`Value::None` for function arguments,
    /// which `args` holds) and `input`, in the run of `env`.
    pub(crate) fn run(&self, m: usize, args: &Args, vals: &[Value], input: In, env: &Env) -> Steps {
        match &self.0.0.methods[m] {
            Method::Def { call, functions, .. } => {
                let mut given = Vec::with_capacity(functions.len());
                for (i, f) in functions.iter().enumerate() {
                    given.push(Some(match f {
                        true => Value::Fn(env.closure_of(&args[i])?),
                        false => vals.get(i).cloned().unwrap_or(Value::None),
                    }));
                }
                env.in_method(given, self.0.1.clone(), || super::eval::step(call, input.value(), env))
            }
            Method::Extern { sig, imp } => {
                let ctx = self.0.0.context();
                let mine: Arc<[Dict]> = sig.wheres.iter().map(|w| self.0.1[ctx.iter().position(|c| c == w).expect("a constraint of the context")].clone()).collect();
                match imp {
                    Impl::Native(f) => env.with_state(std::rc::Rc::new(WhereDicts(mine)), || f(args, vals, input, env)),
                    _ => unreachable!("an extern method is native"),
                }
            }
        }
    }

    /// The method `m` of its trait on the values `vals` and `input`, called from Rust.
    pub fn call(&self, m: usize, vals: Vec<Value>, input: Value, env: &Env) -> Steps {
        static NONE: std::sync::LazyLock<Args> = std::sync::LazyLock::new(|| Vec::new().into());
        self.run(m, &NONE, &vals, In::Own(input), env)
    }
}

/// The dictionaries of the constraints of the native function that runs, by its `where`.
pub(crate) struct WhereDicts(pub(crate) Arc<[Dict]>);

impl Env<'_> {
    /// The dictionaries of the constraints of the native function that runs, in the order of
    /// its declaration's `where`.
    pub fn where_dicts(&self) -> Arc<[Dict]> {
        self.state::<WhereDicts>().map_or_else(|| Arc::from([]), |w| w.0.clone())
    }
}

/// How a call gets the dictionary of one constraint: made before the run, the run's own at a
/// position, or an implementation of dictionaries got so.
pub enum DictSrc {
    Built(Dict),
    Slot(u32),
    Impl(Arc<ImplDef>, Box<[DictSrc]>),
}

impl DictSrc {
    /// The dictionary, `run` the dictionaries of the run the call is in.
    pub fn get(&self, run: Option<&[Dict]>) -> Dict {
        match self {
            DictSrc::Built(d) => d.clone(),
            DictSrc::Slot(i) => run.expect("the dictionaries of the run")[*i as usize].clone(),
            DictSrc::Impl(i, subs) => Dict(Arc::new((i.clone(), subs.iter().map(|s| s.get(run)).collect()))),
        }
    }

    /// Whether it reads the run's dictionaries.
    pub fn reads_run(&self) -> bool {
        match self {
            DictSrc::Built(_) => false,
            DictSrc::Slot(_) => true,
            DictSrc::Impl(_, subs) => subs.iter().any(DictSrc::reads_run),
        }
    }
}

/// The variables of an obligation past this one are not of the signature: a type nothing tells.
pub(crate) const FREE: u32 = 1 << 24;

/// What an obligation needs: an implementation of a trait for its one type, or those a `def`'s
/// constraints need for the types its variables stand for.
#[derive(Clone)]
pub(crate) enum Want {
    Trait(Arc<Trait>),
    Def(WhereCell),
}

/// A need of a call (`cell`, of the function `who`), its types in the variables of the signature
/// of the function it is in (past `FREE` those of no variable of it).
#[derive(Clone)]
pub(crate) struct Ob {
    pub(crate) want: Want,
    pub(crate) args: Vec<Ty>,
    pub(crate) cell: Cell,
    pub(crate) who: String,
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
            let w = i.needs();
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
    for i in impls {
        for m in &i.methods {
            if let Method::Def { def, vars, call: Pipe::App(_, args), .. } = m {
                let ctx = i.context();
                let srcs: Arc<[DictSrc]> = def.wheres.get().iter().map(|(k, t)| DictSrc::Slot(ctx.iter().position(|(j, s)| *j == vars[*k as usize] && s == t).expect("a constraint of the context") as u32)).collect();
                if !srcs.is_empty() {
                    args.cell.set_dicts(srcs);
                }
            }
        }
    }
    for o in owners {
        write(&o.obs, &o.wheres.get()).map_err(|e| at(o, e))?;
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
    for ob in obs {
        let srcs = match &ob.want {
            Want::Trait(t) => vec![src(t, &ob.args[0], wheres, &ob.who)?],
            Want::Def(w) => w.get().iter().map(|(k, t)| src(t, &ob.args[*k as usize], wheres, &ob.who)).collect::<Result<_, _>>()?,
        };
        if srcs.is_empty() {
            continue;
        }
        match cells.iter_mut().find(|(c, _)| c.same(ob.cell)) {
            Some((_, v)) => v.extend(srcs),
            None => cells.push((ob.cell, srcs)),
        }
    }
    for (c, srcs) in cells {
        c.set_dicts(srcs.into());
    }
    Ok(())
}

/// How a call in a run with the constraints `wheres` gets the dictionary of `t` for `ty`.
fn src(t: &Arc<Trait>, ty: &Ty, wheres: &Wheres, who: &str) -> Result<DictSrc, String> {
    if let Ty::Var(k) = ty {
        return wheres.iter().position(|(j, s)| j == k && s == t).map(|i| DictSrc::Slot(i as u32)).ok_or_else(|| ambiguous(t, who));
    }
    let (imp, args) = find_for(t, ty, who)?;
    let subs = imp.context().iter().map(|(j, s)| src(s, &args[*j as usize], wheres, who)).collect::<Result<Vec<_>, _>>()?;
    Ok(match subs.iter().any(DictSrc::reads_run) {
        true => DictSrc::Impl(imp, subs.into()),
        false => DictSrc::Built(DictSrc::Impl(imp, subs.into()).get(None)),
    })
}

/// Adds to `set` the constraints on the signature's variables the obligation `ob` needs.
fn needs(ob: &Ob, set: &mut Wheres) -> Result<(), String> {
    match &ob.want {
        Want::Trait(t) => need(t, &ob.args[0], set, &ob.who),
        Want::Def(w) => w.get().iter().try_for_each(|(k, t)| need(t, &ob.args[*k as usize], set, &ob.who)),
    }
}

fn need(t: &Arc<Trait>, ty: &Ty, set: &mut Wheres, who: &str) -> Result<(), String> {
    if let Ty::Var(k) = ty {
        if *k >= FREE {
            return Err(ambiguous(t, who));
        }
        set.push((*k, t.clone()));
        return Ok(());
    }
    let (imp, args) = find_for(t, ty, who)?;
    imp.needs().iter().try_for_each(|(j, s)| need(s, &args[*j as usize], set, who))
}

fn ambiguous(t: &Trait, who: &str) -> String {
    format!("{who} needs {} for a type nothing tells: write the type of a parameter, as in x:TYPE", t.shown())
}

/// The implementation of `t` for `ty` and the types its letters stand for there; the error
/// where there is none.
fn find_for(t: &Arc<Trait>, ty: &Ty, who: &str) -> Result<(Arc<ImplDef>, Vec<Ty>), String> {
    if let Some(f) = find(t, ty) {
        return Ok(f);
    }
    let (tn, shown) = (t.shown(), ty.to_string());
    Err(match ty {
        Ty::Fn(..) => format!("{who}: {shown} has no {tn}: function values have no impls"),
        Ty::Tuple(_) => format!("{who}: {shown} has no {tn}: a tuple has no impls"),
        Ty::Sum(s) | Ty::Rec(s) if s.hint.0.is_none() => format!("{who}: {shown} has no {tn}: write (impl ({tn} ALIAS) ...) for an alias of it"),
        _ => format!("{who}: {shown} has no {tn}: write (impl ({tn} {}) ...)", pattern(ty)),
    })
}

/// The implementation of `t` for `ty` among those of the modules read, and the types its
/// letters stand for.
pub(crate) fn find(t: &Arc<Trait>, ty: &Ty) -> Option<(Arc<ImplDef>, Vec<Ty>)> {
    super::names::with(|s| {
        s.impls.iter().filter(|i| *i.tr == **t).find_map(|i| {
            let mut got = vec![None; i.letters.len()];
            matches(&i.head, ty, &mut got).then(|| (i.clone(), got.into_iter().map(|g| g.unwrap_or(Ty::Any)).collect()))
        })
    })
}

/// Whether `ty` is `head` with its variables standing for the types `got` gives them.
fn matches(head: &Ty, ty: &Ty, got: &mut Vec<Option<Ty>>) -> bool {
    match (head, ty) {
        (Ty::Var(k), t) => match &got[*k as usize] {
            Some(u) => u == t,
            None => {
                got[*k as usize] = Some(t.clone());
                true
            }
        },
        (Ty::List(a), Ty::List(b)) | (Ty::Opt(a), Ty::Opt(b)) | (Ty::Returned(a), Ty::Returned(b)) => matches(a, b, got),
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

/// The type of an implementation for a type like `t`: `num`, `(opt a)`, `[a]`, `a?`.
fn pattern(t: &Ty) -> String {
    let letters = |n: usize| (0..n).map(|i| ((b'a' + i as u8) as char).to_string()).collect::<Vec<_>>().join(" ");
    match t {
        Ty::Foreign(e, ts) if !ts.is_empty() => format!("({} {})", e.name(), letters(ts.len())),
        Ty::Sum(s) | Ty::Rec(s) => match &s.hint.0 {
            Some(h) if h.1.is_empty() => super::sums::shown_alias(&h.0),
            Some(h) => format!("({} {})", super::sums::shown_alias(&h.0), letters(h.1.len())),
            None => t.to_string(),
        },
        Ty::List(_) => "[a]".into(),
        Ty::Opt(_) => "a?".into(),
        t => t.to_string(),
    }
}

/// The method of full name `f`.
pub fn method(f: &str) -> Option<&'static Builtin> {
    if !f.contains('.') {
        return None;
    }
    super::names::with(|s| s.methods.get(f).copied())
}

/// The trait the written name `w` names where this parse sees it.
pub fn lookup(w: &str) -> Result<Option<Arc<Trait>>, String> {
    super::names::with(|s| s.resolve_type(w).map(|f| f.and_then(|f| s.traits.get(&f).cloned())))
}

/// The items of the traits and implementations the module `m` defines, in the order read.
pub fn items_of(m: &str) -> Vec<String> {
    let mut all: Vec<(u64, String)> = super::names::with(|s| {
        let traits = s.traits.values().filter(|t| t.module == m).map(|t| (t.seq, t.item.clone()));
        traits.chain(s.impls.iter().filter(|i| i.module == m).map(|i| (i.seq, i.item.clone()))).collect()
    });
    all.sort();
    all.into_iter().map(|(_, i)| i).collect()
}

fn next_seq() -> u64 {
    static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
}

/// Reads the item `(trait ...)` of the module of the parse under way: the trait, its methods as
/// functions of the module.
pub(crate) fn trait_item(item: &str, defs: &super::defs::Defs) -> Result<(), String> {
    let toks = super::lexer::lex(item)?;
    let (name, params, methods) = super::reader::trait_item(&toks)?;
    let own = super::names::own();
    if !super::names::is_part(&name) {
        return Err(format!("a trait is defined in its own module: write (trait ({} a) ...)", super::names::split(&name).1));
    }
    let letter = match &params[..] {
        [p] if p.len() == 1 && p.as_bytes()[0].is_ascii_lowercase() => p.chars().next().unwrap(),
        _ => return Err(format!("{name}: the parameter of a trait is one letter, as in ({name} a); found ({name} {})", params.join(" "))),
    };
    if super::types::Elem::named(&name).is_some() || ["num", "text", "any"].contains(&name.as_str()) {
        return Err(format!("trait {name} has the name of a type"));
    }
    let full = super::names::full(&own, &name);
    if super::names::with(|s| s.aliases.contains_key(&full)) {
        return Err(format!("{name} is defined in module {own} as a type and as a trait"));
    }
    if super::names::with(|s| s.traits.contains_key(&full)) {
        return Err(format!("trait {name} is defined twice in module {own}"));
    }
    let seq = next_seq();
    let light = Arc::new(Trait { name: name.clone(), module: own.clone(), letter, methods: Vec::new(), item: item.trim().to_string(), seq });
    let mut built = Vec::new();
    for (i, m) in methods.iter().enumerate() {
        if methods[..i].iter().any(|n| n.name == m.name) {
            return Err(format!("{name} has two methods named {}", m.name));
        }
        if let Some(a) = m.attrs.iter().find(|a| *a != "pure") {
            return Err(format!("a method is @pure or has no attribute; found @{a}"));
        }
        let mut vars = vec![letter];
        let mut params = Vec::new();
        for (n, t, many) in &m.params {
            if *many {
                return Err(format!("{}: a method's parameter is written once, not {n}:{t}...", m.name));
            }
            let ty = Ty::parse_in(t, Some(&mut vars)).map_err(|e| known_in(e, item))?;
            params.push(Param { name: n.clone(), ty, rep: Rep::One });
        }
        let result = match &m.result {
            Some(r) => Ty::parse_in(r, Some(&mut vars)).map_err(|e| known_in(e, item))?,
            None => return Err(format!("{}: a method gives a value: write its type after ({} ...)", m.name, m.name)),
        };
        if let Some(c) = vars.get(1) {
            return Err(format!("unknown type {c} in {item}"));
        }
        let taken = super::names::with(|s| s.has(&own, &m.name)) || super::vars::position(&super::names::full(&own, &m.name)).is_some();
        if taken {
            let kind = match () {
                _ if super::sums::ctor(&super::names::full(&own, &m.name)).is_some() => "a tag".to_string(),
                _ if defs.get_full(&super::names::full(&own, &m.name)).is_some() => "a def".to_string(),
                _ if let Some(b) = method(&super::names::full(&own, &m.name)) => format!("a method of {}", b.sig.wheres.first().map_or("", |(_, t)| t.name.as_str())),
                _ if super::vars::position(&super::names::full(&own, &m.name)).is_some() => "a variable".to_string(),
                _ => "a function".to_string(),
            };
            return Err(format!("{} is defined in module {own} as a method of {name} and as {kind}", m.name));
        }
        let last = params.pop();
        built.push((m.name.clone(), Sig { name: m.name.clone(), module: own.clone(), params, last, result, timed: false, eq: false, pure: m.attrs.iter().any(|a| a == "pure"), doc: format!("A method of {name}."), wheres: Vec::new() }));
    }
    let methods: Vec<&'static Builtin> = built
        .into_iter()
        .enumerate()
        .map(|(k, (_, mut sig))| {
            sig.wheres = vec![(0, light.clone())];
            let key = format!("method {} {seq} {k}", sig.name);
            super::builtins::made(key, sig, || Impl::Method(k), true)
        })
        .collect();
    let tr = Arc::new(Trait { methods, name, module: own.clone(), letter, item: item.trim().to_string(), seq });
    super::names::parsed_mut(|p| p.space.add_trait(&own, tr));
    Ok(())
}

fn known_in(e: String, item: &str) -> String {
    match e.split_once("; known:") {
        Some((a, b)) if e.starts_with("unknown type") => format!("{a} in {item}; known:{b}"),
        None if e.starts_with("unknown type") => format!("{e} in {item}"),
        _ => e,
    }
}

/// The items inside the parentheses of `item` after its first `skip` items, as written.
fn inner_items(item: &str, skip: usize) -> Vec<String> {
    let (mut out, mut depth, mut start, mut seen) = (Vec::new(), 0i32, 0, 0);
    let (mut in_str, mut esc) = (false, false);
    for (i, c) in item.char_indices() {
        if in_str {
            match c {
                _ if esc => esc = false,
                '\\' => esc = true,
                '"' => in_str = false,
                _ => {}
            }
            continue;
        }
        match c {
            '"' => in_str = true,
            '(' => {
                if depth == 1 {
                    start = i;
                }
                depth += 1;
            }
            ')' => {
                depth -= 1;
                if depth == 1 {
                    seen += 1;
                    if seen > skip {
                        out.push(item[start..=i].to_string());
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
    pub(crate) defs: Vec<(Arc<super::defs::Def>, Owner)>,
}

/// Reads the item `(impl ...)` of the module of the parse under way, its `def` methods to be
/// held from the place `slot` of the program; `registered` where the source may write
/// `extern` methods; the names of the functions its methods use are added to `used`.
pub(crate) fn impl_item(item: &str, defs: &super::defs::Defs, slot: usize, registered: bool, used: &mut Vec<String>) -> Result<Read, String> {
    let toks = super::lexer::lex(item)?;
    let (tname, head_text) = super::reader::impl_head(&toks)?;
    let own = super::names::own();
    let tr = match lookup(&tname)? {
        Some(t) => t,
        None => {
            let known: Vec<String> = super::names::with(|s| s.traits.values().map(|t| t.name.clone()).collect());
            return Err(super::warn::unknown(format!("unknown trait {tname}"), &tname, known.iter().map(String::as_str)));
        }
    };
    let mut letters = Vec::new();
    let head = Ty::parse_in(&head_text, Some(&mut letters)).map_err(|e| known_in(e, item))?;
    let shown = format!("(impl ({} {head_text}))", tr.shown());
    let bad = || format!("the type of an impl is a type with distinct letters as its parameters, as in (opt a); found {head_text}");
    let distinct = |ts: &[Ty]| ts.len() == letters.len() && ts.iter().enumerate().all(|(i, t)| *t == Ty::Var(i as u32));
    let module = match &head {
        Ty::Num | Ty::Text if letters.is_empty() => String::new(),
        Ty::List(e) | Ty::Opt(e) if **e == Ty::Var(0) && letters.len() == 1 => String::new(),
        Ty::Foreign(e, ts) if distinct(ts) => e.ty().module.to_string(),
        Ty::Sum(s) | Ty::Rec(s) => match &s.hint.0 {
            Some(h) if distinct(&h.1) => super::names::split(&h.0).0.to_string(),
            _ => return Err(bad()),
        },
        _ => return Err(bad()),
    };
    if own != tr.module && own != module {
        let of = if module.is_empty() { format!("{head_text} (the language)") } else { format!("{head_text} ({module})") };
        return Err(format!("{shown} is written in module {own}; an impl is written in the module of {} ({}) or of {of}", tr.shown(), tr.module));
    }
    if let Some(o) = super::names::with(|s| s.impls.iter().find(|i| i.tr == tr && super::flow::unifiable(&i.head, &head)).cloned()) {
        return Err(format!("{} {} is implemented in {} and in {own}: one impl for a type", tr.shown(), pattern(&head), o.module));
    }
    let seq = next_seq();
    let names: Vec<&str> = tr.methods.iter().map(|b| b.name).collect();
    let mut written: Vec<Option<String>> = vec![None; tr.methods.len()];
    for sub in inner_items(item, 1) {
        let stoks = super::lexer::lex(&sub)?;
        let found = || format!("expected (def (METHOD PARAM ...) BODY) in {shown}, found {sub}");
        let name = match stoks.get(1) {
            Some(super::lexer::Tok::Name(k)) if k == "def" || k == "extern" => {
                let mut i = 2;
                while stoks.get(i) == Some(&super::lexer::Tok::At) {
                    i += 2;
                }
                match (stoks.get(i), stoks.get(i + 1)) {
                    (Some(super::lexer::Tok::Open), Some(super::lexer::Tok::Name(n))) => n.clone(),
                    _ => return Err(found()),
                }
            }
            _ => return Err(found()),
        };
        let Some(k) = names.iter().position(|n| *n == name) else {
            return Err(format!("{name} is no method of {}; its methods: {}", tr.shown(), names.join(" ")));
        };
        if written[k].is_some() {
            return Err(format!("{shown} writes {name} twice"));
        }
        written[k] = Some(sub);
    }
    let mut methods = Vec::with_capacity(names.len());
    let mut out = Vec::new();
    for (b, sub) in tr.methods.iter().zip(written) {
        let Some(sub) = sub else {
            let ps: Vec<&str> = b.sig.params.iter().chain(&b.sig.last).map(|p| p.name.as_str()).collect();
            return Err(format!("{shown} has no {}: write (def ({} {}) ...)", b.name, b.name, ps.join(" ")));
        };
        let mut sig = b.sig.clone();
        sig.wheres = Vec::new();
        for p in sig.params.iter_mut().chain(sig.last.as_mut()) {
            p.ty = super::sums::subst(&p.ty, std::slice::from_ref(&head));
        }
        sig.result = super::sums::subst(&sig.result, std::slice::from_ref(&head));
        if sub.starts_with("(extern") {
            if !registered {
                return Err(super::lexer::NO_EXTERN.into());
            }
            methods.push(extern_method(&sub, &sig, &letters, &tr, &head_text)?);
            continue;
        }
        let (d, vars) = super::defs::method_definition(&sub, defs, &sig, &shown, used)?;
        let body = match &d.value {
            Some(v) => Pipe::app("filter", vec![v.clone()]),
            None => d.pipe.clone(),
        };
        let what = format!("def ({}) in {shown}", std::iter::once(d.name.as_str()).chain(d.params.iter().map(|p| p.name.as_str())).chain(d.input.as_deref()).collect::<Vec<_>>().join(" "));
        let def = Arc::new(super::defs::Def { method: true, ..super::defs::Def::of(&d, Arc::new(body), Some(slot + out.len())) });
        if sig.pure && !super::check::pure_body(def.value.as_ref().unwrap_or(&def.body), &[]) {
            return Err(format!("{shown}: {} is @pure in {}, and its body is not pure", b.name, tr.shown()));
        }
        let args: Vec<Pipe> = (0..sig.params.len()).map(|i| Pipe::Var(super::ast::Slot::Given(i))).collect();
        let functions = sig.params.iter().map(|p| matches!(p.ty, Ty::Fn(..))).collect();
        let call = Pipe::App(super::ast::Fun::Def(Arc::new(super::defs::Call::new(&def, &args)?)), args.into());
        out.push((def.clone(), Owner { what, wheres: def.wheres.clone(), obs: d.obs, before: None }));
        methods.push(Method::Def { def, vars, call, functions });
    }
    let imp = Arc::new(ImplDef { tr, module: own, head, letters, methods, item: item.trim().to_string(), seq, context: WhereCell::default() });
    super::names::parsed_mut(|p| p.space.add_impl(imp.clone()));
    Ok(Read { imp, defs: out })
}

/// The `extern` method `sub` of the implementation of `tr` for `head`, whose signature is to be
/// `sig`, its letters `letters`.
fn extern_method(sub: &str, sig: &Sig, letters: &[char], tr: &Trait, head: &str) -> Result<Method, String> {
    let e = super::reader::extern_item(&super::lexer::lex(sub)?)?;
    let mut vars = letters.to_vec();
    let mut params = Vec::new();
    for (n, t, many) in &e.params {
        params.push(Param { name: n.clone(), ty: Ty::parse_in(t, Some(&mut vars))?, rep: if *many { Rep::Many } else { Rep::One } });
    }
    let result = match &e.result {
        Some(r) => Ty::parse_in(r, Some(&mut vars))?,
        None => Ty::Nothing,
    };
    let last = params.pop();
    let mut wheres = Vec::new();
    for (v, ts) in &e.wheres {
        let Some(k) = vars.iter().position(|c| v.len() == 1 && v.starts_with(*c)) else { return Err(format!("unknown type {v} in {sub}")) };
        for t in ts {
            let t = lookup(t)?.ok_or_else(|| format!("unknown trait {t}"))?;
            wheres.push((k as u32, t));
        }
    }
    let name = format!("({} {head}).{}", tr.name, e.name);
    let got = Sig { name, module: super::names::own(), params, last, result, timed: false, eq: false, pure: e.attrs.iter().any(|a| a == "pure"), doc: String::new(), wheres: sorted(wheres) };
    if !got.same_shape(sig) {
        return Err(format!("{sub}: the method {} of ({} {head}) is declared {sig}", e.name, tr.name));
    }
    if sig.pure && !got.pure {
        return Err(format!("(impl ({} {head})): {} is @pure in {}, and its extern is not", tr.name, e.name, tr.name));
    }
    let sig: &'static Sig = Box::leak(Box::new(got));
    let imp = super::host::implementation(sig).ok_or_else(|| format!("{}: no implementation", sig.full()))?;
    Ok(Method::Extern { sig, imp })
}
