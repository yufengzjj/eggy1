//! The junction declarations (`docs/lang/sums.md` section 7): for an outer constructor of a
//! type, how a value of it is fed where a function takes what it holds (its bind), made one of
//! it (its pure), turned into a list, and the function a hint names. The registered sources
//! declare them by `(junction ...)` items, on a sum or on a foreign type carried as `seq`, read
//! once per process, which the junction rule (`infer::Infer::decide`) looks up.

use super::reader::JunctionItem;
use super::rep::Carrier;
use super::types::{Elem, Hint, Sum, Ty};
use std::sync::{Arc, LazyLock};

/// A `(junction ...)` item: its module, its head and text as written, and what it declares.
#[derive(Debug)]
pub struct Decl {
    pub module: String,
    pub head: String,
    pub item: String,
    pub on: On,
}

/// What a junction is declared on.
#[derive(Debug)]
pub enum On {
    Sum(SumJunction),
    /// A foreign type of one parameter carried as `seq`, `(bind seq)`: its bind calls on each
    /// element, its pure is the sequence of one element.
    Seq(Elem),
}

/// The junction of a sum: its alias, the tags of the structure it hangs on in the order of the
/// sum, each with whether it carries a value, the tag its bind takes apart and its pure makes,
/// whether it converts to the type with the `seq` junction, and the function its hint names.
#[derive(Debug)]
pub struct SumJunction {
    pub alias: Arc<str>,
    tags: Vec<(Arc<str>, bool)>,
    bind_at: usize,
    pub bind_id: u32,
    pub to_seq: bool,
    pub default: Option<String>,
}

/// An outer constructor with a junction declaration: the foreign type carried as `seq` that
/// has one, or a declared sum.
#[derive(Clone, Copy, Debug)]
pub enum Ctor {
    Seq,
    Sum(&'static SumJunction),
}

impl PartialEq for Ctor {
    fn eq(&self, o: &Ctor) -> bool {
        match (self, o) {
            (Ctor::Seq, Ctor::Seq) => true,
            (Ctor::Sum(a), Ctor::Sum(b)) => std::ptr::eq(*a, *b),
            _ => false,
        }
    }
}

impl Ctor {
    /// The type of this constructor around `t`.
    pub fn make(self, t: Ty) -> Ty {
        match self {
            Ctor::Seq => Ty::Foreign(table().seq.expect("a seq junction is declared"), Arc::new([t])),
            Ctor::Sum(d) => d.instance(t),
        }
    }

    /// Whether a value of it is converted to one of `n`: a declared sum's `(to [a])`.
    pub fn converts(self, n: Ctor) -> bool {
        matches!((self, n), (Ctor::Sum(d), Ctor::Seq) if d.to_seq)
    }
}

impl SumJunction {
    /// Whether the sum `s` has the structure this declaration hangs on; the type its bind tag
    /// carries.
    fn inner<'t>(&self, s: &'t Sum) -> Option<&'t Ty> {
        if s.tags.len() != self.tags.len() || !s.tags.iter().zip(&self.tags).all(|((n, c), (m, v))| n == m && c.is_some() == *v) {
            return None;
        }
        s.tags[self.bind_at].1.as_ref()
    }

    /// Its alias given `t` for its parameter.
    pub fn instance(&self, t: Ty) -> Ty {
        let tags = self.tags.iter().enumerate().map(|(i, (n, _))| (n.clone(), (i == self.bind_at).then(|| t.clone()))).collect();
        Ty::Sum(Arc::new(Sum { tags, hint: Hint(Some(Arc::new((self.alias.clone(), Arc::new([t]))))) }))
    }
}

impl Decl {
    fn sum(&self) -> Option<&SumJunction> {
        match &self.on {
            On::Sum(s) => Some(s),
            On::Seq(_) => None,
        }
    }
}

/// The junction declarations of the registered sources in the order read, and the foreign type
/// of the one on a type carried as `seq`.
pub struct Table {
    pub decls: Vec<Decl>,
    pub seq: Option<Elem>,
}

/// The outer constructor of `t` that has a junction declaration, and the type it holds.
#[inline]
pub fn outer(t: &Ty) -> Option<(Ctor, &Ty)> {
    match t {
        Ty::Foreign(e, ts) if Some(*e) == table().seq => Some((Ctor::Seq, &ts[0])),
        Ty::Sum(s) => sum_decl(s),
        _ => None,
    }
}

/// The declaration of the sum `s` and the type its bind tag carries.
#[inline]
pub fn sum_decl(s: &Sum) -> Option<(Ctor, &Ty)> {
    table().decls.iter().filter_map(Decl::sum).find_map(|d| d.inner(s).map(|e| (Ctor::Sum(d), e)))
}

/// The type a sum with a declared junction holds where `t` is one: `X` of `X?`.
#[inline]
pub fn unwrapped(t: &Ty) -> Option<&Ty> {
    match t {
        Ty::Sum(s) => sum_decl(s).map(|(_, e)| e),
        _ => None,
    }
}

/// The type the declared sum `t` holds and the full name of its `default` (`opt.else` of `X?`).
pub fn defaulted(t: &Ty) -> Option<(&Ty, &'static str)> {
    let Ty::Sum(s) = t else { return None };
    let (Ctor::Sum(d), e) = sum_decl(s)? else { return None };
    Some((e, d.default.as_deref()?))
}

/// The value the pure of the declared sum makes of `v`: the one sum the registered sources
/// declare a junction on, so a feed need not record which.
#[inline]
pub fn pure(v: super::eval::Value) -> super::eval::Value {
    static TAG: LazyLock<u32> = LazyLock::new(|| table().decls.iter().find_map(Decl::sum).map_or(u32::MAX, |d| d.bind_id));
    super::eval::Value::Sum(*TAG, Some(std::rc::Rc::new(v)))
}

/// The junction declarations of the registered sources.
pub fn table() -> &'static Table {
    static T: LazyLock<Table> = LazyLock::new(|| {
        let mut decls: Vec<Decl> = Vec::new();
        let mut tos: Vec<(JunctionItem, Vec<char>, &str, usize)> = Vec::new();
        for (module, text) in super::source::CORE_SOURCES.iter().chain(super::host::SOURCES.iter()) {
            let items = super::builtins::declarations(text, "(junction").unwrap_or_else(|e| panic!("the source of {module}: {e}"));
            for (n, _, item) in items {
                let read = || -> Result<(Decl, Option<(JunctionItem, Vec<char>)>), String> {
                    let j = super::reader::junction_item(&super::lexer::lex(&item)?)?;
                    if let Some(e) = Elem::named(&j.name) {
                        let d = seq_declaration(&j, e, module, &item)?;
                        if e.ty().module != *module {
                            return Err(format!("junction {}: {} is a type of module {}, where its junction is declared", j.head, j.name, e.ty().module));
                        }
                        if let Some(o) = decls.iter().find(|o| matches!(o.on, On::Seq(_))) {
                            return Err(match o.on {
                                On::Seq(x) if x == e => twice(&d, o),
                                _ => format!("junction {}: the registered sources declare a junction on one type carried as seq, and {} in {} has one", d.head, o.head, o.module),
                            });
                        }
                        return Ok((d, None));
                    }
                    let (ty, letters) = registered_alias(text, &j)?;
                    let d = declaration(&j, &ty, &letters, module, &item)?;
                    let tags = &d.sum().expect("a sum junction").tags;
                    if let Some(o) = decls.iter().find(|o| o.sum().is_some_and(|s| s.tags == *tags)) {
                        return Err(twice(&d, o));
                    }
                    if let Some(o) = decls.iter().find(|o| o.sum().is_some()) {
                        return Err(format!("junction {}: the registered sources declare a junction on one sum, and {} in {} has one", d.head, o.head, o.module));
                    }
                    Ok((d, Some((j, letters))))
                };
                let (d, to) = read().unwrap_or_else(|e| panic!("the source of {module}, line {n}: {e}"));
                if let Some((j, letters)) = to {
                    tos.push((j, letters, module, n));
                }
                decls.push(d);
            }
        }
        let seq = decls.iter().find_map(|d| match d.on {
            On::Seq(e) => Some(e),
            On::Sum(_) => None,
        });
        for (j, letters, module, n) in tos {
            to_fits(&j, &letters, seq).unwrap_or_else(|e| panic!("the source of {module}, line {n}: {e}"));
        }
        Table { decls, seq }
    });
    &T
}

/// The error where `d` hangs on the structure or type `o` is declared on.
fn twice(d: &Decl, o: &Decl) -> String {
    format!("junction {} is declared in {} and in {}: a structure has one junction", d.head, o.module, d.module)
}

/// The alias `j` names in the registered source `text`: its type and parameters.
fn registered_alias(text: &str, j: &JunctionItem) -> Result<(Ty, Vec<char>), String> {
    for (_, _, item) in super::builtins::declarations(text, "(type")? {
        let t = super::reader::type_item(&super::lexer::lex(&item)?)?;
        if t.name == j.name {
            let letters: Vec<char> = t.params.iter().filter_map(|p| p.chars().next()).collect();
            return Ok((Ty::parse_alias(&t.body, &t.name, &letters)?.0, letters));
        }
    }
    Err(format!("junction {}: {} is not a type of its module", j.head, j.name))
}

/// The declaration `j` makes of the foreign type `e` in `module`: a type of one parameter
/// carried as `seq`, with the clause `(bind seq)` alone.
fn seq_declaration(j: &JunctionItem, e: Elem, module: &str, item: &str) -> Result<Decl, String> {
    let head = &j.head;
    let t = e.ty();
    if t.carrier != Carrier::Seq {
        return Err(format!("junction {head}: {} is carried as {}; a foreign type has a junction where it is carried as seq", j.name, t.carrier.name()));
    }
    if j.params != t.params {
        return Err(format!("junction {head}: write the type with its parameter as its declaration does, ({} {})", j.name, t.params.join(" ")));
    }
    match j.bind.as_deref() {
        Some("seq") => {}
        Some(b) => return Err(format!("junction {head}: bind {b}: {} is carried as seq, whose bind is written (bind seq)", j.name)),
        None => return Err(format!("junction {head}: write its bind, (bind seq)")),
    }
    if j.to.is_some() {
        return Err(format!("junction {head}: a type carried as seq has no (to ...)"));
    }
    if j.default.is_some() {
        return Err(format!("junction {head}: a type carried as seq has no (default ...)"));
    }
    Ok(Decl { module: module.to_string(), head: head.clone(), item: item.trim().to_string(), on: On::Seq(e) })
}

/// The declaration `j` makes of the alias of type `ty` and parameters `letters` in `module`:
/// a sum of one parameter, whose bind tag carries that parameter and whose other tags carry
/// nothing; its `to` is checked by `to_fits`.
fn declaration(j: &JunctionItem, ty: &Ty, letters: &[char], module: &str, item: &str) -> Result<Decl, String> {
    let head = &j.head;
    let Some(s) = ty.sum() else { return Err(format!("junction {head}: {} is no sum", j.name)) };
    let [letter] = letters else { return Err(format!("junction {head}: a junction is declared on a type of one parameter, as in (junction (opt a) ...)")) };
    match &j.params[..] {
        [p] if p.chars().eq([*letter]) => {}
        _ => return Err(format!("junction {head}: write the type with its parameter as its alias does, ({} {letter})", j.name)),
    }
    let Some(bind) = &j.bind else { return Err(format!("junction {head}: write the tag its bind takes apart, (bind TAG)")) };
    if bind == "seq" {
        return Err(format!("junction {head}: bind seq: seq is the carrier of a foreign type; {head} is a sum, whose bind takes apart one of its tags"));
    }
    let names: Vec<&str> = s.tags.iter().map(|(n, _)| &**n).collect();
    let Some(bind_at) = names.iter().position(|n| n == bind) else {
        return Err(format!("junction {head}: bind {bind}: {bind} is not a tag of {}; its tags: {}", j.name, names.join(" ")));
    };
    match &s.tags[bind_at].1 {
        Some(Ty::Var(0)) => {}
        Some(t) => return Err(format!("junction {head}: bind {bind}: the tag of the bind carries {letter}, the parameter; {bind} carries {t}")),
        None => return Err(format!("junction {head}: bind {bind}: the tag of the bind carries {letter}, the parameter; {bind} carries no value")),
    }
    if let Some((n, Some(t))) = s.tags.iter().enumerate().find(|(i, t)| *i != bind_at && t.1.is_some()).map(|(_, t)| t) {
        return Err(format!("junction {head}: bind {bind}: the other tags of {head} carry no value; {n} carries {t}"));
    }
    Ok(Decl {
        module: module.to_string(),
        head: head.clone(),
        item: item.trim().to_string(),
        on: On::Sum(SumJunction {
            alias: super::names::full(module, &j.name).into(),
            tags: s.tags.iter().map(|(n, c)| (n.clone(), c.is_some())).collect(),
            bind_at,
            bind_id: super::sums::tag_id(bind),
            to_seq: j.to.is_some(),
            default: j.default.as_ref().map(|f| super::names::full(module, f)),
        }),
    })
}

/// Checks the `(to T)` of the sum junction `j` of the parameter `letters`: `T` read as a type
/// is `seq`, the foreign type with the `seq` junction, of that parameter.
fn to_fits(j: &JunctionItem, letters: &[char], seq: Option<Elem>) -> Result<(), String> {
    let Some(to) = &j.to else { return Ok(()) };
    let head = &j.head;
    let mut vars = letters.to_vec();
    let t = Ty::parse_in(to, Some(&mut vars)).map_err(|e| format!("junction {head}: to {to}: {e}"))?;
    let param = || Arc::new([Ty::Var(0)]) as Arc<[Ty]>;
    match (&t, seq) {
        (Ty::Foreign(e, ts), Some(s)) if *e == s && *ts == param() && vars.len() == letters.len() => Ok(()),
        (Ty::Foreign(e, ts), _) if e.ty().carrier == Carrier::Seq && *ts == param() && vars.len() == letters.len() => Err(format!("junction {head}: to {to}: {to} has no junction (bind seq)")),
        (_, Some(s)) => {
            let k = letters[0] as u32 - u32::from(b'a');
            let wanted = Ty::Foreign(s, Arc::new([Ty::Var(k)])).shown(&mut (0..=k).collect::<Vec<u32>>());
            Err(format!("junction {head}: to {to}: a junction converts to {wanted}, the list of its parameter"))
        }
        (_, None) => Err(format!("junction {head}: to {to}: a junction converts to the type with the junction (bind seq), which no registered source declares")),
    }
}

/// Reads the item `(junction ...)` of the module of the parse under way, `registered` where a
/// registered source writes it: checked as `table` does, its `default` the function of two
/// parameters `(F d:a x:(NAME a)) a`. Only the registered sources declare one.
pub(crate) fn item(item: &str, defs: &super::defs::Defs, registered: bool) -> Result<(), String> {
    let j = super::reader::junction_item(&super::lexer::lex(item)?)?;
    let own = super::names::own();
    let not_here = || format!("junction {}: a junction is declared only in the sources the language and the host register", j.head);
    if let Some(e) = Elem::named(&j.name) {
        seq_declaration(&j, e, &own, item)?;
        if e.ty().module != own {
            return Err(format!("junction {}: {} is a type of module {}, where its junction is declared", j.head, j.name, e.ty().module));
        }
        return match registered && table().seq == Some(e) {
            true => Ok(()),
            false => Err(not_here()),
        };
    }
    let Some(alias) = super::sums::lookup(&j.name)? else { return Err(format!("junction {}: unknown type {}", j.head, j.name)) };
    if alias.module != own {
        return Err(format!("junction {}: {} is a type of module {}, where its junction is declared", j.head, j.name, alias.module));
    }
    let d = declaration(&j, &alias.ty, &alias.params, &own, item)?;
    to_fits(&j, &alias.params, table().seq)?;
    if let Some(f) = &j.default {
        default_fits(&j, f, &alias, defs)?;
    }
    let tags = &d.sum().expect("a sum junction").tags;
    match table().decls.iter().find(|o| o.sum().is_some_and(|s| s.tags == *tags)) {
        Some(o) if registered && o.sum().is_some_and(|s| Some(&s.alias) == d.sum().map(|s| &s.alias)) => Ok(()),
        Some(o) => Err(twice(&d, o)),
        None => Err(not_here()),
    }
}

/// Checks that `f`, the default of `j`, is a function `(F d:a x:(NAME a)) a`.
fn default_fits(j: &JunctionItem, f: &str, alias: &super::sums::Alias, defs: &super::defs::Defs) -> Result<(), String> {
    let wanted = || format!("junction {}: default {f}: the default is a function (F d:a x:{}) a", j.head, alias.instance(&[Ty::Var(0)]));
    let general = |params: &[Ty], last: &Ty, result: &Ty| matches!(params, [Ty::Var(0)]) && *last == alias.instance(&[Ty::Var(0)]) && *result == Ty::Var(0);
    let Some(full) = super::names::resolve(f) else { return Err(format!("junction {}: default {f}: unknown function {f}", j.head)) };
    if let Some(n) = defs.get_full(&full) {
        let Some(def) = &n.def else { return Err(wanted()) };
        if !def.inline {
            let s = &n.sig;
            let params: Vec<Ty> = s.params.iter().map(|p| p.ty.clone()).collect();
            return match &s.last {
                Some(l) if general(&params, &l.ty, &s.result) => Ok(()),
                _ => Err(wanted()),
            };
        }
        let call = super::defs::Call::new(def, &[])?;
        let names: Vec<String> = def.params.iter().map(|p| p.name.clone()).chain(def.input.clone()).collect();
        let open: Vec<Option<Ty>> = vec![None; names.len()];
        let values: Vec<usize> = (0..names.len()).collect();
        let wheres = super::traits::WhereCell::default();
        let check = super::flow::DefCheck { wheres: &wheres, link: false, what: "default", full: &full, names: &names, params: &open, lead: def.input.as_ref().map(|_| names.len() - 1), input: None, result: None, body: &call.own, values: &values };
        let types = super::flow::check_defs(&[check]).map_err(|e| format!("{}: {e}", wanted()))?.pop().expect("the types of the default");
        let last = if def.input.is_some() { types.input.clone() } else { types.params.last().cloned().unwrap_or(Ty::Nothing) };
        let params = &types.params[..types.params.len() - usize::from(def.input.is_none())];
        return match general(params, &last, &types.result) {
            true => Ok(()),
            false => Err(wanted()),
        };
    }
    match super::builtins::get(&full) {
        Some(s) if s.last.as_ref().is_some_and(|l| general(&s.params.iter().map(|p| p.ty.clone()).collect::<Vec<_>>(), &l.ty, &s.result)) => Ok(()),
        _ => Err(wanted()),
    }
}

/// The items of the junctions the module `m` declares.
pub fn items_of(m: &str) -> Vec<String> {
    table().decls.iter().filter(|d| d.module == m).map(|d| d.item.clone()).collect()
}
