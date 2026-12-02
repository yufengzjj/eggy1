//! The junction declarations (`docs/lang/sums.md` section 7): for an outer constructor of a
//! type, how a value of it is fed where a function takes what it holds (its bind), made one of
//! it (its pure), turned into a list, and the function a hint names. The core registers the
//! list's (`Ctor::List`); the registered sources declare the others by `(junction ...)` items,
//! read once per process, which the junction rule (`infer::Infer::decide`) looks up.

use super::reader::JunctionItem;
use super::types::{Hint, Sum, Ty};
use std::sync::{Arc, LazyLock};

/// A `(junction ...)` of a sum: its alias, the tags of the structure it hangs on in the order
/// of the sum, each with whether it carries a value, the tag its bind takes apart and its pure
/// makes, whether it converts to a list, and the function its hint names.
#[derive(Debug)]
pub struct Decl {
    pub alias: Arc<str>,
    pub module: String,
    pub head: String,
    tags: Vec<(Arc<str>, bool)>,
    bind_at: usize,
    pub bind_id: u32,
    pub to_list: bool,
    pub default: Option<String>,
    pub item: String,
}

/// An outer constructor with a junction declaration: the list's, or a declared sum's.
#[derive(Clone, Copy, Debug)]
pub enum Ctor {
    List,
    Sum(&'static Decl),
}

impl PartialEq for Ctor {
    fn eq(&self, o: &Ctor) -> bool {
        match (self, o) {
            (Ctor::List, Ctor::List) => true,
            (Ctor::Sum(a), Ctor::Sum(b)) => std::ptr::eq(*a, *b),
            _ => false,
        }
    }
}

impl Ctor {
    /// The type of this constructor around `t`.
    pub fn make(self, t: Ty) -> Ty {
        match self {
            Ctor::List => Ty::list(t),
            Ctor::Sum(d) => d.instance(t),
        }
    }

    /// Whether a value of it is converted to one of `n`: a declared sum's `(to [a])`.
    pub fn converts(self, n: Ctor) -> bool {
        matches!((self, n), (Ctor::Sum(d), Ctor::List) if d.to_list)
    }
}

impl Decl {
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

/// The outer constructor of `t` that has a junction declaration, and the type it holds.
#[inline]
pub fn outer(t: &Ty) -> Option<(Ctor, &Ty)> {
    match t {
        Ty::Foreign(_, ts) if t.is_list() => Some((Ctor::List, &ts[0])),
        Ty::Sum(s) => sum_decl(s),
        _ => None,
    }
}

/// The declaration of the sum `s` and the type its bind tag carries.
#[inline]
pub fn sum_decl(s: &Sum) -> Option<(Ctor, &Ty)> {
    table().iter().find_map(|d| d.inner(s).map(|e| (Ctor::Sum(d), e)))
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
/// declare a junction on (`table`), so a feed need not record which.
#[inline]
pub fn pure(v: super::eval::Value) -> super::eval::Value {
    static TAG: LazyLock<u32> = LazyLock::new(|| table().first().map_or(u32::MAX, |d| d.bind_id));
    super::eval::Value::Sum(*TAG, Some(std::rc::Rc::new(v)))
}

/// The junction declarations of the registered sources, in the order read.
pub fn table() -> &'static [Decl] {
    static T: LazyLock<Vec<Decl>> = LazyLock::new(|| {
        let mut all: Vec<Decl> = Vec::new();
        for (module, text) in super::source::CORE_SOURCES.iter().chain(super::host::SOURCES.iter()) {
            let items = super::builtins::declarations(text, "(junction").unwrap_or_else(|e| panic!("the source of {module}: {e}"));
            for (n, _, item) in items {
                let read = || -> Result<Decl, String> {
                    let j = super::reader::junction_item(&super::lexer::lex(&item)?)?;
                    let (ty, letters) = registered_alias(text, &j)?;
                    let d = declaration(&j, &ty, &letters, module, &item)?;
                    if let Some(o) = all.iter().find(|o| o.tags == d.tags) {
                        return Err(twice(&d, o));
                    }
                    if let Some(o) = all.first() {
                        return Err(format!("junction {}: the registered sources declare a junction on one sum, and {} in {} has one", d.head, o.head, o.module));
                    }
                    Ok(d)
                };
                all.push(read().unwrap_or_else(|e| panic!("the source of {module}, line {n}: {e}")));
            }
        }
        all
    });
    &T
}

/// The error where `d` hangs on the structure `o` is declared on.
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

/// The declaration `j` makes of the alias of type `ty` and parameters `letters` in `module`:
/// a sum of one parameter, whose bind tag carries that parameter and whose other tags carry
/// nothing, converting to the list of the parameter.
fn declaration(j: &JunctionItem, ty: &Ty, letters: &[char], module: &str, item: &str) -> Result<Decl, String> {
    let head = &j.head;
    let Some(s) = ty.sum() else { return Err(format!("junction {head}: {} is no sum", j.name)) };
    let [letter] = letters else { return Err(format!("junction {head}: a junction is declared on a type of one parameter, as in (junction (opt a) ...)")) };
    match &j.params[..] {
        [p] if p.chars().eq([*letter]) => {}
        _ => return Err(format!("junction {head}: write the type with its parameter as its alias does, ({} {letter})", j.name)),
    }
    let Some(bind) = &j.bind else { return Err(format!("junction {head}: write the tag its bind takes apart, (bind TAG)")) };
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
    let to_list = match &j.to {
        None => false,
        Some(t) if *t == format!("[{letter}]") => true,
        Some(t) => return Err(format!("junction {head}: to {t}: a junction converts to [{letter}], the list of its parameter")),
    };
    Ok(Decl {
        alias: super::names::full(module, &j.name).into(),
        module: module.to_string(),
        head: head.clone(),
        tags: s.tags.iter().map(|(n, c)| (n.clone(), c.is_some())).collect(),
        bind_at,
        bind_id: super::sums::tag_id(bind),
        to_list,
        default: j.default.as_ref().map(|f| super::names::full(module, f)),
        item: item.trim().to_string(),
    })
}

/// Reads the item `(junction ...)` of the module of the parse under way, `registered` where a
/// registered source writes it: checked as `table` does, its `default` the function of two
/// parameters `(F d:a x:(NAME a)) a`. Only the registered sources declare one.
pub(crate) fn item(item: &str, defs: &super::defs::Defs, registered: bool) -> Result<(), String> {
    let j = super::reader::junction_item(&super::lexer::lex(item)?)?;
    let own = super::names::own();
    if super::types::Elem::named(&j.name).is_some() {
        return Err(format!("junction {}: {} is a foreign type, no sum", j.head, j.name));
    }
    let Some(alias) = super::sums::lookup(&j.name)? else { return Err(format!("junction {}: unknown type {}", j.head, j.name)) };
    if alias.module != own {
        return Err(format!("junction {}: {} is a type of module {}, where its junction is declared", j.head, j.name, alias.module));
    }
    let d = declaration(&j, &alias.ty, &alias.params, &own, item)?;
    if let Some(f) = &j.default {
        default_fits(&j, f, &alias, defs)?;
    }
    match table().iter().find(|o| o.tags == d.tags) {
        Some(o) if registered && o.alias == d.alias => Ok(()),
        Some(o) => Err(twice(&d, o)),
        None => Err(format!("junction {}: a junction is declared only in the sources the language and the host register", j.head)),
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
    table().iter().filter(|d| d.module == m).map(|d| d.item.clone()).collect()
}
