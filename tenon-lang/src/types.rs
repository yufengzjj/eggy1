//! The types of Tenon and the signatures of functions: `Ty`, `Param`, `Sig`.

use super::rep::Carrier;
use super::sym::{Full, Sym};
use std::fmt;
use std::sync::{Arc, LazyLock};

/// A foreign type a registered source declares by an item `(foreign NAME CARRIER)` or
/// `(foreign (NAME PARAM ...) CARRIER)`.
#[derive(Debug)]
pub struct ForeignType {
    pub name: Sym,
    pub params: Vec<Sym>,
    pub carrier: Carrier,
    pub module: Sym,
    pub doc: String,
    /// The spelling it has: `[X]` (`@brackets`).
    pub spelling: Option<Spelling>,
}

/// A spelling of the language a foreign type declares its own by an attribute: `[X]`
/// (`@brackets`: the type of one parameter carried as `seq`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Spelling {
    Brackets,
}

impl Spelling {
    const ALL: [(Spelling, &'static str, Carrier); 1] = [(Spelling::Brackets, "brackets", Carrier::Seq)];

    fn row(self) -> &'static (Spelling, &'static str, Carrier) {
        Spelling::ALL.iter().find(|r| r.0 == self).unwrap()
    }

    pub fn name(self) -> &'static str {
        self.row().1
    }

    /// The carrier its values have.
    pub fn carrier(self) -> Carrier {
        self.row().2
    }

    fn named(n: &str) -> Option<Spelling> {
        Spelling::ALL.iter().find(|r| r.1 == n).map(|r| r.0)
    }

    /// The foreign type a registered source declares with it.
    #[inline]
    pub fn elem(self) -> Option<Elem> {
        static ELEMS: LazyLock<[Option<Elem>; 1]> = LazyLock::new(|| Spelling::ALL.map(|r| foreign_types().iter().position(|t| t.spelling == Some(r.0)).map(|i| Elem(i as u8))));
        ELEMS[self as usize]
    }
}

/// The arguments of a foreign type without parameters, one allocation shared by all.
pub(crate) fn no_args() -> Arc<[Ty]> {
    static NONE: LazyLock<Arc<[Ty]>> = LazyLock::new(|| Arc::new([]));
    NONE.clone()
}

impl ForeignType {
    /// The item that declares it.
    pub fn decl(&self) -> String {
        let attr = self.spelling.map_or_else(String::new, |l| format!("@{} ", l.name()));
        format!("(foreign {attr}{} {})", self.written(), self.carrier.name())
    }

    /// `NAME`, or `(NAME PARAM ...)`.
    fn written(&self) -> String {
        match self.params.is_empty() {
            true => self.name.to_string(),
            false => format!("({} {})", self.name, self.params.iter().map(|p| p.as_str()).collect::<Vec<_>>().join(" ")),
        }
    }
}

/// Every foreign type, in the order of the sources.
pub fn foreign_types() -> &'static [ForeignType] {
    FOREIGN.as_ref().expect("install reads the foreign types")
}

/// The foreign types of the installed sources, or the error of reading them.
pub(crate) fn read_foreign_types() -> Result<(), String> {
    FOREIGN.as_ref().map(|_| ()).map_err(String::clone)
}

static FOREIGN: LazyLock<Result<Vec<ForeignType>, String>> = LazyLock::new(|| {
    let mut out: Vec<ForeignType> = Vec::new();
    for s in super::registry::installed().sources() {
        let module = Sym::of_static(s.module);
        for (n, doc, item) in &s.items.foreign {
            out.push(foreign_type(item, module, doc.clone(), &out).map_err(|e| format!("the source of {module}: line {n}: {e}"))?);
        }
    }
    if out.len() > u8::MAX as usize {
        return Err("the installed sources declare more than 255 foreign types".into());
    }
    Ok(out)
});

/// The foreign type the item `item` of the source of `module` declares, after the types
/// `before`.
pub(crate) fn foreign_type(item: &str, module: Sym, doc: Option<String>, before: &[ForeignType]) -> Result<ForeignType, String> {
    let super::reader::ForeignItem { attrs, name, params, carrier, .. } = super::reader::foreign_item(&super::lexer::lex(item)?)?;
    let doc = doc.ok_or_else(|| format!("{name} has no description: write one comment line right before it"))?;
    if before.iter().any(|t| name == t.name) {
        return Err(format!("type {name} is declared twice"));
    }
    if let Some(p) = params.iter().enumerate().find(|(i, p)| !(p.len() == 1 && p.as_bytes()[0].is_ascii_lowercase()) || params[..*i].contains(p)).map(|(_, p)| p) {
        return Err(format!("{name}: the parameters of a type are distinct letters, as in (table k v), not {p}"));
    }
    let carrier = match Carrier::named(&carrier) {
        Some(Carrier::Seq) if params.len() != 1 => return Err(format!("{name}: seq carries the values of the one parameter of a type, as in (array a)")),
        Some(c) => c,
        None => return Err(format!("{name}: unknown carrier {carrier}; carriers: word float str seq obj")),
    };
    let mut spelling = None;
    for a in &attrs {
        let Some(l) = Spelling::named(a) else { return Err(format!("{name}: unknown attribute @{a}; known: @brackets")) };
        if let Some(k) = spelling {
            return Err(format!("{name}: a type has one spelling; found @{} and @{a}", Spelling::name(k)));
        }
        if let Some(o) = before.iter().find(|t| t.spelling == Some(l)) {
            return Err(format!("@{a} is declared on {} and on {name}: one type has it", o.name));
        }
        if carrier != l.carrier() {
            return Err(format!("{name}: @{a} needs the carrier {}; found {}", l.carrier().name(), carrier.name()));
        }
        spelling = Some(l);
    }
    Ok(ForeignType { name, params, carrier, module, doc, spelling })
}

/// A foreign type, by its place in `foreign_types`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Elem(u8);

impl Elem {
    pub fn name(self) -> Sym {
        self.ty().name
    }

    /// Its declaration.
    pub fn ty(self) -> &'static ForeignType {
        &foreign_types()[self.0 as usize]
    }

    pub fn named(w: &str) -> Option<Elem> {
        foreign_types().iter().position(|t| t.name == w).map(|i| Elem(i as u8))
    }
}

/// A parameter or result type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ty {
    /// A value of a type a library registers (`term`), with its type arguments
    /// (`(table term num)`), as many as its parameters; `[X]` is the `@brackets` one.
    Foreign(Elem, Arc<[Ty]>),
    /// A type variable: in a declaration, the letters by first appearance (`a` is 0); while a
    /// pipeline is checked, a variable of the inference (`infer::Infer`).
    Var(u32),
    /// `A->B`; `A->B->C` takes `A` and `B` and gives `C`.
    Fn(Arc<Ty>, Arc<Ty>),
    /// The result of a function type that is itself a function, `B->C` in `A->(B->C)`: the
    /// function takes `A` alone and gives that function value. Only as the result of `Fn`.
    Returned(Arc<Ty>),
    /// `(A, B, ...)`: a tuple of two or more values, each position of its own type.
    Tuple(Arc<[Ty]>),
    /// The result of a function declared without one (`print`, `assert`): a step that gives it
    /// passes on the value it is given.
    Nothing,
    /// `<tag: T | tag2 | ...>`: one of its tags, each with the value it carries.
    Sum(Arc<Sum>),
    /// A recursive sum, which refers to itself by `RecVar(0)` (de Bruijn); only an alias makes one.
    Rec(Arc<Sum>),
    /// The recursive sum `k` `Rec`s out.
    RecVar(u32),
}

/// Hashes as `==` compares: a sum by its tags, whatever its hint.
impl std::hash::Hash for Ty {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        std::mem::discriminant(self).hash(h);
        match self {
            Ty::Foreign(e, ts) => {
                e.hash(h);
                ts.hash(h);
            }
            Ty::Var(k) | Ty::RecVar(k) => k.hash(h),
            Ty::Fn(a, b) => {
                a.hash(h);
                b.hash(h);
            }
            Ty::Returned(t) => t.hash(h),
            Ty::Tuple(ts) => ts.hash(h),
            Ty::Nothing => {}
            Ty::Sum(s) | Ty::Rec(s) => s.tags.hash(h),
        }
    }
}

/// The tags of a sum, sorted by name, each with the type of the value it carries; and the alias
/// it is written by.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sum {
    pub tags: Arc<[(Sym, Option<Ty>)]>,
    pub hint: Hint,
}

/// The alias a type came from and its arguments, which it is printed by; types are equal
/// whatever their hints.
#[derive(Clone, Debug, Default)]
pub struct Hint(pub Option<Arc<(Full, Arc<[Ty]>)>>);

impl PartialEq for Hint {
    fn eq(&self, _: &Hint) -> bool {
        true
    }
}

impl Eq for Hint {}

impl Sum {
    /// The types it holds: those its tags carry, then its hint's arguments.
    pub fn parts(&self) -> impl Iterator<Item = &Ty> {
        self.tags.iter().filter_map(|(_, t)| t.as_ref()).chain(self.hint.0.iter().flat_map(|h| h.1.iter()))
    }

    /// The sum with `f` on the types its tags carry (`false`) and on its hint's arguments (`true`).
    pub fn map(&self, f: &mut dyn FnMut(&Ty, bool) -> Ty) -> Sum {
        let tags = self.tags.iter().map(|(n, t)| (*n, t.as_ref().map(|t| f(t, false)))).collect();
        let hint = Hint(self.hint.0.as_ref().map(|h| Arc::new((h.0, h.1.iter().map(|t| f(t, true)).collect()))));
        Sum { tags, hint }
    }

    /// The type a tag carries: `None` for a tag it lacks, `Some(None)` for one without a value.
    pub fn tag(&self, n: Sym) -> Option<Option<&Ty>> {
        self.tags.iter().find(|(t, _)| *t == n).map(|(_, t)| t.as_ref())
    }

    /// The type of the value where the sum has the structure of the `@postfix` alias, as
    /// `X?` has: `X`.
    pub fn opt_of(&self) -> Option<&Ty> {
        let p = super::sums::postfix()?;
        match &self.tags[..] {
            [a, b] => {
                let (v, e) = if p.value_at == 0 { (a, b) } else { (b, a) };
                (v.0 == p.value && e.0 == p.empty && e.1.is_none()).then_some(v.1.as_ref()).flatten()
            }
            _ => None,
        }
    }

    /// Whether `o` has the same tags, each carrying a value or not alike.
    pub fn same_tags(&self, o: &Sum) -> bool {
        self.tags.len() == o.tags.len() && self.tags.iter().zip(o.tags.iter()).all(|(a, b)| a.0 == b.0 && a.1.is_some() == b.1.is_some())
    }
}

/// The description of a function that has none: empty, shared.
pub(crate) fn no_doc() -> Arc<str> {
    static EMPTY: LazyLock<Arc<str>> = LazyLock::new(|| Arc::from(""));
    EMPTY.clone()
}

impl Ty {
    /// The carrier of its values, for a foreign type.
    pub fn carrier(&self) -> Option<Carrier> {
        match self {
            Ty::Foreign(e, _) => Some(e.ty().carrier),
            _ => None,
        }
    }

    /// `[t]`: the `@brackets` type of `t`, where an installed source declares one.
    pub(crate) fn list(t: Ty) -> Result<Ty, String> {
        let e = Spelling::Brackets.elem().ok_or("no installed source declares a foreign type @brackets, which [X] writes")?;
        Ok(Ty::Foreign(e, Arc::new([t])))
    }

    /// `t?`: the `@postfix` alias of `t`, where an installed source declares one.
    pub(crate) fn opt(t: Ty) -> Result<Ty, String> {
        let p = super::sums::postfix().ok_or_else(super::sums::no_postfix)?;
        let tags: Arc<[(Sym, Option<Ty>)]> = match p.value_at {
            0 => Arc::new([(p.value, Some(t.clone())), (p.empty, None)]),
            _ => Arc::new([(p.empty, None), (p.value, Some(t.clone()))]),
        };
        Ok(Ty::Sum(Arc::new(Sum { tags, hint: Hint(Some(Arc::new((p.alias, Arc::new([t]))))) })))
    }

    pub(crate) fn func(a: Ty, b: Ty) -> Ty {
        Ty::Fn(Arc::new(a), Arc::new(b))
    }

    /// Whether it is `[X]`, the `@brackets` type.
    #[inline]
    pub fn is_list(&self) -> bool {
        matches!(self, Ty::Foreign(e, _) if Some(*e) == Spelling::Brackets.elem())
    }

    /// `X` where it is `X?`, a sum of the structure of the `@postfix` alias.
    #[inline]
    pub fn opt_of(&self) -> Option<&Ty> {
        match self {
            Ty::Sum(s) => s.opt_of(),
            _ => None,
        }
    }

    /// The name of a foreign type (`term`, `num`, `array`).
    pub fn foreign_name(&self) -> Option<Sym> {
        match self {
            Ty::Foreign(e, _) => Some(e.name()),
            _ => None,
        }
    }

    /// The type of the elements of a list type.
    pub fn elem(&self) -> Option<&Ty> {
        match self {
            Ty::Foreign(_, ts) if self.is_list() => ts.first(),
            _ => None,
        }
    }

    /// Whether an argument of this type is a function, written as a step or a function value.
    pub fn is_step(&self) -> bool {
        matches!(self, Ty::Fn(..))
    }

    /// Whether a value of this type is one a step gives or takes: no function or nothing.
    pub(crate) fn is_value(&self) -> bool {
        matches!(self, Ty::Foreign(..) | Ty::Var(_) | Ty::Sum(_) | Ty::Rec(_))
    }

    /// Whether this is a function value's type: its parameters and its result values, the
    /// result maybe a function value itself.
    pub(crate) fn is_function(&self) -> bool {
        let value = |t: &Ty| !matches!(t, Ty::Nothing | Ty::Returned(_));
        match self {
            Ty::Fn(a, b) => value(a) && (value(b) || matches!(&**b, Ty::Returned(f) if f.is_function())),
            _ => false,
        }
    }

    /// Whether an argument of this function type is written as a step or an expression on the
    /// value it is given: one parameter, of a type a step gives, and a result that is no function.
    pub(crate) fn reads_given(&self) -> bool {
        matches!(self, Ty::Fn(a, b) if a.is_argument() && !matches!(**b, Ty::Fn(..) | Ty::Returned(_)))
    }

    /// Whether a function of this type is called on a list or an element written as one
    /// item (`(p g)`), as a step is: one parameter of such a type, and a result that is no
    /// function.
    pub(crate) fn on_step_value(&self) -> bool {
        matches!(self, Ty::Fn(a, b) if a.is_value() && !matches!(**b, Ty::Fn(..) | Ty::Returned(_)))
    }

    /// Whether a value of this type is one an argument of a value parameter gives: no
    /// function or nothing.
    pub(crate) fn is_argument(&self) -> bool {
        !matches!(self, Ty::Fn(..) | Ty::Nothing | Ty::Returned(_))
    }

    /// The parameter types of a function type, in order, and its result: `A->B->C` takes `A`
    /// and `B`, `A->(B->C)` takes `A` and gives `B->C`.
    pub(crate) fn params_of(&self) -> (Vec<&Ty>, &Ty) {
        let (mut ps, mut t) = (Vec::new(), self);
        while let Ty::Fn(a, b) = t {
            ps.push(&**a);
            t = b;
        }
        match t {
            Ty::Returned(f) => (ps, f),
            t => (ps, t),
        }
    }

    /// The function type that takes `params` in order and gives `result`; `result` itself
    /// without parameters.
    pub(crate) fn function(params: &[Ty], result: Ty) -> Ty {
        let result = match result {
            f @ Ty::Fn(..) if !params.is_empty() => Ty::Returned(Arc::new(f)),
            r => r,
        };
        params.iter().rev().fold(result, |r, p| Ty::func(p.clone(), r))
    }

    /// Whether a value of this type can be given where `want` is wanted, converted as a junction
    /// converts (`flow::fits`).
    pub(crate) fn fits(&self, want: &Ty) -> bool {
        self == want || super::flow::fits(self, want)
    }

    /// The types of the positions of a tuple type.
    pub fn positions(&self) -> Option<&[Ty]> {
        match self {
            Ty::Tuple(ts) => Some(ts),
            _ => None,
        }
    }

    /// Whether it holds a type variable.
    pub(crate) fn has_vars(&self) -> bool {
        match self {
            Ty::Var(_) => true,
            Ty::Returned(t) => t.has_vars(),
            Ty::Fn(a, b) => a.has_vars() || b.has_vars(),
            Ty::Tuple(ts) | Ty::Foreign(_, ts) => ts.iter().any(Ty::has_vars),
            Ty::Sum(s) | Ty::Rec(s) => s.parts().any(Ty::has_vars),
            _ => false,
        }
    }

    /// Whether it holds the variable `k`.
    pub(crate) fn holds_var(&self, k: u32) -> bool {
        match self {
            Ty::Var(j) => *j == k,
            Ty::Returned(t) => t.holds_var(k),
            Ty::Fn(a, b) => a.holds_var(k) || b.holds_var(k),
            Ty::Tuple(ts) | Ty::Foreign(_, ts) => ts.iter().any(|t| t.holds_var(k)),
            Ty::Sum(s) | Ty::Rec(s) => s.parts().any(|t| t.holds_var(k)),
            _ => false,
        }
    }

    /// The largest variable it holds, plus 1; 0 without any.
    pub(crate) fn var_count(&self) -> u32 {
        match self {
            Ty::Var(k) => k.saturating_add(1),
            Ty::Returned(t) => t.var_count(),
            Ty::Fn(a, b) => a.var_count().max(b.var_count()),
            Ty::Tuple(ts) | Ty::Foreign(_, ts) => ts.iter().map(Ty::var_count).max().unwrap_or(0),
            Ty::Sum(s) | Ty::Rec(s) => s.parts().map(Ty::var_count).max().unwrap_or(0),
            _ => 0,
        }
    }

    /// `f` on each variable, bottom up.
    pub fn map_vars(&self, f: &mut dyn FnMut(u32) -> Ty) -> Ty {
        if !self.has_vars() {
            return self.clone();
        }
        match self {
            Ty::Var(k) => f(*k),
            Ty::Returned(t) => Ty::Returned(Arc::new(t.map_vars(f))),
            Ty::Fn(a, b) => Ty::func(a.map_vars(f), b.map_vars(f)),
            Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(|t| t.map_vars(f)).collect()),
            Ty::Foreign(e, ts) => Ty::Foreign(*e, ts.iter().map(|t| t.map_vars(f)).collect()),
            Ty::Sum(s) => Ty::Sum(Arc::new(s.map(&mut |t, _| t.map_vars(f)))),
            Ty::Rec(s) => Ty::Rec(Arc::new(s.map(&mut |t, _| t.map_vars(f)))),
            t => t.clone(),
        }
    }

    /// `t` with `f` on each part, `depth` the `Rec`s around it: where `f` gives a type, that
    /// type, else the part made of its own parts so. A `Rec`'s hint is outside it.
    pub(crate) fn walk(&self, depth: u32, f: &mut dyn FnMut(&Ty, u32) -> Option<Ty>) -> Ty {
        if let Some(t) = f(self, depth) {
            return t;
        }
        match self {
            Ty::Returned(t) => Ty::Returned(Arc::new(t.walk(depth, f))),
            Ty::Fn(a, b) => Ty::func(a.walk(depth, f), b.walk(depth, f)),
            Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(|t| t.walk(depth, f)).collect()),
            Ty::Foreign(_, ts) if ts.is_empty() => self.clone(),
            Ty::Foreign(e, ts) => Ty::Foreign(*e, ts.iter().map(|t| t.walk(depth, f)).collect()),
            Ty::Sum(s) => Ty::Sum(Arc::new(s.map(&mut |t, _| t.walk(depth, f)))),
            Ty::Rec(s) => Ty::Rec(Arc::new(s.map(&mut |t, hint| t.walk(if hint { depth } else { depth + 1 }, f)))),
            t => t.clone(),
        }
    }

    /// Whether it refers to a recursive sum outside it.
    pub(crate) fn has_free_rec(&self) -> bool {
        fn free(t: &Ty, d: u32) -> bool {
            match t {
                Ty::RecVar(k) => *k >= d,
                Ty::Returned(t) => free(t, d),
                Ty::Fn(a, b) => free(a, d) || free(b, d),
                Ty::Tuple(ts) | Ty::Foreign(_, ts) => ts.iter().any(|t| free(t, d)),
                Ty::Sum(s) => s.parts().any(|t| free(t, d)),
                Ty::Rec(s) => s.tags.iter().filter_map(|(_, t)| t.as_ref()).any(|t| free(t, d + 1)) || s.hint.0.iter().flat_map(|h| h.1.iter()).any(|t| free(t, d)),
                _ => false,
            }
        }
        free(self, 0)
    }

    /// The sum of a `Sum` or `Rec`.
    pub(crate) fn sum(&self) -> Option<&Sum> {
        match self {
            Ty::Sum(s) | Ty::Rec(s) => Some(s),
            _ => None,
        }
    }

    /// Reads `num`, `[term]->[term]`, `term->[term]->num`, `num->(num->num)`, `(num, [term])`,
    /// `term?`, `(table term num)`: a type a program writes, without type variables.
    pub(crate) fn parse(s: &str) -> Result<Ty, String> {
        Ty::parse_in(s, None)
    }

    /// `parse`, where `vars` is given the letters of the type variables of the declaration
    /// read, which a type may hold.
    pub(crate) fn parse_in(s: &str, vars: Option<&mut Vec<char>>) -> Result<Ty, String> {
        let mut r = TypeReader { at: 0, s, vars, this: None, recursive: false };
        let (ty, _) = r.ty()?;
        match r.peek() {
            None => Ok(ty),
            Some(_) => Err(r.unknown(s)),
        }
    }

    /// The body `s` of the alias `name` with the parameters `params` (as variables in order),
    /// and whether it refers to itself (`RecVar(0)`).
    pub(crate) fn parse_alias(s: &str, name: &str, params: &[char]) -> Result<(Ty, bool), String> {
        let mut vars = params.to_vec();
        let mut r = TypeReader { at: 0, s, vars: Some(&mut vars), this: Some((name, params.len())), recursive: false };
        let (ty, _) = r.ty()?;
        if r.peek().is_some() {
            return Err(r.unknown(s));
        }
        let recursive = r.recursive;
        if vars.len() > params.len() {
            return Err(format!("unknown type {}", vars[params.len()]));
        }
        Ok((ty, recursive))
    }

    /// The tuple type of `ts`.
    pub(crate) fn tuple(ts: Vec<Ty>) -> Result<Ty, String> {
        if let Some(t) = ts.iter().find(|t| matches!(t, Ty::Nothing | Ty::Returned(_))) {
            return Err(format!("a tuple holds values, not {t}"));
        }
        Ok(Ty::Tuple(ts.into()))
    }

    /// The type written with its variables named by `names`, which gives each new one the
    /// next letter.
    pub(crate) fn shown(&self, names: &mut Vec<u32>) -> String {
        let name = |k: u32, names: &mut Vec<u32>| {
            let i = names.iter().position(|n| *n == k).unwrap_or_else(|| {
                names.push(k);
                names.len() - 1
            });
            letter(i)
        };
        match self {
            Ty::Fn(a, b) if matches!(**a, Ty::Fn(..)) => {
                let a = a.shown(names);
                format!("({a})->{}", b.shown(names))
            }
            Ty::Fn(a, b) => {
                let a = a.shown(names);
                format!("{a}->{}", b.shown(names))
            }
            Ty::Returned(r) => format!("({})", r.shown(names)),
            Ty::Tuple(ts) => format!("({})", ts.iter().map(|t| t.shown(names)).collect::<Vec<_>>().join(", ")),
            Ty::Nothing => String::new(),
            Ty::Foreign(e, ts) if ts.is_empty() => e.name().to_string(),
            Ty::Foreign(_, ts) if self.is_list() => format!("[{}]", ts[0].shown(names)),
            Ty::Foreign(e, ts) => {
                let args: Vec<String> = ts.iter().map(|t| if matches!(t, Ty::Fn(..)) { format!("({})", t.shown(names)) } else { t.shown(names) }).collect();
                format!("({} {})", e.name(), args.join(" "))
            }
            Ty::Sum(s) | Ty::Rec(s) => match &s.hint.0 {
                Some(h) if super::sums::is_postfix_alias(h.0) && matches!(h.1[0], Ty::Fn(..)) => format!("({})?", h.1[0].shown(names)),
                Some(h) if super::sums::is_postfix_alias(h.0) => format!("{}?", h.1[0].shown(names)),
                Some(h) if h.1.is_empty() => super::sums::shown_alias(h.0),
                Some(h) => {
                    let args: Vec<String> = h.1.iter().map(|t| if matches!(t, Ty::Fn(..)) { format!("({})", t.shown(names)) } else { t.shown(names) }).collect();
                    format!("({} {})", super::sums::shown_alias(h.0), args.join(" "))
                }
                None => {
                    let tags: Vec<String> = s.tags.iter().map(|(n, t)| t.as_ref().map_or_else(|| n.to_string(), |t| format!("{n}: {}", t.shown(names)))).collect();
                    format!("<{}>", tags.join(" | "))
                }
            },
            Ty::RecVar(k) => format!("^{k}"),
            Ty::Var(k) => name(*k, names),
        }
    }
}

/// The types a program writes: the names, then how types are built of them, `[X]` the
/// `@brackets` type.
pub(crate) fn known_types() -> String {
    let mut foreign: Vec<String> = foreign_types().iter().filter(|t| t.spelling != Some(Spelling::Brackets)).map(ForeignType::written).collect();
    foreign.extend(super::names::with(|s| s.seen_aliases()));
    format!("{}, [X], X?, (A, B) and A->B", foreign.join(" "))
}

/// The letter of the `i`-th type variable of a signature: `a`, `b`, ...
fn letter(i: usize) -> String {
    match u8::try_from(i).ok().filter(|i| *i < 26) {
        Some(i) => char::from(b'a' + i).to_string(),
        None => format!("t{i}"),
    }
}

/// What a name in a type names besides a foreign type.
enum Named {
    /// The alias whose body is read, which has that many parameters.
    This(usize),
    Alias(Arc<super::sums::Alias>),
}

/// The reader of a type written: names, `[X]`, `X?`, `(A)`, `(A, B, ...)`, `(NAME A ...)` and
/// `A->B`; whitespace separates the arguments of a foreign type.
struct TypeReader<'s, 'v> {
    at: usize,
    s: &'s str,
    vars: Option<&'v mut Vec<char>>,
    /// The alias whose body is read and how many parameters it has: its name is a reference to
    /// itself.
    this: Option<(&'s str, usize)>,
    recursive: bool,
}

impl<'s> TypeReader<'s, '_> {
    fn unknown(&self, w: &str) -> String {
        format!("unknown type {w}; known: {}", known_types())
    }

    /// The next character that is no whitespace, which it moves to.
    fn peek(&mut self) -> Option<char> {
        let cs = self.s.as_bytes();
        while cs.get(self.at).is_some_and(u8::is_ascii_whitespace) {
            self.at += 1;
        }
        cs.get(self.at).map(|c| *c as char)
    }

    /// `A` or `A->B`, and whether it is a function in parentheses, which as a result is a
    /// function given whole.
    fn ty(&mut self) -> Result<(Ty, bool), String> {
        let (first, closed) = self.postfix()?;
        self.peek();
        if !self.s[self.at..].starts_with("->") {
            return Ok((first, closed));
        }
        self.at += 2;
        let result = match self.ty()? {
            (f, true) => Ty::Returned(Arc::new(f)),
            (r, false) => r,
        };
        Ok((Ty::func(first, result), false))
    }

    /// An atom and the `?` after it.
    fn postfix(&mut self) -> Result<(Ty, bool), String> {
        let (mut t, mut closed) = self.atom()?;
        while self.peek() == Some('?') {
            self.at += 1;
            t = Ty::opt(t)?;
            closed = false;
        }
        Ok((t, closed))
    }

    fn atom(&mut self) -> Result<(Ty, bool), String> {
        let start = self.at;
        match self.peek() {
            Some('(') => {
                self.at += 1;
                if let Some(t) = self.applied(start)? {
                    return Ok((t, false));
                }
                let mut ts = vec![self.ty()?.0];
                while self.peek() == Some(',') {
                    self.at += 1;
                    ts.push(self.ty()?.0);
                }
                if self.peek() != Some(')') {
                    return Err(self.unknown(self.s));
                }
                self.at += 1;
                match ts.len() {
                    1 => {
                        let t = ts.pop().unwrap();
                        let closed = matches!(t, Ty::Fn(..));
                        Ok((t, closed))
                    }
                    _ => Ok((Ty::tuple(ts)?, false)),
                }
            }
            Some('[') => {
                self.at += 1;
                let (e, _) = self.ty()?;
                if self.peek() != Some(']') {
                    return Err(self.unknown(self.s));
                }
                self.at += 1;
                Ok((Ty::list(e)?, false))
            }
            Some('<') => {
                self.at += 1;
                Ok((self.sum()?, false))
            }
            _ => {
                let w = self.name();
                if let Some(e) = Elem::named(w) {
                    return Ok((self.foreign(e, Vec::new(), start)?, false));
                }
                match self.named(w)? {
                    Some(n) => Ok((self.applied_alias(n, Vec::new(), start)?, false)),
                    None => Ok((self.word(w)?, false)),
                }
            }
        }
    }

    /// `<tag: T | tag2 | ...>` after its `<`.
    fn sum(&mut self) -> Result<Ty, String> {
        let start = self.at - 1;
        let mut tags: Vec<(Sym, Option<Ty>)> = Vec::new();
        loop {
            if tags.is_empty() && self.peek() == Some('>') {
                return Err(format!("a sum has one or more tags: {}", &self.s[start..=self.at]));
            }
            let n = self.name();
            if !super::names::is_part(n) {
                return Err(self.unknown(self.s));
            }
            if n == "_" {
                return Err(format!("_ is no tag, it is the branch of case for the tags not written: {}", self.s));
            }
            let t = match self.peek() {
                Some(':') => {
                    self.at += 1;
                    Some(self.ty()?.0)
                }
                _ => None,
            };
            if tags.iter().any(|(m, _)| *m == n) {
                return Err(format!("tag {n} appears twice in {}", self.s));
            }
            tags.push((Sym::of(n), t));
            match self.peek() {
                Some('|') => self.at += 1,
                Some('>') => {
                    self.at += 1;
                    break;
                }
                _ => return Err(self.unknown(self.s)),
            }
        }
        tags.sort_by(|a, b| a.0.cmp(&b.0));
        Ok(Ty::Sum(Arc::new(Sum { tags: tags.into(), hint: Hint::default() })))
    }

    /// What the name `w` names besides a foreign type: the alias whose body is read, or an
    /// alias seen here; `None` for a word or a type variable.
    fn named(&self, w: &str) -> Result<Option<Named>, String> {
        let mut cs = w.chars();
        let letter = match (cs.next(), cs.next()) {
            (Some(c), None) if c.is_ascii_lowercase() => Some(c),
            _ => None,
        };
        let var = letter.is_some_and(|c| self.vars.as_ref().is_some_and(|v| v.contains(&c) || self.this.is_none()));
        if w.is_empty() || var {
            return Ok(None);
        }
        if let Some((this, n)) = self.this
            && (w == this || super::names::split(w).1 == this && super::names::own() == super::names::split(w).0)
        {
            return Ok(Some(Named::This(n)));
        }
        Ok(super::sums::lookup(w)?.map(Named::Alias))
    }

    /// The alias `n` given the arguments `args`, written from `start` on.
    fn applied_alias(&mut self, n: Named, args: Vec<Ty>, start: usize) -> Result<Ty, String> {
        let count = match &n {
            Named::This(k) => *k,
            Named::Alias(a) => a.params.len(),
        };
        let texts = || {
            let found = self.s[start..self.at].trim().to_string();
            let (name, params) = match &n {
                Named::This(k) => (self.this.unwrap().0.to_string(), self.vars.as_ref().map(|v| v.iter().take(*k).map(char::to_string).collect::<Vec<_>>()).unwrap_or_default()),
                Named::Alias(a) => (super::names::with(|s| s.shown_type(a.full())), a.params.iter().map(char::to_string).collect()),
            };
            let written = if params.is_empty() { name.clone() } else { format!("({name} {})", params.join(" ")) };
            (found, name, written)
        };
        if args.len() != count {
            let (found, name, written) = texts();
            return Err(match count {
                0 => format!("{name} has no type parameters; found {found}"),
                1 => format!("{name} has 1 type parameter, as in {written}; found {found}"),
                k => format!("{name} has {k} type parameters, as in {written}; found {found}"),
            });
        }
        match n {
            Named::This(_) => {
                if args.iter().enumerate().any(|(i, t)| *t != Ty::Var(i as u32)) {
                    let (found, name, written) = texts();
                    return Err(format!("{name} refers to itself as {found}; a recursive type refers to itself with its parameters as written: {written}"));
                }
                self.recursive = true;
                Ok(Ty::RecVar(0))
            }
            Named::Alias(a) => Ok(a.instance(&args)),
        }
    }

    /// The name at the current position, which it moves past.
    fn name(&mut self) -> &'s str {
        self.peek();
        let s: &'s str = self.s;
        let n = s.as_bytes()[self.at..].iter().take_while(|c| c.is_ascii_alphanumeric() || **c == b'_' || **c == b'.').count();
        self.at += n;
        &s[self.at - n..self.at]
    }

    /// After a `(` at `start`: a foreign type written with its arguments, `(NAME A ...)`, up to
    /// its `)`; `None`, nothing read, where no foreign type's name follows.
    fn applied(&mut self, start: usize) -> Result<Option<Ty>, String> {
        let at = self.at;
        let w = self.name();
        let follows = matches!(self.peek(), Some(')' | '(' | '[' | '<') | Some('a'..='z' | 'A'..='Z' | '_'));
        let head = match Elem::named(w) {
            Some(e) => Some(Err(e)),
            None if follows => self.named(w)?.map(Ok),
            None => None,
        };
        let Some(head) = head.filter(|_| follows) else {
            self.at = at;
            return Ok(None);
        };
        let mut args = Vec::new();
        while !matches!(self.peek(), Some(')') | None) {
            args.push(self.postfix()?.0);
        }
        if self.peek() != Some(')') {
            return Err(self.unknown(self.s));
        }
        self.at += 1;
        match head {
            Err(e) => self.foreign(e, args, start).map(Some),
            Ok(n) => self.applied_alias(n, args, start).map(Some),
        }
    }

    /// The foreign type `e` given the arguments `args`, written from `start` on.
    fn foreign(&self, e: Elem, args: Vec<Ty>, start: usize) -> Result<Ty, String> {
        let t = e.ty();
        if args.len() != t.params.len() {
            let found = self.s[start..self.at].trim();
            return Err(match t.params.len() {
                0 => format!("{} has no type parameters; found {found}", t.name),
                1 => format!("{} has 1 type parameter, as in {}; found {found}", t.name, t.written()),
                n => format!("{} has {n} type parameters, as in {}; found {found}", t.name, t.written()),
            });
        }
        Ok(Ty::Foreign(e, if args.is_empty() { no_args() } else { args.into() }))
    }

    fn word(&mut self, w: &str) -> Result<Ty, String> {
        let mut cs = w.chars();
        if let (Some(c), None, Some(vars)) = (cs.next(), cs.next(), self.vars.as_mut())
            && c.is_ascii_lowercase()
        {
            let i = vars.iter().position(|v| *v == c).unwrap_or_else(|| {
                vars.push(c);
                vars.len() - 1
            });
            return Ok(Ty::Var(i as u32));
        }
        Err(self.unknown(if w.is_empty() { self.s } else { w }))
    }
}

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(&self.shown(&mut Vec::new()))
    }
}

/// How often a parameter is written: once, or one or more times (`TYPE...`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rep {
    One,
    Many,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Param {
    pub name: Sym,
    pub ty: Ty,
    pub rep: Rep,
    /// `@tail` on a function parameter of an `extern`: the built-in's result is what a call of
    /// it gives (`Tail`).
    pub tail: bool,
    /// `@literal` on the one parameter of an `extern` that converts literals: it has no type,
    /// and the host reads the literal's text.
    pub literal: bool,
}

impl Param {
    fn shown(&self, names: &mut Vec<u32>) -> String {
        if self.literal {
            return format!("@literal {}", self.name);
        }
        let suffix = match self.rep {
            Rep::One => "",
            Rep::Many => "...",
        };
        format!("{}:{}{suffix}", self.name, self.ty.shown(names))
    }
}

impl fmt::Display for Param {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(&self.shown(&mut Vec::new()))
    }
}

/// The signature of a built-in function.
#[derive(Clone, Debug, PartialEq)]
pub struct Sig {
    pub name: Sym,
    /// The module that declares or defines it.
    pub module: Sym,
    /// The parameters before the last one.
    pub params: Vec<Param>,
    /// The last parameter, which the previous step's output fills where a call leaves it out;
    /// `None` for an operator and a built-in without a result, whose last parameter is the
    /// last of `params` (a `def` without a result has it here).
    pub last: Option<Param>,
    /// `Ty::Nothing` for a function declared without one.
    pub result: Ty,
    /// `@pure`: a call gives the same value for the same arguments and values of the variables,
    /// and does nothing else.
    pub pure: bool,
    /// The comment line before the declaration.
    pub doc: Arc<str>,
    /// The constraints on its type variables (`where a: pretty`).
    pub wheres: super::traits::Wheres,
    /// For a `def`'s signature, the constraints its source settles (`traits::WhereCell`).
    pub settles: Settles,
}

/// The constraints a `def`'s signature takes from its definition once its source settles them;
/// equal to any other, so that signatures compare by what they declare.
#[derive(Clone, Default)]
pub struct Settles(pub(crate) Option<super::traits::WhereCell>);

impl PartialEq for Settles {
    fn eq(&self, _: &Settles) -> bool {
        true
    }
}

impl fmt::Debug for Settles {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str("Settles")
    }
}

/// How deep the reading of sources goes, and the signatures written into messages before their
/// constraints were settled, each with the name it is written with.
type Waiting = (u32, Vec<(Sig, String)>);

thread_local! {
    static WAITING: std::cell::RefCell<Waiting> = const { std::cell::RefCell::new((0, Vec::new())) };
}

const MARK: char = '\u{1}';
const MARK_END: char = '\u{2}';

/// `f`, reading a source: the signatures its messages write before their constraints are settled
/// are kept for `settled_text` until the outermost source is read.
pub(crate) fn deferring<R>(f: impl FnOnce() -> R) -> R {
    WAITING.with(|w| w.borrow_mut().0 += 1);
    let r = f();
    WAITING.with(|w| {
        let mut w = w.borrow_mut();
        w.0 -= 1;
        if w.0 == 0 {
            w.1.clear();
        }
    });
    r
}

/// The message `msg` with each signature written before its constraints were settled written
/// with them as they are now.
pub(crate) fn settled_text(msg: String) -> String {
    if !msg.contains(MARK) {
        return msg;
    }
    let mut out = String::with_capacity(msg.len());
    let mut rest = msg.as_str();
    while let Some(at) = rest.find(MARK) {
        out += &rest[..at];
        let after = &rest[at + MARK.len_utf8()..];
        let end = after.find(MARK_END).expect("a mark is closed");
        let i: usize = after[..end].parse().expect("a mark holds an index");
        out += &WAITING.with(|w| {
            let w = w.borrow();
            let (s, name) = &w.1[i];
            let wheres = s.settles.0.as_ref().map(|c| c.get()).unwrap_or_default();
            Sig { wheres, settles: Settles::default(), ..s.clone() }.written(name)
        });
        rest = &after[end + MARK_END.len_utf8()..];
    }
    out + rest
}

impl Sig {
    /// Whether it converts literals: its one parameter is `@literal`, which no program calls.
    pub fn converts_literals(&self) -> bool {
        self.last.as_ref().is_some_and(|p| p.literal)
    }

    /// Whether a call written for `self` fits `o`: the same parameter and last parameter types and
    /// result, the names aside.
    pub(crate) fn same_shape(&self, o: &Sig) -> bool {
        self.same_shape_on(o, &[])
    }

    /// `same_shape` against `o` with its type variables standing for `args`.
    pub(crate) fn same_shape_on(&self, o: &Sig, args: &[Ty]) -> bool {
        let on = |t: &Ty, u: &Ty| match t.has_vars() && !args.is_empty() {
            true => super::sums::subst(t, args) == *u,
            false => t == u,
        };
        let same = |p: &Param, q: &Param| p.rep == q.rep && on(&q.ty, &p.ty);
        let lasts = match (&self.last, &o.last) {
            (Some(p), Some(q)) => same(p, q),
            (None, None) => true,
            _ => false,
        };
        self.params.len() == o.params.len() && self.params.iter().zip(&o.params).all(|(p, q)| same(p, q)) && lasts && on(&o.result, &self.result)
    }

    /// The type variable of its last `TYPE...` parameter where no other parameter and not the
    /// result has it: each argument there gives it a type of its own (`print`).
    pub fn each(&self) -> Option<u32> {
        let (p, rest) = self.params.split_last()?;
        let Ty::Var(k) = p.ty else { return None };
        let mut others = rest.iter().chain(&self.last).map(|p| &p.ty).chain([&self.result]);
        (p.rep == Rep::Many && !others.any(|t| t.holds_var(k))).then_some(k)
    }

    /// How many type variables it holds.
    pub(crate) fn vars(&self) -> u32 {
        self.params.iter().chain(&self.last).map(|p| p.ty.var_count()).chain([self.result.var_count()]).max().unwrap_or(0)
    }

    /// Whether it is named by an operator's symbol, so a call writes it infix (`a + b`) or
    /// prefix (`!a`), not by name.
    pub fn is_op(&self) -> bool {
        super::lexer::is_operator_name(&self.name)
    }

    /// Whether it gives no value, so a step of it passes on the value it is given.
    pub(crate) fn gives_nothing(&self) -> bool {
        self.result == Ty::Nothing
    }

    /// The parameter an argument at position `i` of a call is for: the last one for the
    /// arguments of a `TYPE...` parameter, the last parameter for the one past the others.
    pub fn param(&self, i: usize) -> Option<&Param> {
        self.params.get(i).or_else(|| self.params.last().filter(|p| p.rep == Rep::Many)).or_else(|| self.last.as_ref().filter(|_| i == self.params.len()))
    }

    /// Whether a call must write an argument.
    pub(crate) fn required(&self) -> bool {
        !self.params.is_empty()
    }

    /// How many arguments a call takes, the last parameter among them: `3 arguments; |> gives the
    /// last`.
    pub(crate) fn arity(&self) -> String {
        let last = usize::from(self.last.is_some());
        let least = self.params.len() + last;
        let n = match self.params.iter().any(|p| p.rep == Rep::Many) {
            true => format!("{least} or more arguments"),
            false if least == 1 => "1 argument".into(),
            false => format!("{least} arguments"),
        };
        match &self.last {
            Some(i) if i.ty.is_value() => format!("{n}; |> gives the last"),
            _ => n,
        }
    }

    /// `MODULE.NAME`.
    pub(crate) fn full(&self) -> String {
        self.full_name().to_string()
    }

    pub fn full_name(&self) -> Full {
        Full::new(self.module, self.name)
    }

    /// The declaration as its source writes it.
    #[cfg(test)]
    pub(crate) fn decl(&self) -> String {
        self.decl_as(&self.name)
    }

    /// The declaration with the full name.
    pub(crate) fn decl_full(&self) -> String {
        self.decl_as(&self.full())
    }

    /// `(MODULE.NAME PARAM:TYPE ...) RESULT`.
    pub(crate) fn full_written(&self) -> String {
        self.written(&self.full())
    }

    fn decl_as(&self, name: &str) -> String {
        let attrs = if self.pure { "@pure " } else { "" };
        let w = self.written_as(name, true);
        match w.strip_prefix(PREFIX) {
            Some(w) => format!("(extern {PREFIX}{attrs}{w})"),
            None => format!("(extern {attrs}{w})"),
        }
    }

    /// `(NAME PARAM:TYPE ... LAST:TYPE) RESULT` with the name `name`, the type variables
    /// named by first appearance.
    fn written(&self, name: &str) -> String {
        self.written_as(name, false)
    }

    /// `written`, with `@tail` before the parameters that have it where `tails`.
    fn written_as(&self, name: &str, tails: bool) -> String {
        if self.wheres.is_empty() && self.settles.0.as_ref().is_some_and(|c| c.pending()) {
            let mark = WAITING.with(|w| {
                let mut w = w.borrow_mut();
                (w.0 > 0).then(|| {
                    w.1.push((self.clone(), name.to_string()));
                    format!("{MARK}{}{MARK_END}", w.1.len() - 1)
                })
            });
            if let Some(m) = mark {
                return m;
            }
        }
        let names = &mut Vec::new();
        let at = if super::lexer::is_prefix(&self.name) { PREFIX } else { "" };
        let mut s = format!("{at}({}", super::lexer::written_name(name));
        for p in self.params.iter().chain(&self.last) {
            if tails && p.tail {
                s += " @tail";
            }
            s += &format!(" {}", p.shown(names));
        }
        let s = match self.result {
            Ty::Nothing => s + ")",
            ref r => format!("{s}) {}", r.shown(names)),
        };
        s + &where_text(&self.wheres, names)
    }
}

/// What a declaration of a function written before its operand starts with.
const PREFIX: &str = "@prefix ";

/// ` where a: s + t, b: u` for the constraints `ws`, the variables named by `names`; nothing
/// without constraints.
pub(crate) fn where_text(ws: &super::traits::Wheres, names: &mut Vec<u32>) -> String {
    if ws.is_empty() {
        return String::new();
    }
    let mut vars: Vec<u32> = ws.iter().map(|(k, _)| *k).collect();
    vars.sort_by_key(|k| names.iter().position(|n| n == k).unwrap_or(usize::MAX));
    vars.dedup();
    let parts: Vec<String> = vars
        .iter()
        .map(|k| {
            let v = Ty::Var(*k).shown(names);
            let mut ts: Vec<String> = ws.iter().filter(|(j, _)| j == k).map(|(_, t)| t.shown()).collect();
            ts.sort();
            format!("{v}: {}", ts.join(" + "))
        })
        .collect();
    format!(" where {}", parts.join(", "))
}

/// `(NAME PARAM:TYPE ... LAST:TYPE) RESULT`, the name as the parse under way writes it.
impl fmt::Display for Sig {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let name = if self.module.is_empty() { self.name.to_string() } else { super::names::shown(self.module, self.name) };
        f.write_str(&self.written(&name))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn types() {
        crate::tests::install();
        for (s, shown) in [
            ("num", "num"),
            ("text?", "text?"),
            ("[text]->[text]", "[text]->[text]"),
            ("text->num", "text->num"),
            ("text->[text]->num", "text->[text]->num"),
            ("([text]->[text])->num", "([text]->[text])->num"),
            ("text->text?", "text->text?"),
            ("[text]->[text]->[text]", "[text]->[text]->[text]"),
            ("(num,[text])", "(num, [text])"),
            ("(num, ([text], text), text->num)", "(num, ([text], text), text->num)"),
            ("(text->num)->num", "(text->num)->num"),
            ("num->(([text]->[text])->[text])", "num->(([text]->[text])->[text])"),
            ("[text]->([text]->[text])", "[text]->([text]->[text])"),
            ("num->(num->num)->num", "num->(num->num)->num"),
            ("[[text]]", "[[text]]"),
            ("[num]", "[num]"),
            ("[(num, text)]", "[(num, text)]"),
            ("(num, text)", "(num, text)"),
            ("text?->num", "text?->num"),
            ("[text?]", "[text?]"),
            ("(text->num)?", "(text->num)?"),
            ("<b | a: num>", "<a: num | b>"),
            ("<a | b>?", "<a | b>?"),
            ("<f: text->num | g>", "<f: text->num | g>"),
            ("[<x: <y | z: (num, text)>>]", "[<x: <y | z: (num, text)>>]"),
            ("<a: num>->num", "<a: num>->num"),
        ] {
            let t = Ty::parse(s).unwrap();
            assert_eq!(t.to_string(), shown, "{s}");
            assert_eq!(Ty::parse(shown).unwrap(), t, "{s}");
        }
        let curried = Ty::parse("text->[text]->num").unwrap();
        let num = Ty::parse("num").unwrap();
        assert_eq!(curried, Ty::func(Ty::parse("text").unwrap(), Ty::func(Ty::parse("[text]").unwrap(), num.clone())));
        let returned = Ty::parse("num->(num->num)").unwrap();
        assert_ne!(returned, Ty::parse("num->num->num").unwrap());
        assert_eq!(returned.params_of(), (vec![&num], &Ty::parse("num->num").unwrap()));
        assert_eq!(Ty::function(&[num], Ty::parse("num->num").unwrap()), returned);
        assert!(Ty::parse("pipe").is_err());
        for (bad, msg) in [("int", "unknown type int"), ("group", "unknown type group"), ("a", "unknown type a; known: num f64 u8 u16 u32 i8 i16 i32 i64 f32 text (table k v), "), ("any", "unknown type any"), ("text->", "unknown type text->"), ("->num", "unknown type ->num"), ("(num, [text]", "unknown type (num, [text]"), ("(num, int)", "unknown type int")] {
            let e = Ty::parse(bad).unwrap_err();
            assert!(e.contains(msg), "{bad}: {e}");
        }
        assert_eq!(Ty::parse("text??").unwrap(), Ty::opt(Ty::parse("text?").unwrap()).unwrap(), "X?? is a type of its own");
        assert_eq!(Ty::parse("text?").unwrap(), Ty::parse("<none | some: text>").unwrap(), "X? is the sum of the @postfix alias");
        assert_eq!(Ty::parse("<none | some: text>").unwrap().to_string(), "<none | some: text>");
        assert_ne!(Ty::parse("text??").unwrap(), Ty::parse("text?").unwrap());
        assert_eq!(Ty::parse("text??").unwrap().to_string(), "text??");
        assert_eq!(Ty::parse("<a | b: num>").unwrap(), Ty::parse("<b: num | a>").unwrap());
        assert_ne!(Ty::parse("<a | b: num>").unwrap(), Ty::parse("<a | b: text>").unwrap());
        for (bad, msg) in [("<>", "a sum has one or more tags: <>"), ("<a | a>", "tag a appears twice in <a | a>"), ("<a | b", "unknown type <a | b")] {
            let e = Ty::parse(bad).unwrap_err();
            assert!(e.contains(msg), "{bad}: {e}");
        }
        let (body, recursive) = Ty::parse_alias("<nil | cons: (a, (list a))>", "list", &['a']).unwrap();
        assert!(recursive && body.has_free_rec());
        let list = Ty::Rec(Arc::new(body.sum().unwrap().clone()));
        assert!(!list.has_free_rec());
        let rose_body = Ty::Sum(Arc::new(Sum { tags: vec![("node".into(), Some(Ty::Tuple(vec![Ty::Var(0), crate::sums::subst(&list, &[Ty::RecVar(0)])].into())))].into(), hint: Hint::default() }));
        let Ty::Sum(s) = &rose_body else { unreachable!() };
        let Some(Ty::Tuple(ts)) = &s.tags[0].1 else { unreachable!() };
        let Ty::Rec(inner) = &ts[1] else { unreachable!("the list inside") };
        let Some(Ty::Tuple(cons)) = &inner.tags[0].1 else { unreachable!() };
        assert_eq!(cons[0], Ty::RecVar(1), "the rose's reference moves past the list's Rec");
        assert_eq!(cons[1], Ty::RecVar(0));
        assert!(rose_body.has_free_rec() && !Ty::Rec(Arc::new(s.as_ref().clone())).has_free_rec());
        let mut vars = Vec::new();
        let t = Ty::parse_in("(b->num)->[a]->[b]", Some(&mut vars)).unwrap();
        assert_eq!((t.to_string(), vars), ("(a->num)->[b]->[a]".to_string(), vec!['b', 'a']));
    }
}
