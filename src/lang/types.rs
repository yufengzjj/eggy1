//! The types of the pipeline language and the signatures of functions: `Ty`, `Param`, `Sig`.

use super::rep::Carrier;
use std::fmt;
use std::sync::{Arc, LazyLock};

/// A foreign type a registered source declares by an item `(foreign NAME CARRIER)` or
/// `(foreign (NAME PARAM ...) CARRIER)`.
#[derive(Debug)]
pub struct ForeignType {
    pub name: String,
    pub params: Vec<String>,
    pub carrier: Carrier,
    pub module: &'static str,
    pub doc: String,
    /// The literals it is the type of (`@integers`, `@strings`).
    pub literal: Option<Literal>,
}

/// The literals a foreign type declares itself the type of: `@integers` (`3`, carried as
/// `word`) or `@strings` (`"abc"`, carried as `str`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Literal {
    Integers,
    Strings,
}

impl Literal {
    const ALL: [(Literal, &'static str, Carrier); 2] = [(Literal::Integers, "integers", Carrier::Word), (Literal::Strings, "strings", Carrier::Str)];

    pub fn name(self) -> &'static str {
        Literal::ALL.iter().find(|(l, ..)| *l == self).unwrap().1
    }

    /// The carrier its values have.
    pub fn carrier(self) -> Carrier {
        Literal::ALL.iter().find(|(l, ..)| *l == self).unwrap().2
    }

    fn named(n: &str) -> Option<Literal> {
        Literal::ALL.iter().find(|(_, m, _)| *m == n).map(|(l, ..)| *l)
    }

    /// The literals whose values a carrier holds.
    pub fn of(c: Carrier) -> Option<Literal> {
        Literal::ALL.iter().find(|(.., k)| *k == c).map(|(l, ..)| *l)
    }

    /// The type of these literals, which a registered source declares.
    pub fn ty(self) -> Option<&'static Ty> {
        static TYS: LazyLock<Vec<(Literal, Ty)>> = LazyLock::new(|| {
            (0..foreign_types().len()).filter_map(|i| foreign_types()[i].literal.map(|l| (l, Ty::Foreign(Elem(i as u8), no_args())))).collect()
        });
        TYS.iter().find(|(l, _)| *l == self).map(|(_, t)| t)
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
        let attr = self.literal.map_or_else(String::new, |l| format!("@{} ", l.name()));
        format!("(foreign {attr}{} {})", self.written(), self.carrier.name())
    }

    /// `NAME`, or `(NAME PARAM ...)`.
    fn written(&self) -> String {
        match self.params.is_empty() {
            true => self.name.clone(),
            false => format!("({} {})", self.name, self.params.join(" ")),
        }
    }
}

/// Every foreign type, in the order of the sources.
pub fn foreign_types() -> &'static [ForeignType] {
    static ALL: LazyLock<Vec<ForeignType>> = LazyLock::new(|| {
        let mut out: Vec<ForeignType> = Vec::new();
        for (module, text) in super::source::CORE_SOURCES.iter().chain(super::host::SOURCES.iter()) {
            let items = super::builtins::declarations(text, "(foreign").unwrap_or_else(|e| panic!("the source of {module}: {e}"));
            for (n, doc, item) in items {
                let t = foreign_type(&item, module, doc, &out).unwrap_or_else(|e| panic!("the source of {module}: line {n}: {e}"));
                out.push(t);
            }
        }
        assert!(out.len() <= u8::MAX as usize, "at most 255 foreign types");
        out
    });
    &ALL
}

/// The foreign type the item `item` of the source of `module` declares, after the types
/// `before`.
pub(crate) fn foreign_type(item: &str, module: &'static str, doc: Option<String>, before: &[ForeignType]) -> Result<ForeignType, String> {
    let (attrs, name, params, carrier) = super::reader::foreign_item(&super::lexer::lex(item)?)?;
    let doc = doc.ok_or_else(|| format!("{name} has no description: write one comment line right before it"))?;
    if before.iter().any(|t| t.name == name) {
        return Err(format!("type {name} is declared twice"));
    }
    if let Some(p) = params.iter().enumerate().find(|(i, p)| !(p.len() == 1 && p.as_bytes()[0].is_ascii_lowercase()) || params[..*i].contains(p)).map(|(_, p)| p) {
        return Err(format!("{name}: the parameters of a type are distinct letters, as in (table k v), not {p}"));
    }
    let carrier = match Carrier::named(&carrier) {
        Some(Carrier::Seq) => return Err(format!("{name}: a foreign type is carried as word, str or obj; seq carries the lists of the core")),
        Some(c) => c,
        None => return Err(format!("{name}: unknown carrier {carrier}; carriers: word str obj")),
    };
    let mut literal = None;
    for a in &attrs {
        let Some(l) = Literal::named(a) else { return Err(format!("{name}: unknown attribute @{a}; known: @integers @strings")) };
        if let Some(k) = literal {
            return Err(format!("{name}: a type is the type of one kind of literal; found @{} and @{a}", Literal::name(k)));
        }
        if let Some(o) = before.iter().find(|t| t.literal == Some(l)) {
            return Err(format!("@{a} is declared on {} and on {name}: one type has it", o.name));
        }
        if carrier != l.carrier() {
            return Err(format!("{name}: @{a} needs the carrier {}; found {}", l.carrier().name(), carrier.name()));
        }
        if !params.is_empty() {
            return Err(format!("{name}: @{a} is on a type without parameters"));
        }
        literal = Some(l);
    }
    Ok(ForeignType { name, params, carrier, module, doc, literal })
}

/// A foreign type, by its place in `foreign_types`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Elem(u8);

impl Elem {
    pub fn name(self) -> &'static str {
        &self.ty().name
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
    /// A value only formatted (`print`): any value.
    Any,
    /// A value of a type a library registers (`term`), with its type arguments
    /// (`(table term num)`), as many as its parameters.
    Foreign(Elem, Arc<[Ty]>),
    /// `[X]`: a list of values of one type.
    List(Arc<Ty>),
    /// `X?`: a value of `X` or none; never itself `Y?`.
    Opt(Arc<Ty>),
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
    /// passes its input on.
    Nothing,
    /// `<tag: T | tag2 | ...>`: one of its tags, each with the value it carries.
    Sum(Arc<Sum>),
    /// A recursive sum, which refers to itself by `RecVar(0)` (de Bruijn); only an alias makes one.
    Rec(Arc<Sum>),
    /// The recursive sum `k` `Rec`s out.
    RecVar(u32),
}

/// The tags of a sum, sorted by name, each with the type of the value it carries; and the alias
/// it is written by.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sum {
    pub tags: Arc<[(Arc<str>, Option<Ty>)]>,
    pub hint: Hint,
}

/// The alias a type came from and its arguments, which it is printed by; types are equal
/// whatever their hints.
#[derive(Clone, Debug, Default)]
pub struct Hint(pub Option<Arc<(String, Arc<[Ty]>)>>);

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
        let tags = self.tags.iter().map(|(n, t)| (n.clone(), t.as_ref().map(|t| f(t, false)))).collect();
        let hint = Hint(self.hint.0.as_ref().map(|h| Arc::new((h.0.clone(), h.1.iter().map(|t| f(t, true)).collect()))));
        Sum { tags, hint }
    }

    /// The type a tag carries: `None` for a tag it lacks, `Some(None)` for one without a value.
    pub fn tag(&self, n: &str) -> Option<Option<&Ty>> {
        self.tags.iter().find(|(t, _)| &**t == n).map(|(_, t)| t.as_ref())
    }

    /// Whether `o` has the same tags, each carrying a value or not alike.
    pub fn same_tags(&self, o: &Sum) -> bool {
        self.tags.len() == o.tags.len() && self.tags.iter().zip(o.tags.iter()).all(|(a, b)| a.0 == b.0 && a.1.is_some() == b.1.is_some())
    }
}

impl Ty {
    /// The host's element type, `term`.
    pub fn term() -> Ty {
        static TERM: LazyLock<Ty> = LazyLock::new(|| Ty::Foreign(Elem::named("term").expect("the host registers term"), no_args()));
        TERM.clone()
    }

    /// std's `num`, which the reading and evaluation still single out (`is_num`).
    pub fn num() -> Ty {
        Ty::num_ref().clone()
    }

    pub fn num_ref() -> &'static Ty {
        static NUM: LazyLock<Ty> = LazyLock::new(|| Ty::Foreign(Elem::named("num").expect("std declares num"), no_args()));
        &NUM
    }

    /// std's `text` (`is_text`).
    pub fn text() -> Ty {
        Ty::text_ref().clone()
    }

    pub fn text_ref() -> &'static Ty {
        static TEXT: LazyLock<Ty> = LazyLock::new(|| Ty::Foreign(Elem::named("text").expect("std declares text"), no_args()));
        &TEXT
    }

    #[inline]
    pub fn is_num(&self) -> bool {
        matches!((self, Ty::num_ref()), (Ty::Foreign(e, _), Ty::Foreign(n, _)) if e == n)
    }

    #[inline]
    pub fn is_text(&self) -> bool {
        matches!((self, Ty::text_ref()), (Ty::Foreign(e, _), Ty::Foreign(n, _)) if e == n)
    }

    /// Whether it is std's `num` or `text`, which `is_element` and `is_value` leave out.
    pub(crate) fn is_num_or_text(&self) -> bool {
        self.is_num() || self.is_text()
    }

    pub fn list(t: Ty) -> Ty {
        Ty::List(Arc::new(t))
    }

    /// `t?`; `t` itself where it is one already.
    pub fn opt(t: Ty) -> Ty {
        match t {
            t @ Ty::Opt(_) => t,
            t => Ty::Opt(Arc::new(t)),
        }
    }

    pub fn func(a: Ty, b: Ty) -> Ty {
        Ty::Fn(Arc::new(a), Arc::new(b))
    }

    /// `[term]->[term]`.
    pub fn pipe() -> Ty {
        Ty::func(Ty::list(Ty::term()), Ty::list(Ty::term()))
    }

    pub fn is_list(&self) -> bool {
        matches!(self, Ty::List(_))
    }

    pub fn is_opt(&self) -> bool {
        matches!(self, Ty::Opt(_))
    }

    /// Whether it is a value one element stands for: a foreign value, `X?`, or a variable.
    pub fn is_element(&self) -> bool {
        matches!(self, Ty::Foreign(..) | Ty::Opt(_) | Ty::Var(_) | Ty::Sum(_) | Ty::Rec(_)) && !self.is_num_or_text()
    }

    /// The type of the elements of a list type.
    pub fn elem(&self) -> Option<&Ty> {
        match self {
            Ty::List(e) => Some(e),
            _ => None,
        }
    }

    /// `[A]->[B]`: a function of a list that gives a list.
    pub fn is_pipe(&self) -> bool {
        matches!(self, Ty::Fn(a, b) if a.is_list() && b.is_list())
    }

    /// Whether an argument of this type is written as an expression: `num`, evaluated once at
    /// the call, or a function of the input that gives a number (`a->num`, `[term]->num`).
    pub fn is_expr(&self) -> bool {
        match self {
            Ty::Fn(a, b) => a.is_argument() && b.is_num(),
            t => t.is_num(),
        }
    }

    /// Whether an argument of this type is written as a step: a function that gives no number
    /// and no text.
    pub fn is_step(&self) -> bool {
        matches!(self, Ty::Fn(_, b) if !b.is_num_or_text())
    }

    /// The type of the value of an `X?`, `X`; else the type itself.
    pub fn inner(&self) -> &Ty {
        match self {
            Ty::Opt(x) => x,
            t => t,
        }
    }

    /// Whether a value of this type is one a step gives or takes: no function, `any` or
    /// nothing.
    pub(crate) fn is_value(&self) -> bool {
        matches!(self, Ty::List(_) | Ty::Foreign(..) | Ty::Opt(_) | Ty::Var(_) | Ty::Sum(_) | Ty::Rec(_)) && !self.is_num_or_text()
    }

    /// Whether this is a function value's type: its parameters and its result values, the
    /// result maybe a function value itself.
    pub fn is_function(&self) -> bool {
        let value = |t: &Ty| !matches!(t, Ty::Any | Ty::Nothing | Ty::Returned(_));
        match self {
            Ty::Fn(a, b) => value(a) && (value(b) || matches!(&**b, Ty::Returned(f) if f.is_function())),
            _ => false,
        }
    }

    /// Whether an argument of this function type is written as a step or an expression on the
    /// implicit input: one parameter, of a type a step gives, and a result that is no function.
    pub fn reads_input(&self) -> bool {
        matches!(self, Ty::Fn(a, b) if a.is_argument() && !matches!(**b, Ty::Fn(..) | Ty::Returned(_)))
    }

    /// Whether a function of this type is called on a list or an element written as one
    /// item (`(p g)`), as a step is: one parameter of such a type, and a result that is no
    /// function.
    pub(crate) fn on_step_value(&self) -> bool {
        matches!(self, Ty::Fn(a, b) if a.is_value() && !matches!(**b, Ty::Fn(..) | Ty::Returned(_)))
    }

    /// Whether a value of this type is one an argument of a value parameter gives: no
    /// function, `any` or nothing.
    pub(crate) fn is_argument(&self) -> bool {
        !matches!(self, Ty::Fn(..) | Ty::Any | Ty::Nothing | Ty::Returned(_))
    }

    /// The parameter types of a function type, in order, and its result: `A->B->C` takes `A`
    /// and `B`, `A->(B->C)` takes `A` and gives `B->C`.
    pub fn params_of(&self) -> (Vec<&Ty>, &Ty) {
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
    pub fn function(params: &[Ty], result: Ty) -> Ty {
        let result = match result {
            f @ Ty::Fn(..) if !params.is_empty() => Ty::Returned(Arc::new(f)),
            r => r,
        };
        params.iter().rev().fold(result, |r, p| Ty::func(p.clone(), r))
    }

    /// Whether a value of this type can be given where `want` is wanted, converted as a junction
    /// converts (`flow::fits`).
    pub fn fits(&self, want: &Ty) -> bool {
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
    pub fn has_vars(&self) -> bool {
        match self {
            Ty::Var(_) => true,
            Ty::List(t) | Ty::Opt(t) | Ty::Returned(t) => t.has_vars(),
            Ty::Fn(a, b) => a.has_vars() || b.has_vars(),
            Ty::Tuple(ts) | Ty::Foreign(_, ts) => ts.iter().any(Ty::has_vars),
            Ty::Sum(s) | Ty::Rec(s) => s.parts().any(Ty::has_vars),
            _ => false,
        }
    }

    /// Whether it holds the variable `k`.
    pub fn holds_var(&self, k: u32) -> bool {
        match self {
            Ty::Var(j) => *j == k,
            Ty::List(t) | Ty::Opt(t) | Ty::Returned(t) => t.holds_var(k),
            Ty::Fn(a, b) => a.holds_var(k) || b.holds_var(k),
            Ty::Tuple(ts) | Ty::Foreign(_, ts) => ts.iter().any(|t| t.holds_var(k)),
            Ty::Sum(s) | Ty::Rec(s) => s.parts().any(|t| t.holds_var(k)),
            _ => false,
        }
    }

    /// The largest variable it holds, plus 1; 0 without any.
    pub fn var_count(&self) -> u32 {
        match self {
            Ty::Var(k) => k.saturating_add(1),
            Ty::List(t) | Ty::Opt(t) | Ty::Returned(t) => t.var_count(),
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
            Ty::List(t) => Ty::list(t.map_vars(f)),
            Ty::Opt(t) => Ty::opt(t.map_vars(f)),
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
    pub fn walk(&self, depth: u32, f: &mut dyn FnMut(&Ty, u32) -> Option<Ty>) -> Ty {
        if let Some(t) = f(self, depth) {
            return t;
        }
        match self {
            Ty::List(t) => Ty::List(Arc::new(t.walk(depth, f))),
            Ty::Opt(t) => Ty::Opt(Arc::new(t.walk(depth, f))),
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
    pub fn has_free_rec(&self) -> bool {
        fn free(t: &Ty, d: u32) -> bool {
            match t {
                Ty::RecVar(k) => *k >= d,
                Ty::List(t) | Ty::Opt(t) | Ty::Returned(t) => free(t, d),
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
    pub fn sum(&self) -> Option<&Sum> {
        match self {
            Ty::Sum(s) | Ty::Rec(s) => Some(s),
            _ => None,
        }
    }

    /// Reads `num`, `[term]->[term]`, `term->[term]->num`, `num->(num->num)`, `(num, [term])`,
    /// `term?`, `(table term num)`: a type a program writes, without type variables.
    pub fn parse(s: &str) -> Result<Ty, String> {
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
    pub fn tuple(ts: Vec<Ty>) -> Result<Ty, String> {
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
            Ty::Foreign(e, ts) => {
                let args: Vec<String> = ts.iter().map(|t| if matches!(t, Ty::Fn(..)) { format!("({})", t.shown(names)) } else { t.shown(names) }).collect();
                format!("({} {})", e.name(), args.join(" "))
            }
            Ty::Sum(s) | Ty::Rec(s) => match &s.hint.0 {
                Some(h) if h.1.is_empty() => super::sums::shown_alias(&h.0),
                Some(h) => {
                    let args: Vec<String> = h.1.iter().map(|t| if matches!(t, Ty::Fn(..)) { format!("({})", t.shown(names)) } else { t.shown(names) }).collect();
                    format!("({} {})", super::sums::shown_alias(&h.0), args.join(" "))
                }
                None => {
                    let tags: Vec<String> = s.tags.iter().map(|(n, t)| t.as_ref().map_or_else(|| n.to_string(), |t| format!("{n}: {}", t.shown(names)))).collect();
                    format!("<{}>", tags.join(" | "))
                }
            },
            Ty::RecVar(k) => format!("^{k}"),
            Ty::List(e) => format!("[{}]", e.shown(names)),
            Ty::Opt(e) if matches!(**e, Ty::Fn(..)) => format!("({})?", e.shown(names)),
            Ty::Opt(e) => format!("{}?", e.shown(names)),
            Ty::Var(k) => name(*k, names),
            Ty::Any => "any".into(),
        }
    }
}

/// The types a program writes: the names, then how types are built of them.
pub(crate) fn known_types() -> String {
    let mut foreign: Vec<String> = foreign_types().iter().map(ForeignType::written).collect();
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
            if matches!(t, Ty::Opt(_)) {
                return Err(format!("{t}? is written {t}, in {}", self.s));
            }
            t = Ty::opt(t);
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
                Ok((Ty::list(e), false))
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
        let mut tags: Vec<(Arc<str>, Option<Ty>)> = Vec::new();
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
            if tags.iter().any(|(m, _)| &**m == n) {
                return Err(format!("tag {n} appears twice in {}", self.s));
            }
            tags.push((n.into(), t));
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
            && (w == this || super::names::split(w).1 == this && super::names::split(w).0 == super::names::own())
        {
            return Ok(Some(Named::This(n)));
        }
        Ok(super::sums::lookup(w)?.map(Named::Alias))
    }

    /// The alias `n` given the arguments `args`, written from `start` on.
    fn applied_alias(&mut self, n: Named, args: Vec<Ty>, start: usize) -> Result<Ty, String> {
        let found = self.s[start..self.at].trim().to_string();
        let (name, params) = match &n {
            Named::This(k) => (self.this.unwrap().0.to_string(), self.vars.as_ref().map(|v| v.iter().take(*k).map(char::to_string).collect::<Vec<_>>()).unwrap_or_default()),
            Named::Alias(a) => (super::sums::shown_alias(&a.full()), a.params.iter().map(char::to_string).collect()),
        };
        if args.len() != params.len() {
            let written = if params.is_empty() { name.clone() } else { format!("({name} {})", params.join(" ")) };
            return Err(match params.len() {
                0 => format!("{name} has no type parameters; found {found}"),
                1 => format!("{name} has 1 type parameter, as in {written}; found {found}"),
                k => format!("{name} has {k} type parameters, as in {written}; found {found}"),
            });
        }
        match n {
            Named::This(_) => {
                if args.iter().enumerate().any(|(i, t)| *t != Ty::Var(i as u32)) {
                    let written = if params.is_empty() { name.clone() } else { format!("({name} {})", params.join(" ")) };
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
    pub name: String,
    pub ty: Ty,
    pub rep: Rep,
}

impl Param {
    fn shown(&self, names: &mut Vec<u32>) -> String {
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
    pub name: String,
    /// The module that declares or defines it.
    pub module: String,
    /// The parameters before the last one.
    pub params: Vec<Param>,
    /// The last parameter, which the previous step's output fills where a call leaves it out;
    /// `None` for an operator and a built-in without a result, whose last parameter is the
    /// last of `params` (a `def` without a result has it here).
    pub last: Option<Param>,
    /// `Ty::Nothing` for a function declared without one.
    pub result: Ty,
    /// `@timed`: a call past the time limit is skipped, giving its last parameter's value.
    pub timed: bool,
    /// `@pure`: a call gives the same value for the same arguments and values of the variables,
    /// and does nothing else.
    pub pure: bool,
    /// The comment line before the declaration.
    pub doc: String,
    /// The constraints on its type variables (`where a: pretty`).
    pub wheres: super::traits::Wheres,
}

impl Sig {
    /// Whether a call written for `self` fits `o`: the same parameter and input types and
    /// result, the names aside.
    pub fn same_shape(&self, o: &Sig) -> bool {
        let shape = |p: &Param| (p.ty.clone(), p.rep);
        self.params.iter().map(shape).eq(o.params.iter().map(shape)) && self.last.as_ref().map(shape) == o.last.as_ref().map(shape) && self.result == o.result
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
    pub fn vars(&self) -> u32 {
        self.params.iter().chain(&self.last).map(|p| p.ty.var_count()).chain([self.result.var_count()]).max().unwrap_or(0)
    }

    /// Whether it is an operator, written infix (`a + b`) or prefix (`!a`), not by name.
    pub fn is_op(&self) -> bool {
        self.last.is_none() && self.result != Ty::Nothing && !self.params.is_empty()
    }

    /// Whether it gives no value, so a step of it passes its input on.
    pub fn gives_nothing(&self) -> bool {
        self.result == Ty::Nothing
    }

    /// Whether it gives a number, so belongs in expressions, not steps.
    pub fn is_number(&self) -> bool {
        self.result.is_num()
    }

    /// Whether it gives a value of a type variable, which the check gives at each call: it
    /// may stand where a number is read (`else`, `id`).
    pub fn gives_var(&self) -> bool {
        matches!(self.result, Ty::Var(_))
    }

    /// Whether it gives a text, so ends a top-level statement or is the input of `parse`.
    pub fn is_text(&self) -> bool {
        self.result.is_text()
    }

    /// The parameter an argument at position `i` of a call is for: the last one for the
    /// arguments of a `TYPE...` parameter, the input for the one past the parameters.
    pub fn param(&self, i: usize) -> Option<&Param> {
        self.params.get(i).or_else(|| self.params.last().filter(|p| p.rep == Rep::Many)).or_else(|| self.last.as_ref().filter(|_| i == self.params.len()))
    }

    /// Whether a call must write an argument.
    pub fn required(&self) -> bool {
        !self.params.is_empty()
    }

    /// How many arguments a call takes, the input among them: `3 arguments; | gives the last`.
    pub fn arity(&self) -> String {
        let input = usize::from(self.last.is_some());
        let least = self.params.len() + input;
        let n = match self.params.iter().any(|p| p.rep == Rep::Many) {
            true => format!("{least} or more arguments"),
            false if least == 1 => "1 argument".into(),
            false => format!("{least} arguments"),
        };
        match &self.last {
            Some(i) if i.ty.is_value() => format!("{n}; | gives the last"),
            _ => n,
        }
    }

    /// `MODULE.NAME`.
    pub fn full(&self) -> String {
        super::names::full(&self.module, &self.name)
    }

    /// The declaration as its source writes it.
    pub fn decl(&self) -> String {
        self.decl_as(&self.name)
    }

    /// The declaration with the full name.
    pub fn decl_full(&self) -> String {
        self.decl_as(&self.full())
    }

    /// `(MODULE.NAME PARAM:TYPE ...) RESULT`.
    pub fn full_written(&self) -> String {
        self.written(&self.full())
    }

    fn decl_as(&self, name: &str) -> String {
        let attrs = [(self.pure, "@pure "), (self.timed, "@timed ")];
        let attrs: String = attrs.iter().filter(|(on, _)| *on).map(|(_, a)| *a).collect();
        format!("(extern {attrs}{})", self.written(name))
    }

    /// `(NAME PARAM:TYPE ... INPUT:TYPE) RESULT` with the name `name`, the type variables
    /// named by first appearance.
    fn written(&self, name: &str) -> String {
        let names = &mut Vec::new();
        let mut s = format!("({name}");
        for p in self.params.iter().chain(&self.last) {
            s += &format!(" {}", p.shown(names));
        }
        let s = match self.result {
            Ty::Nothing => s + ")",
            ref r => format!("{s}) {}", r.shown(names)),
        };
        s + &where_text(&self.wheres, names)
    }
}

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

/// `(NAME PARAM:TYPE ... INPUT:TYPE) RESULT`, the name as the parse under way writes it.
impl fmt::Display for Sig {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let name = if self.module.is_empty() { self.name.clone() } else { super::names::shown(&self.module, &self.name) };
        f.write_str(&self.written(&name))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn types() {
        for (s, shown) in [
            ("num", "num"),
            ("term?", "term?"),
            ("[term]->[term]", "[term]->[term]"),
            ("term->num", "term->num"),
            ("term->[term]->num", "term->[term]->num"),
            ("([term]->[term])->num", "([term]->[term])->num"),
            ("term->term?", "term->term?"),
            ("[term]->[term]->[term]", "[term]->[term]->[term]"),
            ("(num,[term])", "(num, [term])"),
            ("(num, ([term], text), term->num)", "(num, ([term], text), term->num)"),
            ("(term->num)->num", "(term->num)->num"),
            ("num->(([term]->[term])->[term])", "num->(([term]->[term])->[term])"),
            ("[term]->([term]->[term])", "[term]->([term]->[term])"),
            ("num->(num->num)->num", "num->(num->num)->num"),
            ("[[term]]", "[[term]]"),
            ("[num]", "[num]"),
            ("[(num, text)]", "[(num, text)]"),
            ("(num, term)", "(num, term)"),
            ("term?->num", "term?->num"),
            ("[term?]", "[term?]"),
            ("(term->num)?", "(term->num)?"),
            ("<b | a: num>", "<a: num | b>"),
            ("<a | b>?", "<a | b>?"),
            ("<f: term->num | g>", "<f: term->num | g>"),
            ("[<x: <y | z: (num, text)>>]", "[<x: <y | z: (num, text)>>]"),
            ("<a: num>->num", "<a: num>->num"),
        ] {
            let t = Ty::parse(s).unwrap();
            assert_eq!(t.to_string(), shown, "{s}");
            assert_eq!(Ty::parse(shown).unwrap(), t, "{s}");
        }
        let curried = Ty::parse("term->[term]->num").unwrap();
        assert_eq!(curried, Ty::func(Ty::term(), Ty::func(Ty::list(Ty::term()), Ty::num())));
        let returned = Ty::parse("num->(num->num)").unwrap();
        assert_ne!(returned, Ty::parse("num->num->num").unwrap());
        assert_eq!(returned.params_of(), (vec![&Ty::num()], &Ty::parse("num->num").unwrap()));
        assert_eq!(Ty::function(&[Ty::num()], Ty::parse("num->num").unwrap()), returned);
        assert!(Ty::parse("[term]->[term]").unwrap().is_pipe() && Ty::parse("pipe").is_err() && Ty::parse("term->num").unwrap().is_expr() && !Ty::parse("term->term").unwrap().is_expr());
        for (bad, msg) in [("int", "unknown type int"), ("group", "unknown type group"), ("a", "unknown type a; known: num text term counter proof_lims tfunc_lims "), ("any", "unknown type any"), ("term->", "unknown type term->"), ("->num", "unknown type ->num"), ("term??", "term?? is written term?"), ("(num, [term]", "unknown type (num, [term]"), ("(num, int)", "unknown type int")] {
            let e = Ty::parse(bad).unwrap_err();
            assert!(e.contains(msg), "{bad}: {e}");
        }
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
        let rose_body = Ty::Sum(Arc::new(Sum { tags: vec![("node".into(), Some(Ty::Tuple(vec![Ty::Var(0), crate::lang::sums::subst(&list, &[Ty::RecVar(0)])].into())))].into(), hint: Hint::default() }));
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
