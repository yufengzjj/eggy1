//! Modules and the names in them (`tenon-lang/docs/modules.md`): every function and global
//! variable belongs to a module and has the full name `MODULE.NAME`. A name written without a
//! module is looked up in the module of the text being read and the modules it opened; one
//! found in more than one of them is an error. The modules of the parse under way are in
//! `vars::PARSED` beside its variables, so that a snapshot of the parse holds both.

use crate::hash::FastMap;
use super::lexer::NumForm;
use crate::sym::{Full, Sym};
use crate::interp::vars::{PARSED, Parsed};

/// The module of a program the caller gives as a text, not read from a file.
pub const PROGRAM: &str = "program";

/// The name with no text, the module of a name that has none.
pub(crate) fn none() -> Sym {
    Sym::EMPTY
}

/// The modules every program opens: those the installed libraries open, in their order.
pub fn core() -> &'static [Sym] {
    crate::host::registry::installed().opened()
}

/// The modules of a parse: the module whose text is read, the modules that text opened, every
/// module read and where from, and which modules define each name that is not built in.
#[derive(Clone, Debug, PartialEq)]
pub struct Space {
    pub own: Sym,
    pub opened: Vec<Sym>,
    /// Each module read, the key of its source (a file, or a source the host registers) and
    /// how the import wrote it.
    pub loaded: std::sync::Arc<Vec<(Sym, String, String)>>,
    /// Each import: the module whose text writes it, then the module it reads.
    pub reads: Vec<(Sym, Sym)>,
    /// For each name a `def`, `let` or variable defines, the modules it is defined in; shared
    /// by the copies of a parse until one defines more.
    defined: std::sync::Arc<FastMap<Sym, Vec<Sym>>>,
    /// For each alias name, the modules that define it.
    types: std::sync::Arc<FastMap<Sym, Vec<Sym>>>,
    /// The aliases by full name.
    pub(crate) aliases: std::sync::Arc<FastMap<Full, std::sync::Arc<crate::types::sums::Alias>>>,
    /// The tags by full name: the alias and the place of the tag in it.
    pub(crate) tags: std::sync::Arc<FastMap<Full, (std::sync::Arc<crate::types::sums::Alias>, usize)>>,
    /// The traits by full name.
    pub(crate) traits: std::sync::Arc<FastMap<Full, std::sync::Arc<crate::types::traits::Trait>>>,
    /// The methods of the traits by full name.
    pub(crate) methods: std::sync::Arc<FastMap<Full, crate::host::builtins::BuiltinRef>>,
    /// The implementations of every module read, in the order read.
    pub(crate) impls: std::sync::Arc<Vec<std::sync::Arc<crate::types::traits::ImplDef>>>,
    /// Each `(infix ...)` and `(prefix ...)` item read, in the order read.
    pub(crate) declared: std::sync::Arc<Vec<Declared>>,
    /// Each `(literal ...)` item read, in the order read.
    pub(crate) literals: std::sync::Arc<Vec<LitBinding>>,
    /// Each import that opened a module: the module whose text writes it, the module, and the
    /// place of the import item (`at`).
    pub(crate) opened_at: Vec<(Sym, Sym, Place)>,
    /// The place of the item read, which the declarations before it are seen from; past every
    /// place outside a text read, which sees them all.
    pub(crate) at: Place,
    /// The number the next text read is given.
    pub(crate) next_text: usize,
}

/// Where an item stands: the number of its text, in the order the texts started to be read,
/// and its position among the items of that text.
pub(crate) type Place = (usize, usize);

/// How a declared operator groups and binds: `(infix left 5 +)` is `Left` at 5.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum Assoc {
    Left,
    Right,
    None,
    Prefix,
}

/// The grouping and level `(infix ...)` or `(prefix ...)` gives an operator.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Fixity {
    pub(crate) assoc: Assoc,
    pub(crate) level: u8,
}

impl Fixity {
    /// The declaration item that gives it to `sym`.
    pub(crate) fn item(&self, syms: &str) -> String {
        match self.assoc {
            Assoc::Prefix => format!("(prefix {} {syms})", self.level),
            a => format!("(infix {} {} {syms})", format!("{a:?}").to_lowercase(), self.level),
        }
    }
}

/// An operator's declaration: its module, its symbol, how it groups and binds, the place of its
/// item and that item's position among the module's declaration items.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Declared {
    pub(crate) module: Sym,
    pub(crate) sym: Sym,
    pub(crate) fixity: Fixity,
    pub(crate) at: Place,
    pub(crate) item: usize,
}

/// A `(literal ...)` item read: what it binds, as written, its module, the place of its item and
/// that item's position among the module's declaration items.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct LitBinding {
    pub(crate) binds: Binds,
    pub(crate) written: super::source::Written,
    pub(crate) module: Sym,
    pub(crate) at: Place,
    pub(crate) item: usize,
}

/// The literals a `(literal ...)` item binds: their type, and for a suffix or a string the full
/// name of the function that converts them.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Binds {
    Numbers(NumForm, crate::types::Ty),
    Suffix(NumForm, Sym, Full, crate::types::Ty),
    Strings(crate::types::Ty, Full),
}

/// The kind of literal written: an integer or a float without a suffix, one with this suffix,
/// a string.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum LitKind<'a> {
    Number(NumForm),
    Suffix(NumForm, &'a str),
    Str,
}

impl Binds {
    fn binds(&self, k: LitKind) -> bool {
        match (self, k) {
            (Binds::Numbers(f, _), LitKind::Number(g)) => *f == g,
            (Binds::Strings(..), LitKind::Str) => true,
            (Binds::Suffix(f, s, ..), LitKind::Suffix(g, x)) => *f == g && *s == x,
            _ => false,
        }
    }
}

impl Default for Space {
    fn default() -> Space {
        Space {
            own: none(),
            opened: Vec::new(),
            loaded: Default::default(),
            reads: Vec::new(),
            defined: Default::default(),
            types: Default::default(),
            aliases: Default::default(),
            tags: Default::default(),
            traits: Default::default(),
            methods: Default::default(),
            impls: Default::default(),
            declared: Default::default(),
            literals: Default::default(),
            opened_at: Vec::new(),
            at: (usize::MAX, 0),
            next_text: 0,
        }
    }
}

impl Space {
    /// Whether the operator written `sym` (a prefix operator's where `prefix`) is declared in
    /// the module `m` where the item at `at` reads it: its own declarations before that item,
    /// another module's where an import before it opened that module.
    fn declares_here(&self, d: &Declared, m: Sym, at: Place) -> bool {
        self.seen_from(d.module, d.at, m, at)
    }

    /// Whether an item of the module `module` at `item_at` is seen in the module `m` where the
    /// item at `at` reads it: one of its own module before that item, another module's where an
    /// import before it opened that module.
    fn seen_from(&self, module: Sym, item_at: Place, m: Sym, at: Place) -> bool {
        match module == self.own {
            true => item_at < at,
            false => module == m && self.opened_at.iter().filter(|(o, n, _)| *o == self.own && *n == m).all(|(_, _, p)| *p <= at),
        }
    }

    /// The `(literal ...)` items that bind literals of the kind `k` where the item read stands:
    /// the one that does, `None` where none does, an error where two do.
    pub(crate) fn literal_binding(&self, k: LitKind, written: &str) -> Result<Option<&LitBinding>, String> {
        let mut seen = self.literals.iter().filter(|b| b.binds.binds(k) && self.visible().any(|m| self.seen_from(b.module, b.at, m, self.at)));
        match (seen.next(), seen.next()) {
            (b, None) => Ok(b),
            (Some(a), Some(b)) => {
                let what = match k {
                    LitKind::Number(f) => format!("{} literals are", f.word()),
                    LitKind::Suffix(_, x) => format!("the literal suffix {x} is"),
                    LitKind::Str => "string literals are".to_string(),
                };
                let shown = |b: &LitBinding| super::source::shown(b.written.as_str());
                Err(format!("{written}: {what} bound twice here: {} {} and {} {}", a.module, shown(a), b.module, shown(b)))
            }
            (None, Some(_)) => unreachable!(),
        }
    }

    /// Records the `(literal ...)` item read, which binds `binds` and is written `written`.
    pub(crate) fn bind_literals(&mut self, binds: Binds, written: super::source::Written) {
        let item = self.next_item();
        let b = LitBinding { binds, written, module: self.own, at: self.at, item };
        std::sync::Arc::make_mut(&mut self.literals).push(b);
    }

    /// The position the next declaration item of the module read takes among its declaration
    /// items.
    fn next_item(&self) -> usize {
        let own = |m: &Sym| *m == self.own;
        let ops = self.declared.iter().filter(|d| own(&d.module)).map(|d| d.item + 1);
        ops.chain(self.literals.iter().filter(|b| own(&b.module)).map(|b| b.item + 1)).max().unwrap_or(0)
    }

    /// The declarations of `sym` the item read sees, written prefix where `prefix`.
    fn seen_decls(&self, sym: Sym, prefix: bool, at: Place) -> impl Iterator<Item = &Declared> {
        self.declared.iter().filter(move |d| d.sym == sym && (d.fixity.assoc == Assoc::Prefix) == prefix && self.visible().any(|m| self.declares_here(d, m, at)))
    }

    /// The grouping and level of the operator written `w` (`M.SYM`: its module's declaration)
    /// where the item read stands; `None` where no declaration of it is seen there.
    pub(crate) fn fixity_here(&self, w: Sym, prefix: bool) -> Result<Option<Fixity>, String> {
        if let Some((m, sym)) = split_sym(w) {
            if !self.is_loaded(m) && self.own != m {
                return Err(crate::sema::warn::unknown(format!("no module {m}"), &m, self.modules().map(Sym::as_str)));
            }
            return Ok(self.declared.iter().find(|d| d.module == m && d.sym == sym && (d.fixity.assoc == Assoc::Prefix) == prefix).map(|d| d.fixity));
        }
        let mut seen = self.seen_decls(w, prefix, self.at);
        match (seen.next(), seen.next()) {
            (Some(d), None) => Ok(Some(d.fixity)),
            (None, _) => Ok(None),
            (Some(a), Some(b)) => Err(twice(&w, a, b)),
        }
    }

    /// The grouping and level of the operator `n` of the module `m`, as printing writes its
    /// calls: the declaration of its symbol seen here, else its module's.
    pub(crate) fn fixity(&self, m: Sym, n: &str, prefix: bool) -> Option<Fixity> {
        let sym = Sym::find(super::lexer::written_name(n))?;
        self.seen_decls(sym, prefix, (usize::MAX, 0)).next().or_else(|| self.declared.iter().find(|d| d.module == m && d.sym == sym && (d.fixity.assoc == Assoc::Prefix) == prefix)).map(|d| d.fixity)
    }

    /// Records the declaration item read, `fixity` for `syms`; an error where the item read sees
    /// another declaration of one of them.
    pub(crate) fn declare(&mut self, fixity: Fixity, syms: &[Sym]) -> Result<(), String> {
        let prefix = fixity.assoc == Assoc::Prefix;
        let item = self.next_item();
        for &sym in syms {
            let new = Declared { module: self.own, sym, fixity, at: self.at, item };
            if let Some(d) = self.seen_decls(sym, prefix, self.at).next() {
                return Err(twice(&sym, d, &new));
            }
            std::sync::Arc::make_mut(&mut self.declared).push(new);
        }
        Ok(())
    }

    /// Records that the import at the item read opens the module `m`; an error where that
    /// makes two declarations of one operator seen.
    pub(crate) fn open_here(&mut self, m: Sym) -> Result<(), String> {
        let at = self.at;
        for d in self.declared.iter().filter(|d| d.module == m) {
            let prefix = d.fixity.assoc == Assoc::Prefix;
            if let Some(o) = self.seen_decls(d.sym, prefix, at).find(|o| o.module != m) {
                return Err(twice(&d.sym, o, d));
            }
        }
        self.opened_at.push((self.own, m, at));
        Ok(())
    }

    /// The declaration items of the module `m`, in the order of its source.
    pub(crate) fn declarations_of(&self, m: Sym) -> Vec<String> {
        let mut items: Vec<(usize, Fixity, Vec<&str>)> = Vec::new();
        for d in self.declared.iter().filter(|d| d.module == m) {
            match items.iter_mut().find(|(i, ..)| *i == d.item) {
                Some((.., syms)) => syms.push(d.sym.as_str()),
                None => items.push((d.item, d.fixity, vec![d.sym.as_str()])),
            }
        }
        let mut out: Vec<(usize, String)> = items.iter().map(|(i, f, syms)| (*i, f.item(&syms.join(" ")))).collect();
        out.extend(self.literals.iter().filter(|b| b.module == m).map(|b| (b.item, super::source::shown(b.written.as_str()))));
        out.sort_by_key(|(i, _)| *i);
        out.into_iter().map(|(_, w)| w).collect()
    }

    /// Whether the module `m` has been read.
    pub fn is_loaded(&self, m: Sym) -> bool {
        self.loaded.iter().any(|(n, ..)| *n == m)
    }

    /// Whether the module written `m` has been read.
    pub(crate) fn is_loaded_text(&self, m: &str) -> bool {
        self.loaded.iter().any(|(n, ..)| *n == m)
    }

    /// The modules whose `@junction` and `@convert` definitions apply at the sites of `m`:
    /// `m`, those every program opens, and those `m` reads, directly or through others.
    pub(crate) fn read_by(&self, m: Sym) -> Vec<Sym> {
        let mut out: Vec<Sym> = std::iter::once(m).chain(core().iter().copied()).collect();
        let mut i = 0;
        while i < out.len() {
            let by = out[i];
            for &(_, r) in self.reads.iter().filter(|(b, _)| *b == by) {
                if !out.contains(&r) {
                    out.push(r);
                }
            }
            i += 1;
        }
        out
    }

    /// The modules a name written without one is looked up in: its own first, then those it
    /// opened.
    fn visible(&self) -> impl Iterator<Item = Sym> + '_ {
        std::iter::once(self.own).chain(self.opened.iter().copied().filter(move |m| *m != self.own))
    }

    /// Whether the module `m` has the name `n`: a built-in declared there, or a definition.
    pub fn has(&self, m: Sym, n: Sym) -> bool {
        self.defined.get(&n).is_some_and(|ms| ms.contains(&m)) || self.is_loaded(m) && crate::host::builtins::modules_of(n).contains(&m)
    }

    /// Records that the module `m` defines `n`.
    pub(crate) fn define(&mut self, m: Sym, n: Sym) {
        RESOLVED.with(|r| r.borrow_mut().forget(m, n));
        if !self.defined.get(&n).is_some_and(|ms| ms.contains(&m)) {
            std::sync::Arc::make_mut(&mut self.defined).entry(n).or_default().push(m);
        }
    }

    /// Records the alias `a` and its tags, which the module `m` defines.
    pub(crate) fn add_alias(&mut self, m: Sym, a: std::sync::Arc<crate::types::sums::Alias>) {
        std::sync::Arc::make_mut(&mut self.types).entry(a.name).or_default().push(m);
        for (i, t) in a.tags.iter().enumerate() {
            self.define(m, t.name);
            std::sync::Arc::make_mut(&mut self.tags).insert(Full::new(m, t.name), (a.clone(), i));
        }
        std::sync::Arc::make_mut(&mut self.aliases).insert(a.full(), a);
    }

    /// Records the trait `t` and its methods, which the module `m` defines.
    pub(crate) fn add_trait(&mut self, m: Sym, t: std::sync::Arc<crate::types::traits::Trait>) {
        let name = t.name;
        std::sync::Arc::make_mut(&mut self.types).entry(name).or_default().push(m);
        for b in &t.methods {
            let n = b.name;
            self.define(m, n);
            std::sync::Arc::make_mut(&mut self.methods).insert(Full::new(m, n), b.clone());
        }
        std::sync::Arc::make_mut(&mut self.traits).insert(Full::new(t.module, name), t);
    }

    /// Records the implementation `i`.
    pub(crate) fn add_impl(&mut self, i: std::sync::Arc<crate::types::traits::ImplDef>) {
        std::sync::Arc::make_mut(&mut self.impls).push(i);
    }

    /// How the full name of the trait `f` is written here, as `shown_type`.
    pub fn shown_trait(&self, f: Full) -> String {
        let (m, n) = (f.module, f.name);
        let having = self.types.get(&n).map_or(&[][..], Vec::as_slice);
        match self.visible().any(|v| v == m) && self.visible().filter(|v| having.contains(v)).all(|v| v == m) {
            true => n.to_string(),
            false => f.to_string(),
        }
    }

    /// The full name of the alias the written name `w` stands for, as `resolve` for functions.
    pub fn resolve_type(&self, w: Sym) -> Result<Option<Full>, String> {
        let having = |n: Sym| self.types.get(&n).map_or(&[][..], Vec::as_slice);
        let Some((m, n)) = split_sym(w) else {
            let has = having(w);
            let mut found = self.visible().filter(|m| has.contains(m));
            return match (found.next(), found.next()) {
                (None, _) => Ok(None),
                (Some(m), None) => Ok(Some(Full::new(m, w))),
                _ => Err(ambiguous(w, &self.visible().filter(|m| has.contains(m)).map(|m| Full::new(m, w)).collect::<Vec<_>>())),
            };
        };
        if !self.is_loaded(m) && m != self.own {
            return Err(crate::sema::warn::unknown(format!("no module {m}"), &m, self.modules().map(Sym::as_str)));
        }
        Ok(having(n).contains(&m).then_some(Full::new(m, n)))
    }

    /// The full name of the tag the written name `w` stands for, as `resolve` among tags alone.
    pub fn resolve_tag(&self, w: Sym) -> Result<Option<Full>, String> {
        let Some((m, n)) = split_sym(w) else {
            let found: Vec<Full> = self.visible().map(|m| Full::new(m, w)).filter(|f| self.tags.contains_key(f)).collect();
            return match found[..] {
                [] => Ok(None),
                [f] => Ok(Some(f)),
                _ => Err(ambiguous(w, &found)),
            };
        };
        if !self.is_loaded(m) && m != self.own {
            return Err(crate::sema::warn::unknown(format!("no module {m}"), &m, self.modules().map(Sym::as_str)));
        }
        let f = Full::new(m, n);
        Ok(self.tags.contains_key(&f).then_some(f))
    }

    /// The aliases seen here as written with their parameters, `(list a)`, in the order read;
    /// not the `@postfix` one, which is written `X?`.
    pub fn seen_aliases(&self) -> Vec<String> {
        let mut all: Vec<&std::sync::Arc<crate::types::sums::Alias>> = self.aliases.values().filter(|a| self.visible().any(|v| v == a.module) && !crate::types::sums::is_postfix_alias(a.full())).collect();
        all.sort_by_key(|a| a.seq);
        all.iter().map(|a| a.shown()).collect()
    }

    /// How the full name of the alias `f` is written here: short where its module is seen
    /// here and no other module seen here has an alias of its name.
    pub fn shown_type(&self, f: Full) -> String {
        let (m, n) = (f.module, f.name);
        let having = self.types.get(&n).map_or(&[][..], Vec::as_slice);
        match !self.aliases.contains_key(&f) || self.visible().any(|v| v == m) && self.visible().filter(|v| having.contains(v)).all(|v| v == m) {
            true => n.to_string(),
            false => f.to_string(),
        }
    }

    /// The modules seen here that have `n`.
    fn having(&self, n: Sym) -> impl Iterator<Item = Sym> + '_ {
        let defined = self.defined.get(&n).map_or(&[][..], Vec::as_slice);
        let built = crate::host::builtins::modules_of(n);
        let any = !defined.is_empty() || !built.is_empty();
        self.visible().filter(move |m| any && (defined.contains(m) || built.contains(m) && self.is_loaded(*m)))
    }

    /// Whether a module seen here has `n`.
    pub fn sees(&self, n: Sym) -> bool {
        self.having(n).next().is_some()
    }

    /// The full names `n` written without a module stands for here.
    pub fn candidates(&self, n: Sym) -> Vec<Full> {
        self.having(n).map(|m| Full::new(m, n)).collect()
    }

    /// Every module read, by name.
    fn modules(&self) -> impl Iterator<Item = Sym> + '_ {
        self.loaded.iter().map(|(m, ..)| *m)
    }

    /// The names of the module `m`, built in or defined, in the order of their texts.
    fn members(&self, m: Sym) -> Vec<Sym> {
        let mut out: Vec<Sym> = crate::host::builtins::all().iter().filter(|s| m == s.module.as_str() && !s.is_op()).map(|s| s.name).collect();
        out.extend(self.defined.iter().filter(|(_, ms)| ms.contains(&m)).map(|(n, _)| *n));
        out.sort_by(|a, b| a.as_str().cmp(b.as_str()));
        out
    }

    /// The names of every module read, built in or defined, each as it is written here.
    pub(crate) fn written_names(&self) -> Vec<String> {
        self.modules().flat_map(|m| self.members(m).into_iter().map(move |n| self.shown(m, n))).collect()
    }

    /// The full name the written name `w` stands for: `M.n` for a module read that has `n`,
    /// else the one module seen here that has `n`; `None` where none does. An error for an
    /// unknown module, a name its module lacks, or a name in more than one module seen here.
    pub fn resolve(&self, w: Sym) -> Result<Option<Full>, String> {
        let Some((m, n)) = split_sym(w) else {
            let mut found = self.having(w);
            return match (found.next(), found.next()) {
                (None, _) => Ok(None),
                (Some(m), None) => Ok(Some(Full::new(m, w))),
                _ => Err(ambiguous(w, &self.candidates(w))),
            };
        };
        if !self.is_loaded(m) {
            return Err(crate::sema::warn::unknown(format!("no module {m}"), &m, self.modules().map(Sym::as_str)));
        }
        if !self.has(m, n) {
            let members = self.members(m);
            let near = crate::sema::warn::unknown(String::new(), &n, members.iter().map(|s| s.as_str()));
            return Err(match near.strip_prefix("; did you mean ") {
                Some(g) => format!("{m} has no {n}; did you mean {m}.{g}"),
                None => format!("{m} has no {n}"),
            });
        }
        Ok(Some(Full::new(m, n)))
    }

    /// How the full name `M.n` is written here: `n` where `M` is seen here and no other module
    /// seen here has `n`, else in full.
    pub fn shown(&self, m: Sym, n: Sym) -> String {
        let w = super::lexer::written_name(&n);
        match m.is_empty() || self.visible().any(|v| v == m) && self.having(n).all(|c| c == m) {
            true => w.to_string(),
            false => full_text(&m, w),
        }
    }

    /// How the head of a definition of `M.n` is written here: `n` in the module of the text
    /// read, which a definition written without a module defines.
    pub fn shown_defined(&self, m: Sym, n: Sym) -> String {
        let n = super::lexer::written_name(&n);
        if m == self.own || m.is_empty() { n.to_string() } else { full_text(&m, n) }
    }

    /// What a name `n` written without a module that names nothing here may be: a name of a
    /// module read but not opened, or of a module the host registers that the program does
    /// not import.
    pub fn hint(&self, n: &str) -> Option<String> {
        if qualified(n).is_some() {
            return None;
        }
        if let Some(s) = Sym::find(n)
            && let Some(m) = self.modules().find(|m| self.has(*m, s) && !self.visible().any(|v| v == *m))
        {
            return Some(format!("{n} is not opened: write {m}.{n}"));
        }
        let m = crate::host::builtins::modules_of(Sym::find(n)?).iter().find(|m| !self.is_loaded(**m))?;
        Some(format!("{n} is {m}.{n}, which this program does not import: (import \"{m}\")"))
    }
}

/// The error of the name `w` written without a module standing for each of `found`.
fn ambiguous(w: Sym, found: &[Full]) -> String {
    let found: Vec<String> = found.iter().map(Full::to_string).collect();
    let (last, rest) = found.split_last().unwrap();
    format!("{w} is ambiguous: {} and {last} are both visible; write one of them", rest.join(", "))
}

/// The error of two declarations `a` and `b` of the operator `sym` seen in one place.
fn twice(sym: &str, a: &Declared, b: &Declared) -> String {
    let kind = if a.fixity.assoc == Assoc::Prefix { "prefix" } else { "infix" };
    let shown = |d: &Declared| {
        let f = d.fixity.item("");
        format!("{} {}", d.module, f.replace(" )", ")"))
    };
    format!("{sym} is declared {kind} twice here: {} and {}", shown(a), shown(b))
}

/// The module and name of `w` written `M.n`: `M` starts with a letter or `_`, so an operator's
/// symbol that holds a `.` (`+.`) has no module.
#[inline]
pub fn qualified(w: &str) -> Option<(&str, &str)> {
    w.split_once('.').filter(|(m, n)| m.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') && !n.is_empty())
}

/// The module and name of the name `w` written `M.n` (`qualified`).
pub(crate) fn split_sym(w: Sym) -> Option<(Sym, Sym)> {
    thread_local! {
        static SPLIT: std::cell::RefCell<crate::hash::FastMap<Sym, Option<(Sym, Sym)>>> = Default::default();
    }
    if let Some(s) = SPLIT.with_borrow(|t| t.get(&w).copied()) {
        return s;
    }
    let s = qualified(&w).map(|(m, n)| (Sym::of(m), Sym::of(n)));
    SPLIT.with_borrow_mut(|t| t.insert(w, s));
    s
}

/// `m.n` written out, for the declarations whose names are texts.
pub fn full_text(m: &str, n: &str) -> String {
    let mut f = String::with_capacity(m.len() + 1 + n.len());
    f.push_str(m);
    f.push('.');
    f.push_str(n);
    f
}

/// The module and name of the full name `f`; no module for a name without one.
pub fn split(f: &str) -> (&str, &str) {
    qualified(f).unwrap_or(("", f))
}

/// `f` on the modules of the parse under way on this thread, else of the
/// prelude.
pub fn with<R>(f: impl FnOnce(&Space) -> R) -> R {
    if PARSED.with(|p| p.borrow().is_none()) {
        super::source::prelude_names();
    }
    PARSED.with(|p| match p.borrow().as_ref() {
        Some(p) => f(&p.space),
        None => f(&super::source::prelude_names().space),
    })
}

/// `f` on the modules of the parse under way, which it may change.
pub(crate) fn with_mut<R>(f: impl FnOnce(&mut Space) -> R) -> R {
    forget_all();
    PARSED.with(|p| f(&mut p.borrow_mut().get_or_insert_with(Parsed::default).space))
}

/// Sets the place of the item read (`Space::at`).
pub(crate) fn read_at(at: Place) {
    parsed_mut(|p| p.space.at = at);
}

/// Records that the module `m` of the parse under way defines `n`.
pub(crate) fn define(m: Sym, n: Sym) {
    parsed_mut(|p| p.space.define(m, n));
}

/// `f` on the parse under way, a new one where there is none.
pub(crate) fn parsed_mut<R>(f: impl FnOnce(&mut Parsed) -> R) -> R {
    PARSED.with(|p| {
        let mut p = p.borrow_mut();
        if p.is_none() {
            forget_all();
        }
        f(p.get_or_insert_with(Parsed::default))
    })
}

/// What `resolve` found for each name written.
struct Resolved {
    found: FastMap<Sym, Option<Full>>,
}

impl Resolved {
    /// Forgets what a lookup of `n` or `m.n` found.
    fn forget(&mut self, m: Sym, n: Sym) {
        if !self.found.is_empty() {
            self.found.remove(&n);
            if let Some(w) = Sym::find_fmt(format_args!("{}", Full::new(m, n))) {
                self.found.remove(&w);
            }
        }
    }
}

thread_local! {
    /// What `resolve` found since the modules of the parse under way were last replaced or
    /// changed other than by `Space::define`, which forgets its name.
    static RESOLVED: std::cell::RefCell<Resolved> = const { std::cell::RefCell::new(Resolved { found: std::collections::HashMap::with_hasher(rustc_hash::FxBuildHasher) }) };
}

/// Forgets what `resolve` found: the modules of the parse under way are replaced or change.
pub(crate) fn forget_all() {
    RESOLVED.with(|m| m.borrow_mut().found.clear());
}

/// The module of the text being read.
pub fn own() -> Sym {
    with(|s| s.own)
}

thread_local! {
    /// The first error a lookup of a name met in the item read (`checked`).
    static FAILED: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

/// The full name `w` stands for, as `Space::resolve`; an error is kept for `checked`, which
/// ends the item read with it.
pub fn resolve(w: Sym) -> Option<Full> {
    let r = match RESOLVED.with(|m| m.borrow().found.get(&w).copied()) {
        Some(f) => Ok(f),
        None => with(|s| s.resolve(w)).inspect(|f| {
            RESOLVED.with(|m| m.borrow_mut().found.insert(w, *f));
        }),
    };
    let r = r.and_then(|f| match f {
        Some(f) if crate::host::builtins::converts_literals(f) => Err(format!("{} converts literals; a program does not call it", f.name)),
        f => Ok(f),
    });
    match r {
        Ok(f) => f,
        Err(e) => {
            FAILED.with(|f| {
                f.borrow_mut().get_or_insert(e);
            });
            None
        }
    }
}

/// `f`, then the error a lookup of a name met, which takes the place of what `f` gave.
pub fn checked<R>(f: impl FnOnce() -> Result<R, String>) -> Result<R, String> {
    let outer = FAILED.with(|f| f.borrow_mut().take());
    let r = f();
    let failed = FAILED.with(|f| std::mem::replace(&mut *f.borrow_mut(), outer));
    match failed {
        Some(e) => Err(e),
        None => r,
    }
}

/// The full name written as `w` where a definition stands: `M.n` for a name of a module `M`
/// read where `M` has it or is the module of the text read, else `n` in the module of the
/// text read.
pub fn defined(w: Sym) -> Result<Full, String> {
    with(|s| match split_sym(w) {
        None => Ok(Full::new(s.own, w)),
        Some((m, n)) if m == s.own => Ok(Full::new(m, n)),
        Some((m, _)) if !s.is_loaded(m) => Err(crate::sema::warn::unknown(format!("no module {m}"), &m, s.modules().map(Sym::as_str))),
        Some((m, n)) if !s.has(m, n) => Err(format!("{m} has no {n}: a program defines new names only in its own module")),
        Some((m, n)) => Ok(Full::new(m, n)),
    })
}

/// The built-in function of the full name `f`: a declared one, a tag's constructor or a method.
pub(crate) fn builtin_of(f: Full) -> Option<crate::host::builtins::BuiltinRef> {
    crate::host::builtins::index(f).and_then(|_| crate::host::builtins::builtin(f))
        .or_else(|| crate::types::sums::ctor_of(f))
        .or_else(|| with(|s| s.methods.get(&f).cloned()))
}

/// The built-in function `w` names.
pub fn builtin(w: Sym) -> Option<crate::host::builtins::BuiltinRef> {
    builtin_of(resolve(w)?)
}

/// The declaration of the built-in function `w` names.
pub fn get(w: Sym) -> Option<crate::host::builtins::SigOf> {
    let f = resolve(w)?;
    builtin_of(f)?;
    crate::host::builtins::get(f)
}

/// The step a built-in function `w` names called without arguments is.
pub fn step(w: Sym) -> Option<crate::sema::ast::Pipe> {
    let f = resolve(w)?;
    builtin_of(f)?;
    crate::host::builtins::resolve(f)
}

/// How the full name of module `m` and name `n` is written in the parse under way.
pub fn shown(m: Sym, n: Sym) -> String {
    with(|s| s.shown(m, n))
}

/// How the head of a definition of `m.n` is written in the parse under way.
pub fn shown_defined(m: Sym, n: Sym) -> String {
    with(|s| s.shown_defined(m, n))
}

/// Whether `s` is one part of a name: a letter or `_`, then letters, digits and `_`.
pub fn is_part(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// Whether `s` is a name: a part, or two parts joined by `.`.
pub fn is_name(s: &str) -> bool {
    match qualified(s) {
        Some((m, n)) => is_part(m) && is_part(n),
        None => is_part(s),
    }
}
