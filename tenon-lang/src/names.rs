//! Modules and the names in them (`tenon-lang/docs/modules.md`): every function and global
//! variable belongs to a module and has the full name `MODULE.NAME`. A name written without a
//! module is looked up in the module of the text being read and the modules it opened; one
//! found in more than one of them is an error. The modules of the parse under way are in
//! `vars::PARSED` beside its variables, so that a snapshot of the parse holds both.

use super::hash::FastMap;
use super::lexer::NumForm;
use super::vars::{PARSED, Parsed};

/// The module of a program the caller gives as a text, not read from a file.
pub const PROGRAM: &str = "program";

/// The modules every program opens: those the installed libraries open, in their order.
pub fn core() -> &'static [&'static str] {
    super::registry::installed().opened()
}

/// The modules of a parse: the module whose text is read, the modules that text opened, every
/// module read and where from, and which modules define each name that is not built in.
#[derive(Clone, Debug, PartialEq)]
pub struct Space {
    pub own: String,
    pub opened: Vec<String>,
    /// Each module read, the key of its source (a file, or a source the host registers) and
    /// how the import wrote it.
    pub loaded: Vec<(String, String, String)>,
    /// Each import: the module whose text writes it, then the module it reads.
    pub reads: Vec<(String, String)>,
    /// For each name a `def`, `let` or variable defines, the modules it is defined in; shared
    /// by the copies of a parse until one defines more.
    defined: std::sync::Arc<FastMap<String, Vec<String>>>,
    /// For each alias name, the modules that define it.
    types: std::sync::Arc<FastMap<String, Vec<String>>>,
    /// The aliases by full name.
    pub(crate) aliases: std::sync::Arc<FastMap<String, std::sync::Arc<super::sums::Alias>>>,
    /// The tags by full name: the alias and the place of the tag in it.
    pub(crate) tags: std::sync::Arc<FastMap<String, (std::sync::Arc<super::sums::Alias>, usize)>>,
    /// The traits by full name.
    pub(crate) traits: std::sync::Arc<FastMap<String, std::sync::Arc<super::traits::Trait>>>,
    /// The methods of the traits by full name.
    pub(crate) methods: std::sync::Arc<FastMap<String, super::builtins::BuiltinRef>>,
    /// The implementations of every module read, in the order read.
    pub(crate) impls: std::sync::Arc<Vec<std::sync::Arc<super::traits::ImplDef>>>,
    /// Each `(infix ...)` and `(prefix ...)` item read, in the order read.
    pub(crate) declared: std::sync::Arc<Vec<Declared>>,
    /// Each `(literal ...)` item read, in the order read.
    pub(crate) literals: std::sync::Arc<Vec<LitBinding>>,
    /// Each import that opened a module: the module whose text writes it, the module, and the
    /// place of the import item (`at`).
    pub(crate) opened_at: Vec<(String, String, Place)>,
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
    pub(crate) module: String,
    pub(crate) sym: String,
    pub(crate) fixity: Fixity,
    pub(crate) at: Place,
    pub(crate) item: usize,
}

/// A `(literal ...)` item read: what it binds, as written, its module, the place of its item and
/// that item's position among the module's declaration items.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct LitBinding {
    pub(crate) binds: Binds,
    pub(crate) written: String,
    pub(crate) module: String,
    pub(crate) at: Place,
    pub(crate) item: usize,
}

/// The literals a `(literal ...)` item binds: their type, and for a suffix or a string the full
/// name of the function that converts them.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Binds {
    Numbers(NumForm, super::types::Ty),
    Suffix(NumForm, String, String, super::types::Ty),
    Strings(super::types::Ty, String),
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
            (Binds::Suffix(f, s, ..), LitKind::Suffix(g, x)) => *f == g && s == x,
            _ => false,
        }
    }
}

impl Default for Space {
    fn default() -> Space {
        Space {
            own: String::new(),
            opened: Vec::new(),
            loaded: Vec::new(),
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
    fn declares_here(&self, d: &Declared, m: &str, at: Place) -> bool {
        self.seen_from(&d.module, d.at, m, at)
    }

    /// Whether an item of the module `module` at `item_at` is seen in the module `m` where the
    /// item at `at` reads it: one of its own module before that item, another module's where an
    /// import before it opened that module.
    fn seen_from(&self, module: &str, item_at: Place, m: &str, at: Place) -> bool {
        match module == self.own {
            true => item_at < at,
            false => module == m && self.opened_at.iter().filter(|(o, n, _)| *o == self.own && *n == m).all(|(_, _, p)| *p <= at),
        }
    }

    /// The `(literal ...)` items that bind literals of the kind `k` where the item read stands:
    /// the one that does, `None` where none does, an error where two do.
    pub(crate) fn literal_binding(&self, k: LitKind, written: &str) -> Result<Option<&LitBinding>, String> {
        let mut seen = self.literals.iter().filter(|b| b.binds.binds(k) && self.visible().any(|m| self.seen_from(&b.module, b.at, m, self.at)));
        match (seen.next(), seen.next()) {
            (b, None) => Ok(b),
            (Some(a), Some(b)) => {
                let what = match k {
                    LitKind::Number(f) => format!("{} literals are", f.word()),
                    LitKind::Suffix(_, x) => format!("the literal suffix {x} is"),
                    LitKind::Str => "string literals are".to_string(),
                };
                Err(format!("{written}: {what} bound twice here: {} {} and {} {}", a.module, a.written, b.module, b.written))
            }
            (None, Some(_)) => unreachable!(),
        }
    }

    /// Records the `(literal ...)` item read, which binds `binds` and is written `written`.
    pub(crate) fn bind_literals(&mut self, binds: Binds, written: String) {
        let item = self.next_item();
        let b = LitBinding { binds, written, module: self.own.clone(), at: self.at, item };
        std::sync::Arc::make_mut(&mut self.literals).push(b);
    }

    /// The position the next declaration item of the module read takes among its declaration
    /// items.
    fn next_item(&self) -> usize {
        let own = |m: &String| *m == self.own;
        let ops = self.declared.iter().filter(|d| own(&d.module)).map(|d| d.item + 1);
        ops.chain(self.literals.iter().filter(|b| own(&b.module)).map(|b| b.item + 1)).max().unwrap_or(0)
    }

    /// The declarations of `sym` the item read sees, written prefix where `prefix`.
    fn seen_decls<'a>(&'a self, sym: &'a str, prefix: bool, at: Place) -> impl Iterator<Item = &'a Declared> {
        self.declared.iter().filter(move |d| d.sym == sym && (d.fixity.assoc == Assoc::Prefix) == prefix && self.visible().any(|m| self.declares_here(d, m, at)))
    }

    /// The grouping and level of the operator written `w` (`M.SYM`: its module's declaration)
    /// where the item read stands; `None` where no declaration of it is seen there.
    pub(crate) fn fixity_here(&self, w: &str, prefix: bool) -> Result<Option<Fixity>, String> {
        if let Some((m, sym)) = qualified(w) {
            if !self.is_loaded(m) && m != self.own {
                return Err(super::warn::unknown(format!("no module {m}"), m, self.modules()));
            }
            return Ok(self.declared.iter().find(|d| d.module == m && d.sym == sym && (d.fixity.assoc == Assoc::Prefix) == prefix).map(|d| d.fixity));
        }
        let mut seen = self.seen_decls(w, prefix, self.at);
        match (seen.next(), seen.next()) {
            (Some(d), None) => Ok(Some(d.fixity)),
            (None, _) => Ok(None),
            (Some(a), Some(b)) => Err(twice(w, a, b)),
        }
    }

    /// The grouping and level of the operator `n` of the module `m`, as printing writes its
    /// calls: the declaration of its symbol seen here, else its module's.
    pub(crate) fn fixity(&self, m: &str, n: &str, prefix: bool) -> Option<Fixity> {
        let sym = super::lexer::written_name(n);
        self.seen_decls(sym, prefix, (usize::MAX, 0)).next().or_else(|| self.declared.iter().find(|d| d.module == m && d.sym == sym && (d.fixity.assoc == Assoc::Prefix) == prefix)).map(|d| d.fixity)
    }

    /// Records the declaration item read, `fixity` for `syms`; an error where the item read sees
    /// another declaration of one of them.
    pub(crate) fn declare(&mut self, fixity: Fixity, syms: &[String]) -> Result<(), String> {
        let prefix = fixity.assoc == Assoc::Prefix;
        let item = self.next_item();
        for sym in syms {
            let new = Declared { module: self.own.clone(), sym: sym.clone(), fixity, at: self.at, item };
            if let Some(d) = self.seen_decls(sym, prefix, self.at).next() {
                return Err(twice(sym, d, &new));
            }
            std::sync::Arc::make_mut(&mut self.declared).push(new);
        }
        Ok(())
    }

    /// Records that the import at the item read opens the module `m`; an error where that
    /// makes two declarations of one operator seen.
    pub(crate) fn open_here(&mut self, m: &str) -> Result<(), String> {
        let at = self.at;
        for d in self.declared.iter().filter(|d| d.module == m) {
            let prefix = d.fixity.assoc == Assoc::Prefix;
            if let Some(o) = self.seen_decls(&d.sym, prefix, at).find(|o| o.module != m) {
                return Err(twice(&d.sym, o, d));
            }
        }
        self.opened_at.push((self.own.clone(), m.to_string(), at));
        Ok(())
    }

    /// The declaration items of the module `m`, in the order of its source.
    pub(crate) fn declarations_of(&self, m: &str) -> Vec<String> {
        let mut items: Vec<(usize, Fixity, Vec<&str>)> = Vec::new();
        for d in self.declared.iter().filter(|d| d.module == m) {
            match items.iter_mut().find(|(i, ..)| *i == d.item) {
                Some((.., syms)) => syms.push(&d.sym),
                None => items.push((d.item, d.fixity, vec![&d.sym])),
            }
        }
        let mut out: Vec<(usize, String)> = items.iter().map(|(i, f, syms)| (*i, f.item(&syms.join(" ")))).collect();
        out.extend(self.literals.iter().filter(|b| b.module == m).map(|b| (b.item, b.written.clone())));
        out.sort_by_key(|(i, _)| *i);
        out.into_iter().map(|(_, w)| w).collect()
    }

    /// Whether the module `m` has been read.
    pub fn is_loaded(&self, m: &str) -> bool {
        self.loaded.iter().any(|(n, ..)| n == m)
    }

    /// The modules whose `@junction` and `@convert` definitions apply at the sites of `m`:
    /// `m`, those every program opens, and those `m` reads, directly or through others.
    pub(crate) fn read_by<'a>(&'a self, m: &'a str) -> Vec<&'a str> {
        let mut out: Vec<&str> = std::iter::once(m).chain(core().iter().copied()).collect();
        let mut i = 0;
        while i < out.len() {
            let by = out[i];
            for (_, r) in self.reads.iter().filter(|(b, _)| b == by) {
                if !out.contains(&r.as_str()) {
                    out.push(r);
                }
            }
            i += 1;
        }
        out
    }

    /// The modules a name written without one is looked up in: its own first, then those it
    /// opened.
    fn visible(&self) -> impl Iterator<Item = &str> {
        std::iter::once(self.own.as_str()).chain(self.opened.iter().map(String::as_str).filter(move |m| *m != self.own))
    }

    /// Whether the module `m` has the name `n`: a built-in declared there, or a definition.
    pub fn has(&self, m: &str, n: &str) -> bool {
        self.defined.get(n).is_some_and(|ms| ms.iter().any(|x| x == m)) || self.is_loaded(m) && super::builtins::modules_of(n).contains(&m)
    }

    /// Records that the module `m` defines `n`.
    pub(crate) fn define(&mut self, m: &str, n: &str) {
        RESOLVED.with(|r| r.borrow_mut().forget(m, n));
        if !self.defined.get(n).is_some_and(|ms| ms.iter().any(|x| x == m)) {
            std::sync::Arc::make_mut(&mut self.defined).entry(n.to_string()).or_default().push(m.to_string());
        }
    }

    /// Records the alias `a` and its tags, which the module `m` defines.
    pub(crate) fn add_alias(&mut self, m: &str, a: std::sync::Arc<super::sums::Alias>) {
        std::sync::Arc::make_mut(&mut self.types).entry(a.name.clone()).or_default().push(m.to_string());
        for (i, t) in a.tags.iter().enumerate() {
            self.define(m, &t.name);
            std::sync::Arc::make_mut(&mut self.tags).insert(full(m, &t.name), (a.clone(), i));
        }
        std::sync::Arc::make_mut(&mut self.aliases).insert(a.full(), a);
    }

    /// Records the trait `t` and its methods, which the module `m` defines.
    pub(crate) fn add_trait(&mut self, m: &str, t: std::sync::Arc<super::traits::Trait>) {
        std::sync::Arc::make_mut(&mut self.types).entry(t.name.clone()).or_default().push(m.to_string());
        for b in &t.methods {
            self.define(m, b.name);
            std::sync::Arc::make_mut(&mut self.methods).insert(full(m, b.name), b.clone());
        }
        std::sync::Arc::make_mut(&mut self.traits).insert(t.full(), t);
    }

    /// Records the implementation `i`.
    pub(crate) fn add_impl(&mut self, i: std::sync::Arc<super::traits::ImplDef>) {
        std::sync::Arc::make_mut(&mut self.impls).push(i);
    }

    /// How the full name of the trait `f` is written here, as `shown_type`.
    pub fn shown_trait(&self, f: &str) -> String {
        let (m, n) = split(f);
        let having = self.types.get(n).map_or(&[][..], Vec::as_slice);
        match self.visible().any(|v| v == m) && self.visible().filter(|v| having.iter().any(|x| x == v)).all(|v| v == m) {
            true => n.to_string(),
            false => f.to_string(),
        }
    }

    /// The full name of the alias the written name `w` stands for, as `resolve` for functions.
    pub fn resolve_type(&self, w: &str) -> Result<Option<String>, String> {
        let having = |n: &str| self.types.get(n).map_or(&[][..], Vec::as_slice);
        let Some((m, n)) = qualified(w) else {
            let found: Vec<&str> = self.visible().filter(|m| having(w).iter().any(|x| x == m)).collect();
            return match found[..] {
                [] => Ok(None),
                [m] => Ok(Some(full(m, w))),
                _ => {
                    let found: Vec<String> = found.iter().map(|m| full(m, w)).collect();
                    let (last, rest) = found.split_last().unwrap();
                    Err(format!("{w} is ambiguous: {} and {last} are both visible; write one of them", rest.join(", ")))
                }
            };
        };
        if !self.is_loaded(m) && m != self.own {
            return Err(super::warn::unknown(format!("no module {m}"), m, self.modules()));
        }
        Ok(having(n).iter().any(|x| x == m).then(|| w.to_string()))
    }

    /// The full name of the tag the written name `w` stands for, as `resolve` among tags alone.
    pub fn resolve_tag(&self, w: &str) -> Result<Option<String>, String> {
        let Some((m, _)) = qualified(w) else {
            let found: Vec<String> =
                self.visible().map(|m| full(m, w)).filter(|f| self.tags.contains_key(f)).collect();
            return match &found[..] {
                [] => Ok(None),
                [f] => Ok(Some(f.clone())),
                [rest @ .., last] => Err(format!(
                    "{w} is ambiguous: {} and {last} are both visible; write one of them",
                    rest.join(", ")
                )),
            };
        };
        if !self.is_loaded(m) && m != self.own {
            return Err(super::warn::unknown(format!("no module {m}"), m, self.modules()));
        }
        Ok(self.tags.contains_key(w).then(|| w.to_string()))
    }

    /// The aliases seen here as written with their parameters, `(list a)`, in the order read;
    /// not the `@postfix` one, which is written `X?`.
    pub fn seen_aliases(&self) -> Vec<String> {
        let mut all: Vec<&std::sync::Arc<super::sums::Alias>> = self.aliases.values().filter(|a| self.visible().any(|v| v == a.module) && !super::sums::is_postfix(&a.full())).collect();
        all.sort_by_key(|a| a.seq);
        all.iter().map(|a| a.shown()).collect()
    }

    /// How the full name of the alias `f` is written here: short where its module is seen
    /// here and no other module seen here has an alias of its name.
    pub fn shown_type(&self, f: &str) -> String {
        let (m, n) = split(f);
        let having = self.types.get(n).map_or(&[][..], Vec::as_slice);
        match !self.aliases.contains_key(f) || self.visible().any(|v| v == m) && self.visible().filter(|v| having.iter().any(|x| x == v)).all(|v| v == m) {
            true => n.to_string(),
            false => f.to_string(),
        }
    }

    /// The modules seen here that have `n`.
    fn having<'a>(&'a self, n: &'a str) -> impl Iterator<Item = &'a str> {
        let defined = self.defined.get(n).map_or(&[][..], Vec::as_slice);
        let built = super::builtins::modules_of(n);
        let any = !defined.is_empty() || !built.is_empty();
        self.visible().filter(move |m| any && (defined.iter().any(|x| x == m) || built.contains(m) && self.is_loaded(m)))
    }

    /// Whether a module seen here has `n`.
    pub fn sees(&self, n: &str) -> bool {
        self.having(n).next().is_some()
    }

    /// The full names `n` written without a module stands for here.
    pub fn candidates(&self, n: &str) -> Vec<String> {
        self.having(n).map(|m| full(m, n)).collect()
    }

    /// Every module read, by name.
    fn modules(&self) -> impl Iterator<Item = &str> {
        self.loaded.iter().map(|(m, ..)| m.as_str())
    }

    /// The names of the module `m`, built in or defined.
    fn members(&self, m: &str) -> Vec<String> {
        let mut out: Vec<String> = super::builtins::all().iter().filter(|s| s.module == m && !s.is_op()).map(|s| s.name.clone()).collect();
        out.extend(self.defined.iter().filter(|(_, ms)| ms.iter().any(|x| x == m)).map(|(n, _)| n.clone()));
        out.sort();
        out
    }

    /// The names of every module read, built in or defined, each as it is written here.
    pub(crate) fn written_names(&self) -> Vec<String> {
        self.modules().flat_map(|m| self.members(m).into_iter().map(move |n| self.shown(m, &n))).collect()
    }

    /// The full name the written name `w` stands for: `M.n` for a module read that has `n`,
    /// else the one module seen here that has `n`; `None` where none does. An error for an
    /// unknown module, a name its module lacks, or a name in more than one module seen here.
    pub fn resolve(&self, w: &str) -> Result<Option<String>, String> {
        let Some((m, n)) = qualified(w) else {
            let mut found = self.having(w);
            return match (found.next(), found.next()) {
                (None, _) => Ok(None),
                (Some(m), None) => Ok(Some(full(m, w))),
                _ => {
                    let found = self.candidates(w);
                    let (last, rest) = found.split_last().unwrap();
                    Err(format!("{w} is ambiguous: {} and {last} are both visible; write one of them", rest.join(", ")))
                }
            };
        };
        if !self.is_loaded(m) {
            return Err(super::warn::unknown(format!("no module {m}"), m, self.modules()));
        }
        if !self.has(m, n) {
            let members = self.members(m);
            let near = super::warn::unknown(String::new(), n, members.iter().map(String::as_str));
            return Err(match near.strip_prefix("; did you mean ") {
                Some(g) => format!("{m} has no {n}; did you mean {m}.{g}"),
                None => format!("{m} has no {n}"),
            });
        }
        Ok(Some(w.to_string()))
    }

    /// How the full name `M.n` is written here: `n` where `M` is seen here and no other module
    /// seen here has `n`, else in full.
    pub fn shown(&self, m: &str, n: &str) -> String {
        let w = super::lexer::written_name(n);
        match m.is_empty() || self.visible().any(|v| v == m) && self.having(n).all(|c| c == m) {
            true => w.to_string(),
            false => full(m, w),
        }
    }

    /// How the head of a definition of `M.n` is written here: `n` in the module of the text
    /// read, which a definition written without a module defines.
    pub fn shown_defined(&self, m: &str, n: &str) -> String {
        let n = super::lexer::written_name(n);
        if m == self.own || m.is_empty() { n.to_string() } else { full(m, n) }
    }

    /// What a name `n` written without a module that names nothing here may be: a name of a
    /// module read but not opened, or of a module the host registers that the program does
    /// not import.
    pub fn hint(&self, n: &str) -> Option<String> {
        if qualified(n).is_some() {
            return None;
        }
        if let Some(m) = self.modules().find(|m| self.has(m, n) && !self.visible().any(|v| v == *m)) {
            return Some(format!("{n} is not opened: write {m}.{n}"));
        }
        let m = super::builtins::modules_of(n).iter().find(|m| !self.is_loaded(m))?;
        Some(format!("{n} is {m}.{n}, which this program does not import: (import \"{m}\")"))
    }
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

/// `m.n`.
pub fn full(m: &str, n: &str) -> String {
    let mut f = String::with_capacity(m.len() + 1 + n.len());
    f.push_str(m);
    f.push('.');
    f.push_str(n);
    f
}

/// Whether `f` is `m.n`.
pub fn is_full(f: &str, m: &str, n: &str) -> bool {
    f.len() == m.len() + 1 + n.len() && f.starts_with(m) && f[m.len()..].starts_with('.') && f.ends_with(n)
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
pub(crate) fn define(m: &str, n: &str) {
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

/// What `resolve` found for each name written, and the last name it was asked for.
struct Resolved {
    found: FastMap<String, Option<std::rc::Rc<str>>>,
    last: String,
    last_found: Option<Option<std::rc::Rc<str>>>,
}

impl Resolved {
    fn get(&mut self, w: &str) -> Option<Option<std::rc::Rc<str>>> {
        if self.last_found.is_some() && self.last == w {
            return self.last_found.clone();
        }
        let f = self.found.get(w)?.clone();
        self.last.clear();
        self.last.push_str(w);
        self.last_found = Some(f.clone());
        Some(f)
    }

    /// Forgets what a lookup of `n` or `m.n` found.
    fn forget(&mut self, m: &str, n: &str) {
        self.last_found = None;
        if !self.found.is_empty() {
            self.found.remove(n);
            self.found.remove(&full(m, n));
        }
    }
}

thread_local! {
    /// What `resolve` found since the modules of the parse under way were last replaced or
    /// changed other than by `Space::define`, which forgets its name.
    static RESOLVED: std::cell::RefCell<Resolved> = const { std::cell::RefCell::new(Resolved { found: std::collections::HashMap::with_hasher(std::hash::BuildHasherDefault::new()), last: String::new(), last_found: None }) };
}

/// Forgets what `resolve` found: the modules of the parse under way are replaced or change.
pub(crate) fn forget_all() {
    RESOLVED.with(|m| {
        let mut m = m.borrow_mut();
        m.found.clear();
        m.last_found = None;
    });
}

/// The module of the text being read.
pub fn own() -> String {
    with(|s| s.own.clone())
}

thread_local! {
    /// The first error a lookup of a name met in the item read (`checked`).
    static FAILED: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

/// The full name `w` stands for, as `Space::resolve`; an error is kept for `checked`, which
/// ends the item read with it.
pub fn resolve(w: &str) -> Option<std::rc::Rc<str>> {
    let r = match RESOLVED.with(|m| m.borrow_mut().get(w)) {
        Some(f) => Ok(f),
        None => with(|s| s.resolve(w)).map(|f| {
            let f: Option<std::rc::Rc<str>> = f.map(Into::into);
            RESOLVED.with(|m| m.borrow_mut().found.insert(w.to_string(), f.clone()));
            f
        }),
    };
    let r = r.and_then(|f| match f {
        Some(f) if super::builtins::converts_literals(&f) => Err(format!("{} converts literals; a program does not call it", split(&f).1)),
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
pub fn defined(w: &str) -> Result<String, String> {
    with(|s| match qualified(w) {
        None => Ok(full(&s.own, w)),
        Some((m, _)) if m == s.own => Ok(w.to_string()),
        Some((m, _)) if !s.is_loaded(m) => Err(super::warn::unknown(format!("no module {m}"), m, s.modules())),
        Some((m, n)) if !s.has(m, n) => Err(format!("{m} has no {n}: a program defines new names only in its own module")),
        Some(_) => Ok(w.to_string()),
    })
}

/// The built-in function `w` names.
pub fn builtin(w: &str) -> Option<super::builtins::BuiltinRef> {
    super::builtins::builtin(&resolve(w)?)
}

/// The declaration of the built-in function `w` names.
pub fn get(w: &str) -> Option<super::builtins::SigOf> {
    super::builtins::get(&resolve(w)?)
}

/// The step a built-in function `w` names called without arguments is.
pub fn step(w: &str) -> Option<super::ast::Pipe> {
    super::builtins::resolve(&resolve(w)?)
}

/// How the full name of module `m` and name `n` is written in the parse under way.
pub fn shown(m: &str, n: &str) -> String {
    with(|s| s.shown(m, n))
}

/// How the head of a definition of `m.n` is written in the parse under way.
pub fn shown_defined(m: &str, n: &str) -> String {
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
