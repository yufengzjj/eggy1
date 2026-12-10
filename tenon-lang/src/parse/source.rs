//! Reading programs: the caller's source text and the files it imports, their top-level items
//! `(def ...)`, `(import "PATH")`, `NAME = VALUE` and statements, each after the items it uses
//! (`order`).

use crate::sema::ast::{Pipe, Slot};
use crate::sema::defs::{Def, DefKind, Definition, Defs, Named, sig_of};
use crate::hash::FastMap;
use crate::sema::program::Compiled;
use super::lexer::{NO_CRATE, NO_EXTERN, NO_FOREIGN, NO_RUST, Tok, Token, lex};
use crate::sema::elab::{TopNames, parse_assign_on, parse_statement};
use crate::error::Error;
use crate::types::Ty;
use crate::interp::run::{Gives, Top};
use super::names::{PROGRAM, core, split};
use crate::sym::{Full, Sym};
use crate::interp::vars::{PARSED, Parsed, global_slot, parsed_defines, parsing};

/// The text of the source registered as `name` that `(import "name")` reads: one no library
/// opens.
fn importable(name: &str) -> Option<&'static str> {
    let r = crate::host::registry::installed();
    r.source(name).filter(|s| !r.opened().iter().any(|m| *m == s.module)).map(|s| s.text)
}

/// A program being read: the passes and steps its items define, the names `def`
/// define, and what the parse keeps between items.
pub struct Program {
    pub passes: Compiled,
    defs: Defs,
    state: Lets,
}

impl Default for Program {
    fn default() -> Program {
        Program::new()
    }
}

impl Program {
    /// A program with no items yet but those of the prelude, in the module `program`.
    pub fn new() -> Program {
        Program::of_module(Sym::of_static(PROGRAM))
    }

    /// A program with no items yet but those of the prelude, whose own module is `module`.
    pub fn named(module: &str) -> Program {
        Program::of_module(Sym::of(module))
    }

    fn of_module(module: Sym) -> Program {
        let mut passes = prelude_read().0.clone();
        passes.globals.space.own = module;
        std::sync::Arc::make_mut(&mut passes.globals.space.loaded).push((module, String::new(), "the program".into()));
        Program { passes, defs: prelude(), state: Lets::default() }
    }

    /// A program read from the file `path`, in the module its name without `.tn` names.
    pub fn of_file(path: &std::path::Path) -> Result<Program, Error> {
        Ok(Program::of_module(module_of(path).map_err(Error::new)?))
    }

    /// The top-level items of `text` added in order; it imports files relative to the current
    /// directory. The text is kept as given: a `String` moved in, a `&'static str` borrowed.
    pub fn read(&mut self, text: impl Into<Text>) -> Result<(), Error> {
        let text = text.into();
        self.parsing(|p, defs, state| p.apply_source(&text, defs, state, false)).map_err(Error::new)
    }

    fn parsing(&mut self, f: impl FnOnce(&mut Compiled, &mut Defs, &mut Lets) -> Result<(), String>) -> Result<(), String> {
        let Program { passes, defs, state } = self;
        let mut globals = std::mem::take(&mut passes.globals);
        let r = parsing(&mut globals, || f(passes, defs, state));
        passes.globals = globals;
        r
    }

    /// A copy to go back to (`Session`).
    pub(crate) fn snapshot(&self) -> Program {
        Program { passes: self.passes.clone(), defs: self.defs.clone(), state: self.state.clone() }
    }

    /// The local variables and the value of the program's own statements so far.
    pub(crate) fn top(&self) -> &TopNames {
        &self.state.top
    }

    /// The warnings of reading the definitions so far.
    pub(crate) fn notes(&self) -> &[String] {
        &self.state.notes
    }

    /// The program read as if no statement so far gave a value: the next one starts with no
    /// previous output.
    pub(crate) fn forget_previous(&mut self) {
        (self.state.top.value, self.state.top.previous) = (false, None);
    }

    /// The file `path` taken as not imported yet, so that an import of it reads it again.
    pub(crate) fn forget_file(&mut self, path: &std::path::Path) {
        let key = std::fs::canonicalize(path).map_or_else(|_| path.display().to_string(), |f| f.display().to_string());
        self.state.imported.retain(|k| *k != key);
    }

    /// The names `def` defined so far.
    #[cfg(test)]
    pub(crate) fn defs(&self) -> &Defs {
        &self.defs
    }

    /// The program checked (`Compiled::check_uses`), and warnings about parts of it that do
    /// nothing: a `def` of the program's own text never used, and
    /// what `Compiled::warnings_of` finds.
    pub fn finish(self) -> Result<(Compiled, Vec<String>), Error> {
        let Program { mut passes, state: lets, .. } = self;
        passes.shows = Default::default();
        passes.value_ty = Default::default();
        passes.ids.born = crate::host::fun::serial_now();
        let uses = parsing(&mut passes.globals.clone(), || passes.uses());
        let recorded = parsing(&mut passes.globals.clone(), || passes.check_uses(&uses)).map_err(Error::new)?;
        passes.program.iter_mut().filter(|t| t.seq == 0).for_each(|t| t.recorded = recorded.clone());
        let overlaps = || crate::sema::overlap::check(&passes.defs);
        parsing(&mut passes.globals.clone(), overlaps).map_err(Error::new)?;
        parsing(&mut passes.globals.clone(), || crate::types::sums::check_defaults(&passes.defs)).map_err(Error::new)?;
        let used: rustc_hash::FxHashSet<&str> = lets.used.iter().flat_map(|n| [n.as_str(), split(n).1]).collect();
        let unused = lets.defined.iter().filter(|(head, _)| !head.split(' ').next().is_some_and(|h| used.contains(h)));
        let mut notes: Vec<String> = unused
            .map(|(n, k)| match k {
                DefKind::Inline => format!("(def @inline ({n}) ...) is never used: it runs only where a later item calls it"),
                DefKind::Run => format!("(def ({n}) ...) is never used: it runs only where a later item calls it"),
            })
            .collect();
        notes.extend(lets.notes);
        notes.extend(passes.warnings_of(&uses));
        notes.dedup();
        Ok((passes, notes))
    }
}

impl Compiled {
    /// A form of a program: `(def ...)`.
    pub(crate) fn form(&mut self, item: &str, toks: Option<&[Token<'_>]>, defs: &mut Defs, lets: &mut Lets) -> Result<(), String> {
        if item.starts_with("(extern") {
            return Err(NO_EXTERN.into());
        }
        if !item.starts_with("(def") {
            return Err(format!("expected (def ...) or NAME = VALUE: {}", shown(item)));
        }
        let d = crate::sema::defs::definition(item, toks, defs, &mut lets.used, true)?;
        self.define(d, false, defs, lets).map(|_| ())
    }

    /// Puts the function `d` defines in the program: a definition of a name defined before
    /// takes its place, with its signature, unless `declared`, where that is the declaration of
    /// a function of a group read together (`forms`).
    fn define(&mut self, mut d: Definition, declared: bool, defs: &mut Defs, lets: &mut Lets) -> Result<std::sync::Arc<Def>, String> {
        lets.notes.extend(d.notes.iter().cloned());
        let obs = std::mem::take(&mut d.obs);
        let before = d.before.take();
        let head = std::iter::once(super::lexer::written_name(&d.name)).chain(d.params.iter().map(|p| p.name.as_str())).chain(d.last.map(Sym::as_str)).collect::<Vec<_>>().join(" ");
        let owner = (!obs.is_empty() || before.is_some()).then(|| head.clone());
        let inline = d.kind == DefKind::Inline;
        let name = Full::new(d.module, d.name);
        let earlier = match d.role {
            Some(_) => defs.get_role(name),
            None => defs.get_full(name),
        };
        // An @inline one of the library stays as the library's own sites read it.
        let replaced = earlier.and_then(|n| n.def.as_ref()).and_then(|e| e.slot).filter(|i| *i >= self.default_defs || earlier.is_some_and(|n| n.run));
        let earlier = earlier.filter(|n| n.run).and_then(|n| n.def.clone());
        let pipe = std::mem::replace(&mut d.pipe, crate::sema::ast::given_value());
        let body = std::sync::Arc::new(pipe);
        let slot = replaced.or_else(|| lets.reserve(name));
        let def = std::sync::Arc::new(Def::of(&d, body, Some(slot.unwrap_or(self.defs.len()))));
        if let Some(head) = owner {
            let before = before.map(|(w, s)| (w, s, def.sig.clone()));
            lets.owe(crate::types::traits::Owner { what: format!("def ({head})"), wheres: d.wheres.clone(), obs, before });
        }
        if let Some(r) = d.role.as_ref().filter(|_| !d.role_obs.is_empty()) {
            let obs = std::mem::take(&mut d.role_obs);
            let what = format!("def {} ({head})", r.role.attr());
            let wheres = r.wheres.clone();
            lets.owe(crate::types::traits::Owner { what, wheres, obs, before: None });
        }
        if let Some(e) = earlier.as_ref().filter(|_| !declared) {
            let (was, now) = (sig_of(e), sig_of(&def));
            if !was.same_shape(&now) {
                return Err(format!("{} is defined before as {was}; a later definition replaces it only with the same signature, not {now}", d.name));
            }
        }
        match slot {
            Some(i) => self.replace_def(i, def.clone()),
            None => self.push_def(def.clone()),
        }
        let last = if inline { d.last } else { None };
        defs.insert(name, Named::of(d.kind == DefKind::Run, d.params, def.clone(), last));
        // A @junction or @convert def is not called by name.
        if lets.importing.is_empty() && (declared || earlier.is_none()) && d.role.is_none() {
            lets.defined.push((head, d.kind));
        }
        Ok(def)
    }

    /// The functions of the `def` items `group` (of `items`, lexed as `lexed`), which call each
    /// other: the functions that are not `@inline` are declared first with the types their
    /// heads write (`defs::declared`), so that the bodies read call them; then the `@inline`
    /// ones are read in order, then the other bodies are read and checked together
    /// (`flow::check_defs`), which picks how what depends on the types left open is read; then
    /// the bodies call the functions as defined (`defs::Settled`). An error gives the item it
    /// is for.
    fn forms(&mut self, group: &[usize], items: &[(usize, &str)], lexed: &[Lexed<'_>], text_at: usize, defs: &mut Defs, lets: &mut Lets) -> Result<(), (usize, String)> {
        let toks = |k: usize| lexed[k].as_deref().map_err(|e| (k, e.clone()));
        let (mut read, mut inline) = (Vec::with_capacity(group.len()), Vec::new());
        for &k in group {
            let item = super::reader::definition(toks(k)?, items[k].1).map_err(|e| (k, e))?;
            let name = crate::sema::defs::role_defined(item.head.name, item.head.role.is_some(), defs);
            let name = name.map_err(|e| (k, e))?;
            if item.head.kind == DefKind::Inline {
                inline.push((k, name, item.head.role.is_some()));
                continue;
            }
            read.push((k, item, name));
        }
        let mut slots = Vec::with_capacity(read.len());
        for (_, item, name) in &read {
            let slot = defs.get_full(*name).and_then(|n| n.def.as_ref()).and_then(|d| d.slot).or_else(|| lets.reserve(*name)).unwrap_or(self.defs.len());
            let def = std::sync::Arc::new(crate::sema::defs::declared(item, slot));
            match slot == self.defs.len() {
                true => self.push_def(def.clone()),
                false => self.replace_def(slot, def.clone()),
            }
            defs.insert(*name, Named::of(true, def.params.clone(), def, None));
            slots.push(slot);
        }
        for (k, ..) in &inline {
            super::names::read_at((text_at, *k));
            self.item(items[*k].1, lexed[*k].as_deref().ok(), defs, lets).map_err(|e| (*k, e))?;
        }
        let mut used = Vec::new();
        let mut reads = Vec::with_capacity(read.len());
        for (k, item, _) in &read {
            super::names::read_at((text_at, *k));
            reads.push(super::names::checked(|| crate::sema::defs::read(item, toks(*k).expect("lexed before"), items[*k].1, defs, false)).map_err(|e| (*k, e))?);
        }
        let checks: Vec<_> = reads.iter().map(|r| r.check()).collect();
        let check = || super::names::checked(|| crate::sema::flow::check_defs(&checks));
        let types = crate::sema::select::scope(defs.roles(), check).map_err(|e| (read[0].0, e))?;
        drop(checks);
        let mut definitions = Vec::with_capacity(reads.len());
        for ((k, ..), (r, t)) in read.iter().zip(reads.into_iter().zip(types)) {
            definitions.push(r.finish(t, &mut used).map_err(|e| (*k, e))?);
        }
        let real: Vec<_> = definitions.iter().zip(&slots).map(|(d, slot)| std::sync::Arc::new(Def::of(d, std::sync::Arc::new(crate::sema::ast::given_value()), Some(*slot)))).collect();
        let mut inlines = Vec::with_capacity(inline.len());
        for (k, name, role) in &inline {
            let named = match role {
                true => defs.get_role(*name),
                false => defs.get_full(*name),
            };
            let named = named.expect("an @inline function read");
            let d = named.def.clone().expect("its function");
            let settled = crate::sema::defs::Settled { real: &real, inline: &[] };
            let def = std::sync::Arc::new(d.settled(&settled).map_err(|e| (*k, e))?);
            if let Some(i) = def.slot {
                self.replace_def(i, def.clone());
            }
            let last = named.last;
            defs.insert(*name, Named::of(false, def.params.clone(), def.clone(), last));
            inlines.push(def);
        }
        let settled = crate::sema::defs::Settled { real: &real, inline: &inlines };
        for ((k, ..), d) in read.iter().zip(definitions) {
            let d = d.settled(&settled).map_err(|e| (*k, e))?;
            self.define(d, true, defs, lets).map_err(|e| (*k, e))?;
        }
        lets.used.extend(used);
        Ok(())
    }

    /// The items of a program's text (`items_of`) applied in the order `order` gives: each
    /// after the items it uses. `lines` puts the line number before an error. An error is the
    /// first an item meets; the items after it that do not use a failed one are read all the
    /// same, their errors aside, and the constraints settled as far as they hold, so that the
    /// signatures it writes have theirs (`types::settled_text`).
    pub(crate) fn apply_source(&mut self, text: &Text, defs: &mut Defs, lets: &mut Lets, lines: bool) -> Result<(), String> {
        crate::types::deferring(|| {
            let outer = (std::mem::take(&mut lets.owners), std::mem::take(&mut lets.impls));
            let r = self.apply_items(text, defs, lets, lines);
            let (owners, impls) = (std::mem::replace(&mut lets.owners, outer.0), std::mem::replace(&mut lets.impls, outer.1));
            let r = match r {
                Ok(()) => super::names::checked(|| crate::types::traits::solve(&owners, &impls)),
                Err(e) => {
                    let _ = super::names::checked(|| crate::types::traits::settle(&owners, &impls));
                    Err(e)
                }
            };
            for o in &owners {
                o.wheres.set_pending(false);
            }
            r.map_err(crate::types::settled_text)
        })
    }

    fn apply_items(&mut self, text: &Text, defs: &mut Defs, lets: &mut Lets, lines: bool) -> Result<(), String> {
        let _reading = Reading::of(text);
        let registered = lets.registered();
        let split;
        let source = registered.then(|| crate::host::registry::items_of_source(text)).flatten();
        let items = match source {
            Some(l) => &l.items[..],
            None => {
                split = items_of(text)?;
                &split[..]
            }
        };
        let own = super::names::own();
        let lexed: Vec<Lexed<'_>> = items
            .iter()
            .map(|&(line, s)| match registered {
                true if declared_only(s) => Ok(std::borrow::Cow::Borrowed(&[][..])),
                true if let Some(t) = head(s).filter(|h| *h == "impl").and_then(|_| crate::host::registry::impl_tokens(&own, line, s)) => Ok(std::borrow::Cow::Borrowed(t)),
                _ if let Some(t) = source.and_then(|l| l.at(s.as_ptr() as usize - text.as_ptr() as usize)) => Ok(std::borrow::Cow::Borrowed(t)),
                _ => lex(s).map(std::borrow::Cow::Owned),
            })
            .collect();
        let at = |k: usize, e: String| if lines { format!("line {}: {e}", items[k].0) } else { e };
        let (text_at, outer_at) = super::names::parsed_mut(|p| {
            p.space.next_text += 1;
            (p.space.next_text - 1, p.space.at)
        });
        let r = self.apply_ordered(items, &lexed, text_at, defs, lets).map_err(|(k, e)| at(k, e));
        super::names::parsed_mut(|p| p.space.at = outer_at);
        r
    }

    fn apply_ordered(&mut self, items: &[(usize, &str)], lexed: &[Lexed<'_>], text_at: usize, defs: &mut Defs, lets: &mut Lets) -> Result<(), (usize, String)> {
        let (groups, together, new, deps) = order(items, lexed, defs)?;
        // After the imports the text starts with, which may be libraries (`import`).
        let mut new = Some(new);
        let mut first = None;
        let mut failed: Vec<bool> = Vec::new();
        for (g, together) in together.into_iter().enumerate() {
            let group = groups.get(g);
            // After an error, an item that uses one that failed is not read.
            if first.is_some() && group.iter().any(|k| deps.get(*k).iter().any(|j| failed[*j])) {
                group.iter().for_each(|k| failed[*k] = true);
                continue;
            }
            if !(group.len() == 1 && items[group[0]].1.starts_with("(import"))
                && let Some(new) = new.take()
            {
                for f in new {
                    lets.reserved.push((f, self.defs.len()));
                    self.push_def(std::sync::Arc::new(Def::placeholder(f.name, f.module)));
                }
            }
            let r = match together {
                false => {
                    let k = group[0];
                    super::names::read_at((text_at, k));
                    self.item(items[k].1, lexed[k].as_deref().ok(), defs, lets).map_err(|e| (k, e))
                }
                true => self.forms(group, items, lexed, text_at, defs, lets),
            };
            if let Err(e) = r {
                failed.resize(items.len(), false);
                group.iter().for_each(|k| failed[*k] = true);
                first.get_or_insert(e);
            }
        }
        first.map_or(Ok(()), Err)
    }

    /// One top-level item; an error a lookup of a name met ends it (`names::checked`).
    fn item(&mut self, item: &str, toks: Option<&[Token<'_>]>, defs: &mut Defs, lets: &mut Lets) -> Result<(), String> {
        super::names::checked(|| self.item_read(item, toks, defs, lets))
    }

    fn item_read(&mut self, item: &str, toks: Option<&[Token<'_>]>, defs: &mut Defs, lets: &mut Lets) -> Result<(), String> {
        match head(item) {
            Some("import") => return self.import_item(item, defs, lets),
            _ if lets.registered() && declared_only(item) => return Ok(()),
            Some("foreign") => return Err(NO_FOREIGN.into()),
            Some("rust") => return Err(NO_RUST.into()),
            Some("crate") => return Err(NO_CRATE.into()),
            Some("def" | "extern") => return self.form(item, toks, defs, lets),
            Some("type") => {
                let derived = crate::types::sums::item(item, toks, defs, lets.registered())?;
                lets.impls.extend(derived);
                return Ok(());
            }
            Some("trait") => return crate::types::traits::trait_item(item, toks, defs, lets.registered()),
            Some("infix" | "prefix") => {
                let lexed;
                let toks = match toks {
                    Some(t) => t,
                    None => {
                        lexed = lex(item)?;
                        &lexed
                    }
                };
                let (fixity, syms) = super::reader::fixity_item(toks)?;
                return super::names::with_mut(|s| s.declare(fixity, &syms));
            }
            Some("literal") => {
                let lexed;
                let toks = match toks {
                    Some(t) => t,
                    None => {
                        lexed = lex(item)?;
                        &lexed
                    }
                };
                let item = super::reader::literal_item(toks, item)?;
                let binds = literal_binds(&item)?;
                super::names::with_mut(|s| s.bind_literals(binds, item.written));
                return Ok(());
            }
            Some("impl") => return self.impl_item(item, toks, defs, lets),
            _ => {}
        }
        let Some((name, val)) = top_assignment(item) else { return self.statement(item, toks, defs, lets) };
        let name = Sym::of(name);
        let f = super::names::defined(name).map_err(|e| format!("{}: {e}", shown(item)))?;
        // A name another module seen here has is defined anew in this one, not assigned there.
        let elsewhere = super::names::qualified(&name).is_some() || super::names::with(|s| s.sees(name));
        if !(parsed_defines(f) || elsewhere) {
            let lexed;
            let toks = match toks {
                Some(t) => t,
                None => {
                    lexed = lex(item)?;
                    &lexed
                }
            };
            // `NAME = A |> B` with a new name is a statement that binds a local variable.
            if super::reader::statement(toks, item).is_ok_and(|p| p.stages.len() > 1) {
                return self.statement(item, Some(toks), defs, lets);
            }
        }
        if lets.top.has_value(name) && super::names::qualified(&name).is_none() {
            return Err(format!("{}: {name} is a local variable of the statements before; NAME = VALUE defines a global variable", shown(item)));
        }
        self.assign_top(f, item, val, defs, lets).map_err(|e| format!("{}: {e}", shown(item)))
    }

    /// `(impl ...)`: the implementation, its methods' definitions held in the program.
    fn impl_item(&mut self, item: &str, toks: Option<&[Token<'_>]>, defs: &Defs, lets: &mut Lets) -> Result<(), String> {
        let r = crate::types::traits::impl_item(item, toks, defs, self.defs.len(), lets.registered(), &mut lets.used)?;
        for (d, o) in r.defs {
            self.push_def(d);
            lets.owe(o);
        }
        lets.impls.push(r.imp);
        Ok(())
    }

    /// A statement: its steps join the program's.
    fn statement(&mut self, item: &str, toks: Option<&[Token<'_>]>, defs: &Defs, lets: &mut Lets) -> Result<(), String> {
        let tops = parse_statement(item, toks, defs, &mut lets.top, &mut lets.used)?;
        self.program.extend(tops.into_iter().enumerate().map(|(k, t)| Top { joins: k > 0, ..t }));
        Ok(())
    }

    /// `(import "PATH")`, or `(import @qualified "PATH")`.
    fn import_item(&mut self, item: &str, defs: &mut Defs, lets: &mut Lets) -> Result<(), String> {
        let toks: Vec<Tok> = lex(item)?.into_iter().map(|t| t.tok).collect();
        match toks.as_slice() {
            [Tok::Open, Tok::Name(_), Tok::Str(path), Tok::Close] => self.import(&super::lexer::string_text(path), false, defs, lets),
            [Tok::Open, Tok::Name(_), Tok::At, Tok::Name(q), Tok::Str(path), Tok::Close] if *q == "qualified" => self.import(&super::lexer::string_text(path), true, defs, lets),
            [Tok::Open, Tok::Name(_), Tok::At, Tok::Name(q), ..] => Err(format!("unknown attribute @{q} of import; known: @qualified")),
            _ => Err(format!("expected (import \"PATH\") or (import @qualified \"PATH\"): {}", shown(item))),
        }
    }

    /// The items of the file `path` (relative to the directory of the file importing it, or
    /// of the current one), else of the source the host registers by that name, read as the
    /// module that file or source names, which the text importing it opens unless `qualified`;
    /// nothing is read again when this program imported it before. An import at the start of
    /// a program is its library: what it gives is kept per file and text, which later programs
    /// start from.
    pub(crate) fn import(&mut self, path: &str, qualified: bool, defs: &mut Defs, lets: &mut Lets) -> Result<(), String> {
        let dir = lets.importing.last().and_then(|i| i.dir.clone());
        let file = dir.map_or_else(|| std::path::PathBuf::from(path), |d| d.join(path));
        let (key, text, dir, module, registered) = if file.is_file() {
            let canonical = std::fs::canonicalize(&file).ok();
            let key = canonical.as_ref().map_or_else(|| file.display().to_string(), |f| f.display().to_string());
            let dir = file.parent().map(std::path::Path::to_path_buf);
            match canonical.as_deref().and_then(|f| crate::host::registry::installed().source_of_file(f)) {
                Some(s) => (key, Text::from(s.text), dir, Sym::of_static(s.module), true),
                None => {
                    let text = std::fs::read_to_string(&file).map_err(|e| format!("import \"{path}\": {e}"))?;
                    if library_source(&text) {
                        return Err(format!("import \"{path}\": it declares a Rust library ((crate ...) or (rust ...)); only a program compiled by tenonc build, or run by the tenon tenonc tenon builds with it, imports it"));
                    }
                    (key, Text::from(text), dir, module_of(&file)?, false)
                }
            }
        } else if let Some(text) = importable(path) {
            (path.to_string(), Text::from(text), None, Sym::of(path), true)
        } else {
            return Err(format!("import \"{path}\": no file {} and no source named {path}", file.display()));
        };
        if let Some(i) = lets.importing.iter().position(|i| i.key == key) {
            let cycle: Vec<&str> = lets.importing[i..].iter().map(|i| i.key.as_str()).chain([key.as_str()]).collect();
            return Err(format!("import cycle: {}", cycle.join(" -> ")));
        }
        if let Some(other) = super::names::with(|s| s.loaded.iter().find(|(m, k, _)| *m == module && *k != key).map(|(_, _, w)| w.clone())) {
            return Err(format!("module {module} is read from {other} and from {path}"));
        }
        super::names::with_mut(|s| {
            let edge = (s.own, module);
            if !s.reads.contains(&edge) {
                s.reads.push(edge);
            }
        });
        let open = |s: &mut super::names::Space| {
            let opens = !qualified && !s.opened.contains(&module);
            if opens {
                s.open_here(module)?;
                s.opened.push(module);
            }
            Ok::<bool, String>(opens)
        };
        let own_text = lets.importing.is_empty();
        let record = |p: &mut Compiled, steps: usize, defs_from: usize| {
            if own_text {
                let defs = p.defs[defs_from..].to_vec();
                p.imports.push(crate::sema::program::Import { path: path.to_string(), qualified, steps: steps..p.program.len(), defs_from, defs });
            }
        };
        if lets.imported.contains(&key) {
            if super::names::with_mut(open)? {
                record(self, self.program.len(), self.defs.len());
            }
            return Ok(());
        }
        let own = super::names::own();
        let (pre, pre_defs) = prelude_read();
        let library = lets.importing.is_empty() && self.program.len() == pre.program.len() && self.defs.len() == pre.defs.len() && defs.len() == pre_defs.len() && PARSED.with(|g| g.borrow().as_ref().is_none_or(|g| g.vars.len() == pre.globals.vars.len()));
        let cached = (key.clone(), text.clone(), own, qualified);
        if library {
            let mut all = LIBRARIES.lock().unwrap_or_else(|e| e.into_inner());
            if let Some(i) = all.iter().position(|l| l.0 == cached) {
                let l = all.remove(i);
                all.push(l);
                let l = all.last().expect("the library just kept");
                (*self, *defs) = (l.1.clone(), l.2.clone());
                lets.imported.extend(l.3.iter().cloned());
                lets.used.extend(l.4.iter().cloned());
                super::names::forget_all();
                let (at, next_text) = super::names::with(|s| (s.at, s.next_text));
                PARSED.with(|g| *g.borrow_mut() = Some(l.5.clone()));
                super::names::parsed_mut(|p| (p.space.at, p.space.next_text) = (at, next_text.max(p.space.next_text)));
                return Ok(());
            }
        }
        lets.imported.push(key.clone());
        let outer = super::names::with_mut(|s| {
            std::sync::Arc::make_mut(&mut s.loaded).push((module, key.clone(), path.to_string()));
            let opened = core().to_vec();
            (std::mem::replace(&mut s.own, module), std::mem::replace(&mut s.opened, opened))
        });
        lets.importing.push(Importing { key: key.clone(), dir, library, registered });
        self.seqs.push(module);
        let outer_top = std::mem::replace(&mut lets.top, TopNames::start(self.seqs.len()));
        let (steps, defs_from, seq) = (self.program.len(), self.defs.len(), self.seqs.len());
        let r = self.apply_source(&text, defs, lets, true).and_then(|_| self.check_module(seq, defs)).map_err(|e| format!("{path}: {e}"));
        lets.top = outer_top;
        lets.importing.pop();
        super::names::with_mut(|s| (s.own, s.opened) = outer);
        r?;
        super::names::with_mut(open)?;
        if library {
            let globals = PARSED.with(|g| g.borrow().clone().unwrap_or_default());
            self.defaults = self.program.len();
            self.default_defs = self.defs.len();
            self.default_globals = globals.vars.len();
            let mut all = LIBRARIES.lock().unwrap_or_else(|e| e.into_inner());
            if all.len() == LIBRARIES_KEPT {
                all.remove(0);
            }
            all.push((cached, self.clone(), defs.clone(), lets.imported.clone(), lets.used.clone(), globals));
        } else {
            record(self, steps, defs_from);
        }
        Ok(())
    }

    /// `def` as the next of `defs`, listed after the steps read so far.
    fn push_def(&mut self, def: std::sync::Arc<Def>) {
        self.defs.push(def);
        self.def_at.push(self.program.len());
    }

    /// `def` in the place `i` of `defs`; one of the library or prelude the program starts
    /// with, whose nodes other programs share, makes those nodes other functions here.
    fn replace_def(&mut self, i: usize, def: std::sync::Arc<Def>) {
        if i < self.default_defs {
            self.ids.redefines = true;
        }
        self.defs[i] = def;
    }

    /// `t`, a whole top-level item `NAME = VALUE`, in the program: where an earlier one defines
    /// the name, in its place (it must hold the same kind of value) and kept here only as
    /// written, else here.
    fn place(&mut self, t: Top) -> Result<(), String> {
        let slot = t.defined_slot().expect("a definition");
        let same = |e: &Top| match (e.defined_slot(), slot) {
            (Some(Slot::Global(i)), Slot::Global(j)) => i == j,
            (Some(Slot::Local(m, _)), Slot::Local(n, _)) => m == n && e.seq == t.seq,
            (Some(Slot::Global(i)), Slot::Local(n, _)) | (Some(Slot::Local(n, _)), Slot::Global(i)) => *n == crate::interp::vars::var(*i).name && e.seq == t.seq,
            _ => false,
        };
        let Some(k) = self.program.iter().position(|e| e.run && same(e)) else {
            self.program.push(t);
            return Ok(());
        };
        let ((name, now), (_, was)) = (t.defined().unwrap(), self.program[k].defined().unwrap());
        if was != now {
            return Err(crate::sema::elab::replaced_kind(name, &was, &now));
        }
        self.program[k] = t.clone();
        self.program.push(Top { run: false, ..t });
        Ok(())
    }

    /// `name = val` as the top-level item `item`, `name` a full name: the definition of the variable
    /// `name`, in place of an earlier one (`place`), the names it uses added to `lets.used`.
    pub(crate) fn assign_top(&mut self, name: Full, item: &str, val: &str, defs: &Defs, lets: &mut Lets) -> Result<(), String> {
        let (default, top, used) = (lets.in_library(), &lets.top, &mut lets.used);
        let new = !parsed_defines(name);
        if new {
            let short = name.name;
            if defs.get_full(name).is_some_and(|d| d.run && d.params.is_empty()) {
                return Err(format!("{short} is a function: a source file defines it as (def ({short} ...) ...)"));
            }
            if crate::sema::defs::RESERVED.contains(&short.as_str()) || defs.get_full(name).is_some() || crate::host::builtins::get(name).is_some() {
                return Err(format!("{short} names a function or a definition, not a variable"));
            }
            global_slot(name);
        }
        if new && !default {
            self.defines.push(self.program.len());
        }
        let pipe = parse_assign_on(Sym::of_fmt(format_args!("{name}")), val, defs, top, used)?.placed(crate::sema::ast::At::of(written(item)));
        let Pipe::Bind(Slot::Global(i), e, _) = &pipe else { unreachable!("a definition of a global variable") };
        let previous = top.previous.as_ref().unwrap_or(&crate::types::NOTHING);
        let module = (top.seq != 0).then(super::names::own);
        let check = || crate::sema::flow::defined_type(&top.types, previous, &pipe, module);
        if let Some(t) = crate::sema::select::scope(defs.roles(), check)? {
            if t.has_vars() || !t.is_value() && !matches!(t, Ty::Tuple(_)) {
                return Err(format!("{} gives {t}: a variable holds a value of one type, which its definition decides", crate::sema::ast::stage(e)));
            }
            let (module, short) = (name.module, name.name);
            if let Some(f) = top.fn_type(short).filter(|_| module == super::names::own()) {
                let was = crate::sema::ast::Holds::Fn(f.clone(), Default::default()).what();
                return Err(crate::sema::elab::replaced_kind(&short, &was, &t.to_string()));
            }
            crate::interp::vars::set_type(*i, t);
        }
        self.place(Top { pipe: std::sync::Arc::new(pipe), gives: Gives::Nothing, defines: true, run: true, seq: top.seq, joins: false, recorded: Default::default() })
    }
}

/// What each library a program started with gave (`Compiled::import`): the file and its
/// text, the passes, names, imports, names used and globals.
type Library = ((String, Text, Sym, bool), Compiled, Defs, Vec<String>, Vec<Sym>, Parsed);
/// The ones used last, the last last.
static LIBRARIES: std::sync::Mutex<Vec<Library>> = std::sync::Mutex::new(Vec::new());
pub(crate) const LIBRARIES_KEPT: usize = 8;

#[cfg(test)]
pub(crate) fn libraries_kept() -> usize {
    LIBRARIES.lock().unwrap_or_else(|e| e.into_inner()).len()
}

/// What the prelude (the sources of the modules the installed libraries open, in their order)
/// defines, which every program starts with: its variables, and the names of its functions.
static PRELUDE: std::sync::LazyLock<Result<(Compiled, Defs), String>> = std::sync::LazyLock::new(|| {
    let (mut passes, mut defs, mut lets) = (Compiled::default(), Defs::default(), Lets::default());
    let mut globals = Parsed::default();
    globals.space.opened = core().to_vec();
    let loaded = core().iter().map(|m| (*m, m.to_string(), m.to_string()));
    globals.space.loaded = std::sync::Arc::new(loaded.collect());
    let r = crate::host::registry::installed();
    let opened = r.sources().iter().filter(|s| r.opened().iter().any(|m| *m == s.module));
    parsing(&mut globals, || {
        for (m, text) in opened.map(|s| (s.module, s.text)) {
            super::names::with_mut(|s| s.own = Sym::of_static(m));
            lets.importing.push(Importing { key: m.to_string(), dir: None, library: true, registered: true });
            passes.seqs.push(Sym::of_static(m));
            lets.top = TopNames::start(passes.seqs.len());
            let seq = passes.seqs.len();
            let r = passes.apply_source(&Text::from(text), &mut defs, &mut lets, true).and_then(|_| passes.check_module(seq, &defs));
            r.map_err(|e| format!("the source of {m}: {e}"))?;
            lets.importing.pop();
        }
        Ok::<_, String>(())
    })?;
    globals.space.own = super::names::none();
    let mut p = Compiled { defaults: passes.program.len(), ..Compiled::default() };
    (p.default_globals, p.default_defs) = (globals.vars.len(), passes.defs.len());
    (p.program, p.globals, p.defs, p.def_at, p.seqs) = (passes.program, globals, passes.defs, passes.def_at, passes.seqs);
    Ok((p, defs))
});

/// The prelude, or the error of reading the sources the installed libraries open.
pub(crate) fn read_prelude() -> Result<(), String> {
    PRELUDE.as_ref().map(|_| ()).map_err(String::clone)
}

fn prelude_read() -> &'static (Compiled, Defs) {
    PRELUDE.as_ref().expect("install reads the prelude")
}

/// The module a file `path` is read as: its name without `.tn`.
fn module_of(path: &std::path::Path) -> Result<Sym, String> {
    let name = path.file_name().map_or(std::borrow::Cow::Borrowed(""), |n| n.to_string_lossy());
    let module = name.strip_suffix(".tn").unwrap_or(&name);
    match super::names::is_part(module) {
        true => Ok(Sym::of(module)),
        false => Err(format!("the module name of \"{name}\" is {module}, not a name: rename the file")),
    }
}

/// The items of a program's text and the lines they start at: forms `(def ...)` and
/// `(import "PATH")`, `NAME = VALUE` items and statements, each ending at the end of a line
/// outside parentheses that does not end in `|>` and is not followed by a line that starts with
/// `|>`; `#` starts a comment to the end of the line. Each is the part of `text` from its first
/// code to its last, comments between kept (`shown` writes it without them).
pub(crate) fn items_of(text: &str) -> Result<Vec<(usize, &str)>, String> {
    let (mut open, mut depth, mut start, mut from, mut to) = (false, 0i32, 0, 0, 0);
    let mut items: Vec<(usize, &str)> = Vec::new();
    let at = |l: &str| l.as_ptr() as usize - text.as_ptr() as usize;
    let codes = super::lexer::line_codes(text);
    // The code of the next line with any, which continues an item when it starts with `|>`.
    let next_code = |n: usize| codes[n + 1..].iter().map(|c| c.0.trim()).find(|c| !c.is_empty());
    for (n, &(code, d)) in codes.iter().enumerate() {
        let code = code.trim_end();
        if depth == 0 && code.trim().is_empty() && !open {
            continue;
        }
        if !open {
            (open, start, from) = (true, n + 1, at(code.trim_start()));
        }
        depth += d;
        to = at(code) + code.len();
        if depth > 0 || code.ends_with("|>") || next_code(n).is_some_and(|c| c.starts_with("|>")) {
            continue;
        }
        items.push((start, &text[from..to]));
        (open, depth) = (false, 0);
    }
    if open {
        lex(&text[from..to])?;
        return Err(format!("line {start}: unclosed form: {}", shown(&text[from..to])));
    }
    Ok(items)
}

/// The items of a source text and their tokens, lexed once (`items_lexed`).
#[derive(Default)]
pub(crate) struct LexedItems<'s> {
    /// What `items_of` gives.
    pub(crate) items: Vec<(usize, &'s str)>,
    /// The tokens of every item, each at its place in its item's text.
    toks: Vec<Token<'s>>,
    /// For each item, the place of its text in the source and of its tokens in `toks`.
    spans: Vec<(usize, std::ops::Range<u32>)>,
}

impl<'s> LexedItems<'s> {
    /// The items `items`, without tokens.
    pub(crate) fn unlexed(items: Vec<(usize, &'s str)>) -> LexedItems<'s> {
        LexedItems { items, toks: Vec::new(), spans: Vec::new() }
    }

    /// The tokens of the item whose text starts at `at` in the source.
    pub(crate) fn at(&self, at: usize) -> Option<&[Token<'s>]> {
        let k = self.spans.binary_search_by_key(&at, |s| s.0).ok()?;
        let r = &self.spans[k].1;
        Some(&self.toks[r.start as usize..r.end as usize])
    }
}

/// `items_of(text)` and the tokens of each item, as `lex` gives them, from one lexing of the
/// whole text; `None` where it does not lex or an item is unclosed.
pub(crate) fn items_lexed(text: &str) -> Option<LexedItems<'_>> {
    let mut toks = lex(text).ok()?;
    let b = text.as_bytes();
    let mut out = LexedItems { items: Vec::new(), toks: Vec::new(), spans: Vec::new() };
    let (mut depth, mut first, mut line, mut counted) = (0i32, 0usize, 1usize, 0usize);
    for k in 0..toks.len() {
        match toks[k].tok {
            Tok::Open => depth += 1,
            Tok::Close => depth -= 1,
            _ => {}
        }
        if depth > 0 {
            continue;
        }
        // As `items_of`, an item ends with a line where no `|>` joins the next.
        let end = toks[k].end as usize;
        let next = toks.get(k + 1).map(|t| t.start as usize);
        if next.is_some_and(|n| !b[end..n].contains(&b'\n') || text[n..].starts_with("|>")) || text[..end].ends_with("|>") {
            continue;
        }
        let from = toks[first].start as usize;
        line += super::lexer::newlines(&b[counted..from]);
        counted = from;
        out.items.push((line, &text[from..end]));
        out.spans.push((from, first as u32..k as u32 + 1));
        for t in &mut toks[first..=k] {
            t.start -= from as u32;
            t.end -= from as u32;
        }
        (first, depth) = (k + 1, 0);
    }
    (first == toks.len()).then_some(LexedItems { toks, ..out })
}

/// The item `item` (`items_of`) as messages and listings write it: each line without its
/// comment and the white space at its end, the first without the white space at its start.
pub(crate) fn shown(item: &str) -> String {
    let mut out = String::with_capacity(item.len());
    for (k, l) in item.split('\n').enumerate() {
        let code = super::lexer::code_part(l).trim_end();
        match k {
            0 => out.push_str(code.trim_start()),
            _ => {
                out.push('\n');
                out.push_str(code);
            }
        }
    }
    out
}

/// A source text read, kept once: the written forms of its literals are parts of it. A
/// `String` is moved in, a `&'static str` borrowed.
#[derive(Clone, PartialEq)]
pub struct Text(std::sync::Arc<std::borrow::Cow<'static, str>>);

impl From<String> for Text {
    fn from(s: String) -> Text {
        Text(std::sync::Arc::new(std::borrow::Cow::Owned(s)))
    }
}

impl From<&'static str> for Text {
    fn from(s: &'static str) -> Text {
        Text(std::sync::Arc::new(std::borrow::Cow::Borrowed(s)))
    }
}

impl From<std::borrow::Cow<'static, str>> for Text {
    fn from(s: std::borrow::Cow<'static, str>) -> Text {
        Text(std::sync::Arc::new(s))
    }
}

impl std::ops::Deref for Text {
    type Target = str;
    fn deref(&self) -> &str {
        &self.0
    }
}

thread_local! {
    static READING: std::cell::RefCell<Option<Text>> = const { std::cell::RefCell::new(None) };
}

/// The source text being read, while it is held; the one read before it after.
struct Reading(Option<Text>);

impl Reading {
    fn of(text: &Text) -> Reading {
        Reading(READING.replace(Some(text.clone())))
    }
}

impl Drop for Reading {
    fn drop(&mut self) {
        READING.set(self.0.take());
    }
}

/// A part of a source text read, which it keeps: a literal as written, an item.
#[derive(Clone)]
pub struct Written {
    text: Text,
    at: u32,
    end: u32,
}

impl Written {
    /// The part `at..end` of `text`.
    fn of(text: Text, at: usize, end: usize) -> Written {
        Written { text, at: at as u32, end: end as u32 }
    }

    pub fn as_str(&self) -> &str {
        &self.text[self.at as usize..self.end as usize]
    }

    /// The whole text and where in it this part starts and ends.
    pub(crate) fn parts(&self) -> (&str, usize, usize) {
        (&self.text, self.at as usize, self.end as usize)
    }
}

impl From<&str> for Written {
    fn from(w: &str) -> Written {
        Written::of(Text::from(w.to_string()), 0, w.len())
    }
}

impl PartialEq for Written {
    fn eq(&self, other: &Written) -> bool {
        self.as_str() == other.as_str()
    }
}

impl std::fmt::Debug for Written {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(self.as_str(), f)
    }
}

/// The text `w`: a part of the source text being read where it is one, else a copy.
pub(crate) fn written(w: &str) -> Written {
    READING.with_borrow(|r| {
        let inside = r.as_ref().and_then(|t| (w.as_ptr() as usize).checked_sub(t.as_ptr() as usize).filter(|at| at + w.len() <= t.len()).map(|at| (t, at)));
        match inside {
            Some((t, at)) => Written::of(t.clone(), at, at + w.len()),
            None => w.into(),
        }
    })
}

/// The names the prelude defines.
pub fn prelude() -> Defs {
    prelude_read().1.clone()
}

/// The variables and modules the prelude defines, which a lookup outside a parse sees.
pub(crate) fn prelude_names() -> &'static Parsed {
    &prelude_read().0.globals
}

/// `NAME = VALUE` split into its name and value.
pub fn top_assignment(item: &str) -> Option<(&str, &str)> {
    let (name, val) = item.split_once('=')?;
    let name = name.trim_end();
    (super::names::is_name(name) && !val.starts_with(super::lexer::symbol_char)).then_some((name, val.trim()))
}

/// The word after the `(` an item starts with.
fn head(item: &str) -> Option<&str> {
    item.strip_prefix('(').map(|r| r.split(|c: char| c.is_whitespace() || c == '(' || c == ')').next().unwrap_or(""))
}

/// Whether the item `item` of a registered source is one the registry reads alone, which a
/// program skips.
fn declared_only(item: &str) -> bool {
    let after = |h: &str| item.strip_prefix(h).is_some_and(|r| r.starts_with(|c: char| c.is_whitespace() || c == '(' || c == ')'));
    after("(extern") || after("(foreign") || after("(rust") || after("(crate")
}

/// Whether the source `text` is a library's: it has a `(crate ...)` or `(rust ...)` item.
fn library_source(text: &str) -> bool {
    items_of(text).is_ok_and(|items| items.iter().any(|(_, i)| matches!(head(i), Some("crate" | "rust"))))
}

/// A library's source a program imports (`library_files`).
#[derive(Clone, Debug)]
pub struct LibraryFile {
    /// Its module: the file's name without `.tn`.
    pub module: String,
    /// The file, canonical.
    pub path: std::path::PathBuf,
    /// Its text.
    pub text: String,
}

/// The sources of libraries (files with a `(crate ...)` or `(rust ...)` item) the file `path`
/// imports, directly or through the files it imports, each once, a file after those it imports,
/// and `path` itself last where it is one; files are found as `import` finds them, an import no
/// file answers left to the registered sources.
pub fn library_files(path: &std::path::Path) -> Result<Vec<LibraryFile>, Error> {
    fn walk(file: &std::path::Path, text: &str, seen: &mut Vec<std::path::PathBuf>, out: &mut Vec<LibraryFile>) -> Result<(), String> {
        let dir = file.parent().map(std::path::Path::to_path_buf).unwrap_or_default();
        for (_, item) in items_of(text)? {
            if head(item) != Some("import") {
                continue;
            }
            let toks: Vec<Tok> = lex(item)?.into_iter().map(|t| t.tok).collect();
            let written = match toks.as_slice() {
                [.., Tok::Str(p), Tok::Close] => super::lexer::string_text(p).into_owned(),
                _ => continue,
            };
            let next = dir.join(&written);
            if !next.is_file() {
                continue;
            }
            let key = std::fs::canonicalize(&next).unwrap_or(next);
            if seen.contains(&key) {
                continue;
            }
            seen.push(key.clone());
            let text = std::fs::read_to_string(&key).map_err(|e| format!("import \"{written}\": {e}"))?;
            walk(&key, &text, seen, out).map_err(|e| format!("{written}: {e}"))?;
            if library_source(&text) {
                let module = module_of(&key).map_err(|e| format!("import \"{written}\": {e}"))?.to_string();
                out.push(LibraryFile { module, path: key, text });
            }
        }
        Ok(())
    }
    let file = std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    let text = std::fs::read_to_string(&file).map_err(|e| Error::new(format!("cannot read {}: {}", path.display(), e.kind())))?;
    let (mut seen, mut out) = (vec![file.clone()], Vec::new());
    walk(&file, &text, &mut seen, &mut out).map_err(Error::new)?;
    if library_source(&text) {
        let module = module_of(&file).map_err(Error::new)?.to_string();
        out.push(LibraryFile { module, path: file, text });
    }
    Ok(out)
}

/// An item lexed.
type Lexed<'a> = Result<std::borrow::Cow<'a, [Token<'a>]>, String>;

/// What an item of a source text defines, for the order of its items (`order`).
#[derive(Clone, PartialEq)]
enum Defines {
    /// A `def` that is not `@inline`, of a full name.
    Function(Full),
    /// A `def @inline`, of a full name.
    Inline(Full),
    /// `NAME = VALUE` of a global variable, by full name.
    Global(Full),
    /// `(import ...)`.
    Import,
    /// `(type ...)` or `(trait ...)`, which the items after it may use.
    Type,
    /// `(impl ...)`, whose methods' bodies use functions as a `def`'s body does.
    Impl,
    /// A statement, or an item that does not read.
    Other,
}

/// The order the items of a source text are read in, as groups: each item after the items it
/// uses, and for each group whether it is `def` items that call each other (through `@inline`
/// ones too), which are read together; and the full names of the functions the items define anew, in the
/// order of the items, which take their places in the program in that order; and the items
/// each item uses. The functions (`def` without `@inline`) of the text are seen from every
/// item, and a global variable's definition from the bodies of `def`s; statements, definitions
/// of variables and imports keep their order, and an `@inline` function is seen from the items
/// after it, an item that uses one before a later definition of it read first. Where items
/// other than functions use each other, an error for one of them.
#[allow(clippy::type_complexity)]
fn order(items: &[(usize, &str)], lexed: &[Lexed<'_>], defs: &Defs) -> Result<(Lists, Vec<bool>, Vec<Full>, Lists), (usize, String)> {
    let n = items.len();
    let own = super::names::own();
    let mut kinds = Vec::with_capacity(n);
    // Where each item's body starts: after the head of a `def`, whose parameters it names.
    let mut starts = Vec::with_capacity(n);
    let mut params: Vec<Vec<Sym>> = Vec::with_capacity(n);
    let mut assigned: FastMap<Full, ()> = FastMap::default();
    let mut roles = Vec::with_capacity(n);
    for (k, (_, item)) in items.iter().enumerate() {
        let toks = lexed[k].as_deref().unwrap_or(&[]);
        let mut own_params = Vec::new();
        let mut role = false;
        let (kind, start) = if item.starts_with("(import") {
            (Defines::Import, 0)
        } else if item.starts_with("(type") || item.starts_with("(trait") || matches!(head(item), Some("infix" | "prefix")) {
            (Defines::Type, 0)
        } else if item.starts_with("(impl") {
            (Defines::Impl, 0)
        } else if item.starts_with("(def") {
            let head = super::reader::head_at(toks, item);
            let full = head.and_then(|(h, at)| Some((super::names::defined(h.name).ok()?, h, at)));
            match full.map(|(f, h, at)| (h.kind, h.role, h.params, f, at)) {
                Some((kind, r, ps, f, at)) => {
                    own_params = ps;
                    role = r.is_some();
                    (if kind == DefKind::Run { Defines::Function(f) } else { Defines::Inline(f) }, at)
                }
                None => (Defines::Other, 0),
            }
        } else if let Some(f) = top_assignment(item).map(|(name, _)| Sym::of(name)).and_then(|name| super::names::defined(name).ok().map(|f| (name, f))).filter(|(name, f)| {
            let known = assigned.contains_key(f) || parsed_defines(*f) || super::names::qualified(name).is_some() || super::names::with(|s| s.sees(*name));
            known || !super::reader::statement(toks, item).is_ok_and(|p| p.stages.len() > 1)
        }) {
            assigned.insert(f.1, ());
            (Defines::Global(f.1), 0)
        } else {
            (Defines::Other, 0)
        };
        kinds.push(kind);
        roles.push(role);
        starts.push(start);
        params.push(own_params);
    }
    let (mut functions, mut globals, mut inline) = (FastMap::<Full, usize>::default(), FastMap::<Full, usize>::default(), FastMap::<Full, Vec<usize>>::default());
    for (k, d) in kinds.iter().enumerate() {
        match d {
            Defines::Function(f) => {
                functions.entry(*f).or_insert(k);
            }
            Defines::Global(f) => {
                globals.entry(*f).or_insert(k);
            }
            // A @junction or @convert def is under no name a program writes.
            Defines::Inline(_) if roles[k] => {}
            Defines::Inline(f) => inline.entry(*f).or_default().push(k),
            _ => {}
        }
    }
    // Only the names the items define matter here, found by the texts of their module and name.
    let names: FastMap<(&'static str, &'static str), Full> = functions.keys().chain(globals.keys()).chain(inline.keys()).map(|f| ((f.module.as_str(), f.name.as_str()), *f)).collect();
    let (mut firsts, mut own_firsts) = ([false; 256], [false; 256]);
    for f in names.values() {
        firsts[f.module.as_bytes().first().map_or(b'.', |b| *b) as usize] = true;
        if f.module == own && !f.name.is_empty() {
            own_firsts[f.name.as_bytes()[0] as usize] = true;
        }
    }
    let defined = |w: &str| {
        let key = match super::names::qualified(w) {
            Some(_) if !firsts[w.as_bytes()[0] as usize] => return None,
            Some(mn) => mn,
            None if !w.is_empty() && !own_firsts[w.as_bytes()[0] as usize] => return None,
            None => (own.as_str(), w),
        };
        names.get(&key).copied()
    };
    let operators = names.values().any(|f| super::lexer::is_operator_name(&f.name));
    let mentions: Vec<Vec<Full>> = (0..n)
        .map(|k| {
            // An implementation whose methods are all `extern` uses nothing a body would.
            let toks = lexed[k].as_deref().unwrap_or(&[]);
            if kinds[k] == Defines::Impl && !toks.iter().any(|t| matches!(t.tok, Tok::Name("def"))) {
                return Vec::new();
            }
            let body = &toks[starts[k].min(toks.len())..];
            let local = |m: &str| params[k].iter().any(|p| *p == m);
            let mut ns: Vec<Full> = Vec::new();
            let mut prefixed = String::new();
            for t in body {
                match &t.tok {
                    Tok::Name(m) if !local(m) => ns.extend(defined(m)),
                    Tok::Sym(m, _) if operators => {
                        ns.extend(defined(m));
                        prefixed.clear();
                        prefixed.push_str(m);
                        prefixed.push(super::lexer::PREFIX_MARK);
                        ns.extend(defined(&prefixed));
                    }
                    _ => {}
                }
            }
            ns.sort_unstable_by(|a, b| (a.module.as_str(), a.name.as_str()).cmp(&(b.module.as_str(), b.name.as_str())));
            ns.dedup();
            ns
        })
        .collect();
    let mut inlines = FastMap::<Full, Vec<usize>>::default();
    for (j, d) in kinds.iter().enumerate() {
        if let Defines::Inline(f) = d {
            inlines.entry(*f).or_default().push(j);
        }
    }
    let mut mentioned = FastMap::<Full, Vec<usize>>::default();
    for (j, ms) in mentions.iter().enumerate() {
        for m in ms.iter().filter(|m| inlines.contains_key(*m)) {
            mentioned.entry(*m).or_default().push(j);
        }
    }
    let mut deps = Lists::with_capacity(n, 2 * n);
    let mut chain: Option<usize> = None;
    let mut import: Option<usize> = None;
    // Each type item uses the one before it, so using the last uses them all, which leaves the
    // order the same.
    let mut last_type: Option<usize> = None;
    for k in 0..n {
        let body = matches!(kinds[k], Defines::Function(_) | Defines::Inline(_) | Defines::Impl);
        deps.items.extend(last_type);
        if kinds[k] == Defines::Type {
            deps.items.extend(import);
            last_type = Some(k);
            deps.close();
            continue;
        }
        match body {
            true => deps.items.extend(import),
            false => {
                deps.items.extend(chain);
                chain = Some(k);
            }
        }
        match &kinds[k] {
            Defines::Import => import = Some(k),
            Defines::Function(f) => deps.items.extend(functions.get(f).filter(|j| **j != k)),
            Defines::Inline(f) => {
                let (by, same) = (mentioned.get(f), inlines.get(f));
                let mut js: Vec<usize> = by.into_iter().chain(same).flatten().copied().filter(|j| *j < k).collect();
                js.sort_unstable();
                js.dedup();
                deps.items.extend(js);
            }
            _ => {}
        }
        for m in &mentions[k] {
            if let Some(&j) = functions.get(m)
                && defs.get_full(*m).is_none()
                && (j != k || matches!(kinds[k], Defines::Function(_)))
            {
                deps.push(j);
            }
            match inline.get(m) {
                Some(js) if let Some(&j) = js.iter().rev().find(|j| **j < k) => deps.push(j),
                Some(_) if body && defs.get_full(*m).is_none() => {
                    let what = match matches!(&kinds[k], Defines::Inline(f) if f == m) {
                        true => "it cannot call itself: define it without @inline",
                        false => {
                            "it is used only after its definition: define it before this item, or \
                             without @inline"
                        }
                    };
                    let e = format!("{} is @inline, a macro put in place where it is written", m.name);
                    return Err((k, format!("{e}, so {what}")));
                }
                _ => {}
            }
            if body && let Some(&j) = globals.get(m) {
                deps.push(j);
            }
        }
        deps.close();
    }
    let groups = components(&deps);
    let mut together = Vec::with_capacity(groups.len());
    for g in 0..groups.len() {
        let c = groups.get(g);
        let both = c.len() > 1 || deps.get(c[0]).contains(&c[0]);
        if both && let Some(&k) = c.iter().find(|k| !matches!(kinds[**k], Defines::Function(_) | Defines::Inline(_))) {
            let other = c.iter().find(|j| **j != k).copied().unwrap_or(k);
            let line = |j: usize| items[j].0;
            return Err((k, format!("this item uses the item at line {}, which uses it: only functions (def without @inline) may use each other", line(other))));
        }
        together.push(both);
    }
    let mut seen = FastMap::<(bool, Full), ()>::default();
    let new = kinds.iter().enumerate().filter_map(|(k, d)| match d {
        Defines::Function(f) if defs.get_full(*f).is_none() && functions.get(f) == Some(&k) => Some(*f),
        Defines::Inline(f) => {
            let earlier = if roles[k] { defs.get_role(*f) } else { defs.get_full(*f) };
            let first = seen.insert((roles[k], *f), ()).is_none();
            (earlier.is_none() && first).then_some(*f)
        }
        _ => None,
    });
    Ok((groups, together, new.collect(), deps))
}

/// Lists of numbers kept one after another in one list, so that making one allocates nothing:
/// list `k` is `items[starts[k]..starts[k + 1]]`.
struct Lists {
    items: Vec<usize>,
    starts: Vec<usize>,
}

impl Lists {
    fn with_capacity(lists: usize, items: usize) -> Lists {
        let mut starts = Vec::with_capacity(lists + 1);
        starts.push(0);
        Lists { items: Vec::with_capacity(items), starts }
    }

    /// Adds `x` to the list being made.
    fn push(&mut self, x: usize) {
        self.items.push(x);
    }

    /// Ends the list being made.
    fn close(&mut self) {
        self.starts.push(self.items.len());
    }

    fn len(&self) -> usize {
        self.starts.len() - 1
    }

    fn get(&self, k: usize) -> &[usize] {
        &self.items[self.starts[k]..self.starts[k + 1]]
    }
}

/// The strongly connected components of the graph whose node `k` uses the nodes `deps.get(k)`,
/// each sorted, in an order where a component comes after those it uses and else by its
/// first node.
fn components(deps: &Lists) -> Lists {
    struct Tarjan<'d> {
        deps: &'d Lists,
        index: Vec<Option<usize>>,
        low: Vec<usize>,
        on: Vec<bool>,
        stack: Vec<usize>,
        next: usize,
        comp: Vec<usize>,
        comps: Lists,
    }
    impl Tarjan<'_> {
        fn visit(&mut self, v: usize) {
            self.index[v] = Some(self.next);
            self.low[v] = self.next;
            self.next += 1;
            self.stack.push(v);
            self.on[v] = true;
            for &w in self.deps.get(v) {
                match self.index[w] {
                    None => {
                        self.visit(w);
                        self.low[v] = self.low[v].min(self.low[w]);
                    }
                    Some(i) if self.on[w] => self.low[v] = self.low[v].min(i),
                    Some(_) => {}
                }
            }
            if Some(self.low[v]) == self.index[v] {
                let (c, from) = (self.comps.len(), self.comps.items.len());
                while let Some(w) = self.stack.pop() {
                    self.on[w] = false;
                    self.comp[w] = c;
                    self.comps.push(w);
                    if w == v {
                        break;
                    }
                }
                self.comps.items[from..].sort_unstable();
                self.comps.close();
            }
        }
    }
    let n = deps.len();
    // Where no node uses a later one, each is a component of its own, in the order of the nodes.
    if (0..n).all(|v| deps.get(v).iter().all(|w| *w <= v)) {
        return Lists { items: (0..n).collect(), starts: (0..=n).collect() };
    }
    let comps = Lists::with_capacity(n, n);
    let mut t = Tarjan { deps, index: vec![None; n], low: vec![0; n], on: vec![false; n], stack: Vec::with_capacity(n), next: 0, comp: vec![0; n], comps };
    for v in 0..n {
        if t.index[v].is_none() {
            t.visit(v);
        }
    }
    let m = t.comps.len();
    let mut waits = vec![0usize; m];
    // Each component that uses another, by the one it uses, as (used, user).
    let mut uses: Vec<(usize, usize)> = Vec::with_capacity(deps.items.len());
    let mut seen: Vec<usize> = Vec::new();
    for v in 0..n {
        seen.clear();
        seen.extend(deps.get(v).iter().map(|w| t.comp[*w]).filter(|c| *c != t.comp[v]));
        seen.sort_unstable();
        seen.dedup();
        waits[t.comp[v]] += seen.len();
        uses.extend(seen.iter().map(|&c| (c, t.comp[v])));
    }
    uses.sort_unstable_by_key(|(c, _)| *c);
    let mut users = Lists::with_capacity(m, uses.len());
    let mut at = 0;
    for c in 0..m {
        while at < uses.len() && uses[at].0 == c {
            users.push(uses[at].1);
            at += 1;
        }
        users.close();
    }
    let mut ready: std::collections::BinaryHeap<std::cmp::Reverse<(usize, usize)>> = (0..m).filter(|c| waits[*c] == 0).map(|c| std::cmp::Reverse((t.comps.get(c)[0], c))).collect();
    let mut out = Lists::with_capacity(m, n);
    while let Some(std::cmp::Reverse((_, c))) = ready.pop() {
        for &u in users.get(c) {
            waits[u] -= 1;
            if waits[u] == 0 {
                ready.push(std::cmp::Reverse((t.comps.get(u)[0], u)));
            }
        }
        for &k in t.comps.get(c) {
            out.push(k);
        }
        out.close();
    }
    out
}

/// What the parse of a program keeps between its items: the `def` names its own text defines
/// and the names used, for the warnings; the local variables the statements of the sequence
/// read bound; the files being imported and those imported.
#[derive(Clone, Default)]
pub(crate) struct Lets {
    pub(crate) defined: Vec<(String, DefKind)>,
    pub(crate) used: Vec<Sym>,
    /// The warnings of reading the definitions.
    pub(crate) notes: Vec<String>,
    pub(crate) top: TopNames,
    /// The files being imported, innermost last.
    pub(crate) importing: Vec<Importing>,
    pub(crate) imported: Vec<String>,
    /// The places in the program kept for the functions the source read defines, by full name.
    pub(crate) reserved: Vec<(Full, usize)>,
    /// The functions and implementations of the source read whose constraints it settles once
    /// read (`traits::solve`).
    pub(crate) owners: Vec<crate::types::traits::Owner>,
    pub(crate) impls: Vec<std::sync::Arc<crate::types::traits::ImplDef>>,
}

/// A source being imported.
#[derive(Clone)]
pub(crate) struct Importing {
    /// A path, or the name of a source the host registers.
    pub(crate) key: String,
    /// The directory its imports are relative to.
    pub(crate) dir: Option<std::path::PathBuf>,
    /// Imported at the start of the program, or the prelude.
    pub(crate) library: bool,
    /// A source the language or the host registers, which may declare `extern` functions.
    pub(crate) registered: bool,
}

impl Lets {
    /// The function `o`, whose constraints the source read settles once read.
    fn owe(&mut self, o: crate::types::traits::Owner) {
        o.wheres.set_pending(true);
        self.owners.push(o);
    }

    /// The place kept for the function `f` (`reserved`), taken.
    fn reserve(&mut self, f: Full) -> Option<usize> {
        let i = self.reserved.iter().position(|(n, _)| *n == f)?;
        Some(self.reserved.remove(i).1)
    }

    /// Whether the item read is in a library: an import at the start of the program, or the prelude.
    pub(crate) fn in_library(&self) -> bool {
        self.importing.iter().any(|i| i.library)
    }

    /// Whether the item read is in a source the language or the host registers.
    pub(crate) fn registered(&self) -> bool {
        self.importing.last().is_some_and(|i| i.registered)
    }
}

/// What the `(literal ...)` item `item` binds: its type, which an integer without a suffix has
/// carried by `word` and a float without one by `float`, and the function that converts the
/// others, a `@pure` `extern` with one `@literal` parameter, which gives a value of the string
/// type.
fn literal_binds(item: &super::reader::LiteralItem) -> Result<super::names::Binds, String> {
    use super::lexer::NumForm;
    use super::names::Binds;
    use super::reader::Literals;
    let w = || shown(item.written.as_str());
    let ty = |t: Sym| crate::types::Ty::parse_sym(t, None).map_err(|e| format!("{}: {e}", w()));
    let conv = |f: Full| {
        let m = f.module;
        if !super::names::with(|s| s.is_loaded(m) || s.own == m) {
            return Err(format!("{}: no module {m}", w()));
        }
        let b = crate::host::builtins::builtin(f).ok_or_else(|| format!("{}: unknown function {f}", w()))?;
        match b.sig.converts_literals() {
            true => Ok(b.sig.result.clone()),
            false => Err(format!("{}: {f} converts no literals: a function that does is a @pure extern with one @literal parameter", w())),
        }
    };
    Ok(match &item.binds {
        Literals::Numbers(n, t) => {
            let t = ty(*t)?;
            let c = match n {
                NumForm::Integer => crate::host::rep::Carrier::Word,
                NumForm::Float => crate::host::rep::Carrier::Float,
            };
            if t.carrier() != Some(c) {
                return Err(format!("{}: {t} is not carried by {}, as {} literals without a suffix are", w(), c.name(), n.word()));
            }
            Binds::Numbers(*n, t)
        }
        Literals::Suffix(n, s, f) => Binds::Suffix(*n, *s, *f, conv(*f)?),
        Literals::Strings(t, f) => {
            let (t, r) = (ty(*t)?, conv(*f)?);
            if r != t {
                return Err(format!("{}: {f} gives {r}, not {t}", w()));
            }
            Binds::Strings(t, *f)
        }
    })
}
