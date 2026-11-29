//! Reading programs: the caller's source text and the files it imports, their top-level items
//! `(def ...)`, `(import "PATH")`, `NAME = VALUE` and statements, in order.

use super::ast::{Holds, Pipe, Slot};
use super::defs::{Call, Def, DefKind, Defs, Named, declared, has_steps, sig_of};
use super::reader::head_of;
use super::syntax::Head;
use super::host;
use super::program::Compiled;
use super::lexer::{NO_EXTERN, Tok, code_part, depth_of, lex};
use super::elab::{TopNames, can_be_local, free_name, parse_assign_on, parse_statement};
use super::run::{Gives, Top};
use super::names::{CORE, PROGRAM, full, split};
use super::vars::{PARSED, Parsed, define, global_slot, is_defined, parsed_defines, parsing, position, rust_index};

/// The sources of the language's modules, which every program opens.
pub(crate) const CORE_SOURCES: [(&str, &str); 5] = [
    ("list", include_str!("core/list.pipe")),
    ("pipe", include_str!("core/pipe.pipe")),
    ("num", include_str!("core/num.pipe")),
    ("io", include_str!("core/io.pipe")),
    ("time", include_str!("core/time.pipe")),
];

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
        Program::named(PROGRAM)
    }

    /// A program with no items yet but those of the prelude, whose own module is `module`.
    pub fn named(module: &str) -> Program {
        let mut passes = PRELUDE.0.clone();
        passes.globals.space.own = module.to_string();
        passes.globals.space.loaded.push((module.to_string(), String::new(), "the program".into()));
        Program { passes, defs: prelude(), state: Lets::default() }
    }

    /// A program read from the file `path`, in the module its name without `.pipe` names.
    pub fn of_file(path: &std::path::Path) -> Result<Program, String> {
        Ok(Program::named(&module_of(path)?))
    }

    /// The top-level items of `text` added in order; it imports files relative to the current
    /// directory.
    pub fn read(&mut self, text: &str) -> Result<(), String> {
        self.parsing(|p, defs, state| p.apply_source(text, defs, state, false))
    }

    /// `(import "name")` of a source the host registers.
    pub(crate) fn read_registered(&mut self, name: &str) -> Result<(), String> {
        self.parsing(|p, defs, state| p.import(name, false, defs, state))
    }

    fn parsing(&mut self, f: impl FnOnce(&mut Compiled, &mut Defs, &mut Lets) -> Result<(), String>) -> Result<(), String> {
        let Program { passes, defs, state } = self;
        let mut globals = std::mem::take(&mut passes.globals);
        let r = parsing(&mut globals, || f(passes, defs, state));
        passes.globals = globals;
        r
    }

    /// The names `def` defined so far.
    pub(crate) fn defs(&self) -> &Defs {
        &self.defs
    }

    /// The program checked (`Compiled::check`), and warnings about parts of it that do
    /// nothing: a `def` defined after the program's libraries and never used, and
    /// what `Compiled::warnings` finds.
    pub fn finish(self) -> Result<(Compiled, Vec<String>), String> {
        let Program { passes, state: lets, .. } = self;
        let uses = parsing(&mut passes.globals.clone(), || passes.uses());
        parsing(&mut passes.globals.clone(), || passes.check_uses(&uses))?;
        let unused = lets.defined.iter().filter(|(head, _)| !lets.used.iter().any(|n| head.split(' ').next().is_some_and(|h| h == n || h == split(n).1)));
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

/// The head of the definition item `item`, lexed as `toks` or here.
fn lex_head(item: &str, toks: Option<&[Tok]>) -> Option<Head> {
    match toks {
        Some(t) => head_of(t, item),
        None => head_of(&super::lexer::lex(item).ok()?, item),
    }
}

impl Compiled {
    /// A form of a program: `(def ...)`.
    pub(crate) fn form(&mut self, item: &str, toks: Option<&[Tok]>, defs: &mut Defs, lets: &mut Lets) -> Result<(), String> {
        if item.starts_with("(extern") {
            return Err(NO_EXTERN.into());
        }
        if !item.starts_with("(def") {
            return Err(format!("expected (def ...) or NAME = VALUE: {item}"));
        }
        let declared = lex_head(item, toks).and_then(|h| super::names::defined(&h.name).ok()).is_some_and(|f| lets.ahead.declared.contains(&f));
        let redefines = !declared;
        let d = super::defs::definition(item, toks, defs, &mut lets.used, redefines)?;
        lets.notes.extend(d.notes.iter().cloned());
        let head = std::iter::once(d.name.as_str()).chain(d.params.iter().map(|p| p.name.as_str())).collect::<Vec<_>>().join(" ");
        let inline = d.kind == DefKind::Inline;
        let name = full(&d.module, &d.name);
        let earlier = defs.get_full(&name).filter(|n| n.run).and_then(|n| n.def.clone());
        let ahead = lets.ahead.declared.iter().position(|n| *n == name).map(|i| lets.ahead.declared.remove(i)).is_some();
        let (pipe, def) = {
            let body = std::sync::Arc::new(d.value.clone().map_or(d.pipe, |v| Pipe::app("filter", vec![v])));
            let slot = earlier.as_ref().and_then(|e| e.slot);
            let def = std::sync::Arc::new(Def { name: d.name.clone(), module: d.module.clone(), params: d.params.clone(), body, inline, flat: inline, input: d.input.clone(), step: d.step, steps: d.value.as_ref().is_some_and(has_steps), value: d.value.clone(), value_ty: d.value_ty.clone(), implicit: d.implicit.clone(), gives: d.gives.clone(), timed: d.timed, picks: d.picks, in_ty: d.in_ty.clone(), result: d.result.clone(), eq: d.eq, out: d.out, sig: Default::default(), slot: Some(slot.unwrap_or(self.defs.len())) });
            if let Some(e) = &earlier {
                let (was, now) = (sig_of(e), sig_of(&def));
                if !was.same_shape(&now) {
                    match ahead && !lets.ahead.second {
                        // A call in its own body takes the types the body has there.
                        true if lets.ahead.own_only.contains(&name) => {}
                        true => lets.ahead.retry = true,
                        false if ahead => return Err(format!("{} is called before its definition as {was}, but defined as {now}", d.name)),
                        false => return Err(format!("{} is defined before as {was}; a later definition replaces it only with the same signature, not {now}", d.name)),
                    }
                }
            }
            match slot {
                Some(i) => self.defs[i] = def.clone(),
                None => self.defs.push(def.clone()),
            }
            lets.ahead.found.push(def.clone());
            (Call::bare(&def), Some(def))
        };
        let input = if inline { d.input.clone() } else { None };
        defs.insert(name, Named::of(pipe, d.kind == DefKind::Run, d.params, def.expect("a definition"), input));
        if !lets.in_library() && (ahead || earlier.is_none()) {
            lets.defined.push((head, d.kind));
        }
        Ok(())
    }

    /// The `def` items of `items` that an earlier item or their own body calls, with names
    /// nothing else defines, each with the item before which it is declared. The items it
    /// lexes are kept in `lexed`.
    fn called_ahead(items: &[(usize, String)], lexed: &mut [Option<Lexed>], defs: &Defs) -> (Vec<(usize, Head)>, Vec<String>) {
        // Only a `(def ...)` item has a head.
        let mut heads: Vec<Option<Head>> = (0..items.len()).map(|k| if items[k].1.starts_with("(def") { head_of(tokens(items, lexed, k), &items[k].1) } else { None }).collect();
        // A name token is a word of the item's text, which rules out most items unlexed: for
        // each name a `def` defines, the items it is a word of and how many times.
        let mut names: Vec<String> = heads.iter().flatten().filter(|h| h.kind == DefKind::Run).map(|h| h.name.clone()).collect();
        names.sort();
        names.dedup();
        let mut words: Vec<Vec<(usize, usize)>> = vec![Vec::new(); names.len()];
        let lengths = names.iter().fold(0u64, |m, n| m | 1u64.checked_shl(n.len() as u32).unwrap_or(0));
        let word = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
        for (j, (_, s)) in items.iter().enumerate() {
            let b = s.as_bytes();
            let mut i = 0;
            while i < b.len() {
                let start = i;
                while i < b.len() && word(b[i]) {
                    i += 1;
                }
                if i == start {
                    i += 1;
                    continue;
                }
                if lengths & 1u64.checked_shl((i - start) as u32).unwrap_or(0) == 0 {
                    continue;
                }
                if let Ok(n) = names.binary_search_by(|n| n.as_bytes().cmp(&b[start..i])) {
                    match words[n].last_mut() {
                        Some((at, count)) if *at == j => *count += 1,
                        _ => words[n].push((j, 1)),
                    }
                }
            }
        }
        let (mut out, mut own_only) = (Vec::new(), Vec::new());
        for k in 0..heads.len() {
            let Some(n) = heads[k].as_ref().filter(|h| h.kind == DefKind::Run).map(|h| h.name.clone()) else { continue };
            let Ok(f) = super::names::defined(&n) else { continue };
            let free = defs.get_full(&f).is_none() && super::builtins::get(&f).is_none() && !position(&f).is_some_and(is_defined) && free_name(split(&f).1) && heads[..k].iter().all(|j| j.as_ref().is_none_or(|j| j.name != n));
            if !free {
                continue;
            }
            let mut uses = |j: usize| tokens(items, lexed, j).iter().filter(|t| matches!(t, Tok::Name(m) if *m == n)).count();
            let found = &words[names.binary_search(&n).expect("the name of a def")];
            let own = found.iter().any(|&(j, count)| j == k && count > 1) && uses(k) > 1;
            let Some(first) = found.iter().map(|&(j, _)| j).take_while(|j| *j < k).find(|j| uses(*j) > 0).or(own.then_some(k)) else { continue };
            if first == k {
                own_only.push(f.clone());
            }
            // After the imports before that item, which must not see it.
            let at = items[..first].iter().rposition(|(_, s)| s.starts_with("(import")).map_or(0, |i| i + 1);
            let mut h = heads[k].take().unwrap();
            h.name = f;
            out.push((at, h));
        }
        (out, own_only)
    }

    /// Makes the functions `ahead` callable before their definitions: each has its place in
    /// `defs` until its definition takes it over, with the signature `found` gives it, else
    /// the one its head declares.
    fn declare<'h>(&mut self, ahead: impl Iterator<Item = &'h Head>, found: &[std::sync::Arc<Def>], defs: &mut Defs, lets: &mut Lets) {
        for h in ahead {
            if defs.get_full(&h.name).is_some() {
                continue;
            }
            let slot = self.defs.len();
            let def = match found.iter().find(|d| d.is(&h.name)) {
                Some(d) => Def { name: d.name.clone(), module: d.module.clone(), params: d.params.clone(), body: std::sync::Arc::new(Pipe::id()), inline: false, flat: false, input: d.input.clone(), step: d.step, steps: d.steps, value: d.value.clone(), value_ty: d.value_ty.clone(), implicit: d.implicit.clone(), gives: d.gives.clone(), timed: d.timed, picks: d.picks, in_ty: d.in_ty.clone(), result: d.result.clone(), eq: d.eq, out: d.out, sig: Default::default(), slot: Some(slot) },
                None => match declared(h, slot) {
                    Some(d) => d,
                    None => continue,
                },
            };
            let def = std::sync::Arc::new(def);
            self.defs.push(def.clone());
            defs.insert(h.name.clone(), Named::of(Call::bare(&def), true, def.params.clone(), def, None));
            lets.ahead.declared.push(h.name.clone());
        }
    }

    /// The items of a program's text (`items_of`) applied in turn. `lines` puts the line number
    /// before an error.
    pub(crate) fn apply_source(&mut self, text: &str, defs: &mut Defs, lets: &mut Lets, lines: bool) -> Result<(), String> {
        let items = items_of(text)?;
        let mut lexed = vec![None; items.len()];
        let (ahead, own_only) = Compiled::called_ahead(&items, &mut lexed, defs);
        if ahead.is_empty() {
            return self.items(&items, &lexed, &[], &[], defs, lets, lines, false);
        }
        // Read twice when a call before a definition took another signature than the
        // definition gives, the second time with the signatures the first found.
        let outer = std::mem::take(&mut lets.ahead);
        lets.ahead.own_only = own_only;
        let saved = (self.clone(), defs.clone(), lets.clone(), PARSED.with(|g| g.borrow().clone()));
        let first = self.items(&items, &lexed, &ahead, &[], defs, lets, lines, true);
        let r = if first.is_ok() && !lets.ahead.retry {
            first
        } else {
            let found = std::mem::take(&mut lets.ahead.found);
            (*self, *defs, *lets) = (saved.0, saved.1, saved.2);
            super::names::forget_all();
            PARSED.with(|g| *g.borrow_mut() = saved.3);
            lets.ahead.second = true;
            self.items(&items, &lexed, &ahead, &found, defs, lets, lines, false).map_err(|e| match ahead.iter().map(|(_, h)| h).find(|h| !found.iter().any(|d| d.is(&h.name)) && e.contains(split(&h.name).1)) {
                Some(h) => format!("{e}; {} is called before its definition, where a call reads it by its head: a function that gives a list, its parameters of the types written", split(&h.name).1),
                None => e,
            })
        };
        lets.ahead = outer;
        r
    }

    /// The functions `ahead` are declared before their items (`declare`); `lexed` holds the
    /// tokens of the items lexed before, which an item lexes itself otherwise;
    /// `all`: past an error too, which the result gives, to find the later definitions.
    #[allow(clippy::too_many_arguments)]
    fn items(&mut self, items: &[(usize, String)], lexed: &[Option<Lexed>], ahead: &[(usize, Head)], found: &[std::sync::Arc<Def>], defs: &mut Defs, lets: &mut Lets, lines: bool, all: bool) -> Result<(), String> {
        let mut first = Ok(());
        for (k, ((start, item), toks)) in items.iter().zip(lexed).enumerate() {
            self.declare(ahead.iter().filter(|(at, _)| *at == k).map(|(_, h)| h), found, defs, lets);
            let toks = toks.as_ref().and_then(|t| t.as_deref().ok());
            if let Err(e) = self.item(item, toks, defs, lets) {
                first = first.and(Err(if lines { format!("line {start}: {e}") } else { e }));
                if !all {
                    break;
                }
            }
        }
        first
    }

    /// One top-level item; an error a lookup of a name met ends it (`names::checked`).
    fn item(&mut self, item: &str, toks: Option<&[Tok]>, defs: &mut Defs, lets: &mut Lets) -> Result<(), String> {
        super::names::checked(|| self.item_read(item, toks, defs, lets))
    }

    fn item_read(&mut self, item: &str, toks: Option<&[Tok]>, defs: &mut Defs, lets: &mut Lets) -> Result<(), String> {
        let head = item.strip_prefix('(').map(|r| r.split(|c: char| c.is_whitespace() || c == '(' || c == ')').next().unwrap_or(""));
        match head {
            Some("import") => return self.import_item(item, defs, lets),
            Some("extern") if lets.registered() => return Ok(()),
            Some("def" | "extern") => return self.form(item, toks, defs, lets),
            _ => {}
        }
        let default = lets.in_library();
        let Some((name, val)) = top_assignment(item) else { return self.statement(item, toks, defs, lets) };
        let f = super::names::defined(name).map_err(|e| format!("{item}: {e}"))?;
        // A name another module seen here has is defined anew in this one, not assigned there.
        let elsewhere = name.contains('.') || super::names::with(|s| s.sees(name));
        if parsed_defines(&f) || rust_index(&f).is_some() || elsewhere {
            return self.assign_top(&f, val, default, &lets.top, defs).map_err(|e| format!("{item}: {e}"));
        }
        let mut top = lets.top.clone();
        let mut used = Vec::new();
        match parse_statement(item, toks, defs, &mut top, &mut used) {
            Ok(mut tops) if !matches!(tops.as_slice(), [Top { pipe: Pipe::Bind(Slot::Local(_, Holds::Num), _), .. }]) => {
                lets.top = top;
                lets.used.extend(used);
                match tops.as_mut_slice() {
                    [t @ Top { pipe: Pipe::Bind(..), .. }] => {
                        t.defines = true;
                        self.place(tops.pop().unwrap())
                    }
                    _ => {
                        self.program.extend(tops);
                        Ok(())
                    }
                }
            }
            // `NAME = VALUE` is a statement where `NAME` can be a local variable: its error is
            // that reading's.
            Err(e) if can_be_local(name, defs) => Err(e),
            r => {
                if r.is_ok() {
                    lets.used.extend(used);
                }
                self.assign_top(&f, val, default, &lets.top, defs).map_err(|e| format!("{item}: {e}"))
            }
        }
    }

    /// A statement: its steps join the program's.
    fn statement(&mut self, item: &str, toks: Option<&[Tok]>, defs: &Defs, lets: &mut Lets) -> Result<(), String> {
        let tops = parse_statement(item, toks, defs, &mut lets.top, &mut lets.used)?;
        self.program.extend(tops);
        Ok(())
    }

    /// `(import "PATH")`, or `(import @qualified "PATH")`.
    fn import_item(&mut self, item: &str, defs: &mut Defs, lets: &mut Lets) -> Result<(), String> {
        let toks = lex(item)?;
        match toks.as_slice() {
            [Tok::Open, Tok::Name(_), Tok::Str(path), Tok::Close] => self.import(path, false, defs, lets),
            [Tok::Open, Tok::Name(_), Tok::At, Tok::Name(q), Tok::Str(path), Tok::Close] if q == "qualified" => self.import(path, true, defs, lets),
            [Tok::Open, Tok::Name(_), Tok::At, Tok::Name(q), ..] => Err(format!("unknown attribute @{q} of import; known: @qualified")),
            _ => Err(format!("expected (import \"PATH\") or (import @qualified \"PATH\"): {item}")),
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
            let text = std::fs::read_to_string(&file).map_err(|e| format!("import \"{path}\": {e}"))?;
            let key = std::fs::canonicalize(&file).map_or_else(|_| file.display().to_string(), |f| f.display().to_string());
            (key, std::borrow::Cow::Owned(text), file.parent().map(std::path::Path::to_path_buf), module_of(&file)?, false)
        } else if let Some(text) = host::source(path) {
            (path.to_string(), std::borrow::Cow::Borrowed(text), None, path.to_string(), true)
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
        let open = |s: &mut super::names::Space| {
            let opens = !qualified && !s.opened.contains(&module);
            if opens {
                s.opened.push(module.clone());
            }
            opens
        };
        let own_text = lets.importing.is_empty();
        let record = |p: &mut Compiled, steps: usize, defs_from: usize| {
            if own_text {
                let defs = p.defs[defs_from..].to_vec();
                p.imports.push(super::program::Import { path: path.to_string(), qualified, steps: steps..p.program.len(), defs_from, defs });
            }
        };
        if lets.imported.contains(&key) {
            if super::names::with_mut(open) {
                record(self, self.program.len(), self.defs.len());
            }
            return Ok(());
        }
        let own = super::names::own();
        let library = lets.importing.is_empty() && self.program.len() == PRELUDE.0.program.len() && self.defs.len() == PRELUDE.0.defs.len() && defs.len() == PRELUDE.1.len() && PARSED.with(|g| g.borrow().as_ref().is_none_or(|g| g.vars.len() == PRELUDE.0.globals.vars.len()));
        let cached = (key.clone(), text.to_string(), own.clone(), qualified);
        if library && let Some(l) = LIBRARIES.lock().unwrap().iter().find(|l| l.0 == cached) {
            (*self, *defs) = (l.1.clone(), l.2.clone());
            lets.imported.extend(l.3.iter().cloned());
            lets.used.extend(l.4.iter().cloned());
            lets.top = l.5.clone();
            super::names::forget_all();
            PARSED.with(|g| *g.borrow_mut() = Some(l.6.clone()));
            return Ok(());
        }
        lets.imported.push(key.clone());
        let outer = super::names::with_mut(|s| {
            s.loaded.push((module.clone(), key.clone(), path.to_string()));
            let opened = CORE.iter().map(|m| m.to_string()).collect();
            (std::mem::replace(&mut s.own, module.clone()), std::mem::replace(&mut s.opened, opened))
        });
        lets.importing.push(Importing { key: key.clone(), dir, library, registered });
        let (steps, defs_from) = (self.program.len(), self.defs.len());
        let r = self.apply_source(&text, defs, lets, true).map_err(|e| format!("{path}: {e}"));
        lets.importing.pop();
        super::names::with_mut(|s| (s.own, s.opened) = outer);
        r?;
        super::names::with_mut(open);
        if library {
            let globals = PARSED.with(|g| g.borrow().clone().unwrap_or_default());
            self.defaults = self.program.len();
            self.shown_from = self.program.len();
            self.default_defs = self.defs.len();
            self.default_globals = globals.vars.len();
            LIBRARIES.lock().unwrap().push((cached, self.clone(), defs.clone(), lets.imported.clone(), lets.used.clone(), lets.top.clone(), globals));
        } else {
            record(self, steps, defs_from);
        }
        Ok(())
    }

    /// `t`, a whole top-level item `NAME = VALUE`, in the program: where an earlier one defines
    /// the name, in its place (it must hold the same kind of value) and kept here only as
    /// written, else here.
    fn place(&mut self, t: Top) -> Result<(), String> {
        let slot = t.defined_slot().expect("a definition");
        let same = |e: &Top| match (e.defined_slot(), slot) {
            (Some(Slot::Global(i)), Slot::Global(j)) => i == j,
            (Some(Slot::Local(m, _)), Slot::Local(n, _)) => m == n,
            (Some(Slot::Global(i)), Slot::Local(n, _)) | (Some(Slot::Local(n, _)), Slot::Global(i)) => super::vars::var(*i).name == n,
            _ => false,
        };
        let Some(k) = self.program.iter().position(|e| e.run && same(e)) else {
            self.program.push(t);
            return Ok(());
        };
        let ((name, now), (_, was)) = (t.defined().unwrap(), self.program[k].defined().unwrap());
        if was != now {
            return Err(format!("{name} is defined before as {was}; a later definition replaces it only with the same kind of value, not {now}"));
        }
        self.program[k] = t.clone();
        self.program.push(Top { run: false, ..t });
        Ok(())
    }

    /// `name = val` as a top-level item, `name` a full name: the definition of the variable
    /// `name`, in place of an earlier one (`place`). `top`: the local variables the statements
    /// before bound, and whether one gave a value.
    pub(crate) fn assign_top(&mut self, name: &str, val: &str, default: bool, top: &TopNames, defs: &Defs) -> Result<(), String> {
        let new = match rust_index(name) {
            _ if parsed_defines(name) => false,
            Some(i) => {
                define(i);
                true
            }
            None => {
                let short = split(name).1;
                if defs.get_full(name).is_some_and(|d| d.run && d.params.is_empty()) {
                    return Err(format!("{short} is a function: a source file defines it as (def ({short}) ...)"));
                }
                if ["inf", "def", "extern"].contains(&short) || defs.get_full(name).is_some() || super::builtins::get(name).is_some() {
                    return Err(format!("{short} names a function or a definition, not a variable"));
                }
                global_slot(name);
                true
            }
        };
        if new && !default {
            self.defines.push(self.program.len());
        }
        let pipe = parse_assign_on(name, val, defs, top)?;
        self.place(Top { pipe, gives: Gives::Nothing, defines: true, run: true })
    }
}

/// What each library a program started with gave (`Compiled::import`): the file and its
/// text, the passes, names, imports, names used, top-level locals and globals.
type Library = ((String, String, String, bool), Compiled, Defs, Vec<String>, Vec<String>, TopNames, Parsed);
static LIBRARIES: std::sync::Mutex<Vec<Library>> = std::sync::Mutex::new(Vec::new());

/// What the prelude (the language's modules `src/lang/core/` and the host's `term`) defines, which every program starts with: its
/// variables, and the names of its functions.
static PRELUDE: std::sync::LazyLock<(Compiled, Defs)> = std::sync::LazyLock::new(|| {
    let (mut passes, mut defs, mut lets) = (Compiled::default(), Defs::default(), Lets::default());
    let mut globals = Parsed::default();
    globals.space.opened = CORE.iter().map(|m| m.to_string()).collect();
    globals.space.loaded = CORE.iter().map(|m| (m.to_string(), m.to_string(), m.to_string())).collect();
    let term = host::SOURCES.iter().filter(|(m, _)| *m == "term");
    parsing(&mut globals, || {
        for (m, text) in CORE_SOURCES.iter().chain(term) {
            super::names::with_mut(|s| s.own = m.to_string());
            lets.importing.push(Importing { key: m.to_string(), dir: None, library: true, registered: true });
            passes.apply_source(text, &mut defs, &mut lets, true).unwrap_or_else(|e| panic!("the source of {m}: {e}"));
            lets.importing.pop();
        }
    });
    globals.space.own = String::new();
    let mut p = Compiled::default();
    (p.defaults, p.shown_from) = (passes.program.len(), passes.program.len());
    (p.default_globals, p.default_defs) = (globals.vars.len(), passes.defs.len());
    (p.program, p.globals, p.defs) = (passes.program, globals, passes.defs);
    (p, defs)
});

/// The module a file `path` is read as: its name without `.pipe`.
fn module_of(path: &std::path::Path) -> Result<String, String> {
    let name = path.file_name().map_or_else(String::new, |n| n.to_string_lossy().into_owned());
    let module = name.strip_suffix(".pipe").unwrap_or(&name);
    match super::names::is_part(module) {
        true => Ok(module.to_string()),
        false => Err(format!("the module name of \"{name}\" is {module}, not a name: rename the file")),
    }
}

/// The items of a program's text and the lines they start at: forms `(def ...)` and
/// `(import "PATH")`, `NAME = VALUE` items and statements, each ending at the end of a line
/// outside parentheses that does not end in `|` and is not followed by a line that starts with
/// `|`; `#` starts a comment to the end of the line.
pub(crate) fn items_of(text: &str) -> Result<Vec<(usize, String)>, String> {
    let (mut form, mut depth, mut start) = (String::new(), 0i32, 0);
    let mut items: Vec<(usize, String)> = Vec::new();
    let all: Vec<&str> = text.lines().collect();
    // The code of the next line with any, which continues an item when it starts with `|`.
    let next_code = |n: usize| all[n + 1..].iter().map(|l| code_part(l).trim()).find(|c| !c.is_empty());
    for (n, line) in all.iter().enumerate() {
        let code = code_part(line).trim_end();
        if depth == 0 && code.trim().is_empty() && form.is_empty() {
            continue;
        }
        if depth == 0 && form.is_empty() {
            start = n + 1;
        }
        depth += depth_of(code);
        if form.is_empty() {
            form.push_str(code.trim());
        } else {
            form.push('\n');
            form.push_str(code);
        }
        if depth > 0 || form.ends_with('|') || next_code(n).is_some_and(|c| c.starts_with('|')) {
            continue;
        }
        items.push((start, std::mem::take(&mut form)));
        depth = 0;
    }
    if !form.is_empty() {
        lex(&form)?;
        return Err(format!("line {start}: unclosed form: {form}"));
    }
    Ok(items)
}

/// The names the prelude defines.
pub fn prelude() -> Defs {
    PRELUDE.1.clone()
}

/// The variables and modules the prelude defines, which a lookup outside a parse sees.
pub(crate) fn prelude_names() -> &'static Parsed {
    &PRELUDE.0.globals
}

/// `NAME = VALUE` split into its name and value.
pub(crate) fn top_assignment(item: &str) -> Option<(&str, &str)> {
    let (name, val) = item.split_once('=')?;
    let name = name.trim_end();
    (super::names::is_name(name) && !val.starts_with('=')).then_some((name, val.trim()))
}

/// An item lexed.
type Lexed = Result<Vec<Tok>, String>;

/// The tokens of item `k`, lexed on first use into `lexed`; none where it does not lex.
fn tokens<'l>(items: &[(usize, String)], lexed: &'l mut [Option<Lexed>], k: usize) -> &'l [Tok] {
    lexed[k].get_or_insert_with(|| lex(&items[k].1)).as_deref().unwrap_or(&[])
}

/// Whether `s` is a name a variable can have: a name, or one in a module (`names::is_name`).
pub(crate) fn is_name(s: &str) -> bool {
    super::names::is_name(s)
}

/// What the parse of a program keeps between its items: the `def` names defined
/// after the program's libraries and the names used, for the warnings; the local variables
/// the statements bound; the files being imported and those imported.
#[derive(Clone, Default)]
pub(crate) struct Lets {
    pub(crate) defined: Vec<(String, DefKind)>,
    pub(crate) used: Vec<String>,
    /// The warnings of reading the definitions.
    pub(crate) notes: Vec<String>,
    pub(crate) top: TopNames,
    /// The files being imported, innermost last.
    pub(crate) importing: Vec<Importing>,
    pub(crate) imported: Vec<String>,
    /// The functions the source read calls before their definitions.
    pub(crate) ahead: Ahead,
}

/// The functions a source text calls before their definitions (`Compiled::declare`).
#[derive(Clone, Default)]
pub(crate) struct Ahead {
    /// Those whose definitions are still to come.
    pub(crate) declared: Vec<String>,
    /// The functions the text defined.
    pub(crate) found: Vec<std::sync::Arc<Def>>,
    /// A definition gave another signature than its calls before it took.
    pub(crate) retry: bool,
    /// The second reading, with the signatures of the first.
    pub(crate) second: bool,
    /// Those that only their own body calls before their definitions.
    pub(crate) own_only: Vec<String>,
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
    /// Whether the item read is in a library: an import at the start of the program, or the prelude.
    pub(crate) fn in_library(&self) -> bool {
        self.importing.iter().any(|i| i.library)
    }

    /// Whether the item read is in a source the language or the host registers.
    pub(crate) fn registered(&self) -> bool {
        self.importing.last().is_some_and(|i| i.registered)
    }
}
