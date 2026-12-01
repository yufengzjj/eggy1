//! Reading programs: the caller's source text and the files it imports, their top-level items
//! `(def ...)`, `(import "PATH")`, `NAME = VALUE` and statements, each after the items it uses
//! (`order`).

use super::ast::{Pipe, Slot};
use super::defs::{Call, Def, DefKind, Definition, Defs, Named, sig_of};
use super::host::{self, FastMap};
use super::program::Compiled;
use super::lexer::{NO_EXTERN, Tok, code_part, depth_of, lex};
use super::elab::{TopNames, parse_assign_on, parse_statement};
use super::types::Ty;
use super::run::{Gives, Top};
use super::names::{CORE, PROGRAM, full, split};
use super::vars::{PARSED, Parsed, define, global_slot, parsed_defines, parsing, rust_index};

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

impl Compiled {
    /// A form of a program: `(def ...)`.
    pub(crate) fn form(&mut self, item: &str, toks: Option<&[Tok]>, defs: &mut Defs, lets: &mut Lets) -> Result<(), String> {
        if item.starts_with("(extern") {
            return Err(NO_EXTERN.into());
        }
        if !item.starts_with("(def") {
            return Err(format!("expected (def ...) or NAME = VALUE: {item}"));
        }
        let d = super::defs::definition(item, toks, defs, &mut lets.used, true)?;
        self.define(d, false, defs, lets).map(|_| ())
    }

    /// Puts the function `d` defines in the program: a definition of a name defined before
    /// takes its place, with its signature, unless `declared`, where that is the declaration of
    /// a function of a group read together (`forms`).
    fn define(&mut self, mut d: Definition, declared: bool, defs: &mut Defs, lets: &mut Lets) -> Result<std::sync::Arc<Def>, String> {
        lets.notes.extend(d.notes.iter().cloned());
        let head = std::iter::once(d.name.as_str()).chain(d.params.iter().map(|p| p.name.as_str())).collect::<Vec<_>>().join(" ");
        let inline = d.kind == DefKind::Inline;
        let name = full(&d.module, &d.name);
        let earlier = defs.get_full(&name).filter(|n| n.run).and_then(|n| n.def.clone());
        let pipe = std::mem::replace(&mut d.pipe, Pipe::id());
        let body = std::sync::Arc::new(d.value.clone().map_or(pipe, |v| Pipe::app("filter", vec![v])));
        let slot = earlier.as_ref().and_then(|e| e.slot).or_else(|| lets.reserve(&name));
        let def = std::sync::Arc::new(Def::of(&d, body, Some(slot.unwrap_or(self.defs.len()))));
        if let Some(e) = earlier.as_ref().filter(|_| !declared) {
            let (was, now) = (sig_of(e), sig_of(&def));
            if !was.same_shape(&now) {
                return Err(format!("{} is defined before as {was}; a later definition replaces it only with the same signature, not {now}", d.name));
            }
        }
        match slot {
            Some(i) => self.defs[i] = def.clone(),
            None => self.defs.push(def.clone()),
        }
        let input = if inline { d.input.clone() } else { None };
        defs.insert(name, Named::of(Call::bare(&def), d.kind == DefKind::Run, d.params, def.clone(), input));
        if !lets.in_library() && (declared || earlier.is_none()) {
            lets.defined.push((head, d.kind));
        }
        Ok(def)
    }

    /// The functions of the `def` items `group` (of `items`, lexed as `lexed`), which call each
    /// other: the functions that are not `@inline` are declared first (`defs::declared`), so
    /// that the bodies read call them, each giving what its body gives by how it is written
    /// (`gives`); then the `@inline` ones are read in order, then the other bodies are read
    /// and checked together (`flow::check_defs`). An error gives the item it is for.
    fn forms(&mut self, group: &[usize], items: &[(usize, String)], lexed: &[Lexed], defs: &mut Defs, lets: &mut Lets) -> Result<(), (usize, String)> {
        let toks = |k: usize| lexed[k].as_deref().map_err(|e| (k, e.clone()));
        let (mut read, mut inline) = (Vec::with_capacity(group.len()), Vec::new());
        for &k in group {
            let item = super::reader::definition(toks(k)?, &items[k].1).map_err(|e| (k, e))?;
            if item.head.kind == DefKind::Inline {
                inline.push(k);
                continue;
            }
            let name = super::names::defined(&item.head.name).map_err(|e| (k, e))?;
            read.push((k, item, name));
        }
        let mut slots = Vec::with_capacity(read.len());
        for (_, item, name) in &read {
            let slot = defs.get_full(name).and_then(|n| n.def.as_ref()).and_then(|d| d.slot).or_else(|| lets.reserve(name)).unwrap_or(self.defs.len());
            if slot == self.defs.len() {
                let (module, short) = split(name);
                self.defs.push(std::sync::Arc::new(Def::placeholder(short, module)));
            }
            slots.push((slot, item));
        }
        let gives = self.gives(&read, &slots, lexed, defs)?;
        let stubs = self.declare(&read, &slots, &gives, defs);
        for &k in &inline {
            self.item(&items[k].1, lexed[k].as_deref().ok(), defs, lets).map_err(|e| (k, e))?;
        }
        let mut used = Vec::new();
        let mut reads = Vec::with_capacity(read.len());
        for (k, item, _) in &read {
            reads.push(super::names::checked(|| super::defs::read(item, toks(*k).expect("lexed before"), defs, false)).map_err(|e| (*k, e))?);
        }
        let checks: Vec<_> = reads.iter().map(|r| r.check()).collect();
        let types = super::names::checked(|| super::flow::check_defs(&checks)).map_err(|e| (read[0].0, e))?;
        drop(checks);
        let mut definitions = Vec::with_capacity(reads.len());
        for ((k, ..), (r, t)) in read.iter().zip(reads.into_iter().zip(types)) {
            definitions.push(r.finish(t, &mut used).map_err(|e| (*k, e))?);
        }
        for (((k, ..), d), stub) in read.iter().zip(definitions).zip(&stubs) {
            let def = self.define(d, true, defs, lets).map_err(|e| (*k, e))?;
            if shape(stub) != shape(&def) {
                return Err((*k, format!("{} is called in the functions it calls each other with as {}, but defined as {}: those calls are read before the types are checked, by the types its head writes and what its body gives by how it is written; write the types of its parameters", def.name, sig_of(stub), sig_of(&def))));
            }
        }
        lets.used.extend(used);
        Ok(())
    }

    /// What the bodies of the functions `read` (at `slots`) of a group give by how they are
    /// written (`defs::body_gives`), each reading the calls of the others by what theirs give:
    /// the one answer every start gives alike. Where the bodies give only what each other
    /// give, nothing tells what that is: an error.
    #[allow(clippy::type_complexity)]
    fn gives(&mut self, read: &[(usize, super::syntax::DefItem, String)], slots: &[(usize, &super::syntax::DefItem)], lexed: &[Lexed], defs: &mut Defs) -> Result<Vec<super::defs::Gives>, (usize, String)> {
        use super::defs::Gives;
        let n = read.len();
        let mut found: Option<Vec<Gives>> = None;
        for start in [Gives::Steps, Gives::Num, Gives::Text, Gives::Nothing] {
            let mut gives = vec![start; n];
            let mut settled = false;
            for _ in 0..=4 * n {
                self.declare(read, slots, &gives, defs);
                let mut next = Vec::with_capacity(n);
                for (k, item, _) in read {
                    let toks = lexed[*k].as_deref().map_err(|e| (*k, e.clone()))?;
                    next.push(super::names::checked(|| Ok(super::defs::body_gives(item, toks, defs))).map_err(|e| (*k, e))?);
                }
                settled = next == gives;
                gives = next;
                if settled {
                    break;
                }
            }
            let open = match &found {
                _ if !settled => Some(0),
                Some(f) => f.iter().zip(&gives).position(|(a, b)| a != b),
                None => None,
            };
            if let Some(i) = open {
                let names: Vec<&str> = read.iter().map(|(_, item, _)| item.head.name.as_str()).collect();
                let which = match names.len() {
                    1 => format!("the body of {} gives only what {} gives", names[0], names[0]),
                    _ => format!("the bodies of {} give only what they give each other", names.join(", ")),
                };
                return Err((read[i].0, format!("{which}, so nothing tells whether {} gives a list, a number, a text or no value: end its body with a step that tells it, as in ... | (union id) for a list or ... + 0 for a number", names[i])));
            }
            found.get_or_insert(gives);
        }
        Ok(found.expect("a start"))
    }

    /// Declares the functions `read` at `slots`, their bodies giving `gives`; the declarations.
    fn declare(&mut self, read: &[(usize, super::syntax::DefItem, String)], slots: &[(usize, &super::syntax::DefItem)], gives: &[super::defs::Gives], defs: &mut Defs) -> Vec<std::sync::Arc<Def>> {
        let mut stubs = Vec::with_capacity(read.len());
        for (((_, _, name), (slot, item)), g) in read.iter().zip(slots).zip(gives) {
            let def = std::sync::Arc::new(super::defs::declared(item, *slot, *g));
            self.defs[*slot] = def.clone();
            defs.insert(name.clone(), Named::of(Call::bare(&def), true, def.params.clone(), def.clone(), None));
            stubs.push(def);
        }
        stubs
    }

    /// The items of a program's text (`items_of`) applied in the order `order` gives: each
    /// after the items it uses. `lines` puts the line number before an error.
    pub(crate) fn apply_source(&mut self, text: &str, defs: &mut Defs, lets: &mut Lets, lines: bool) -> Result<(), String> {
        let items = items_of(text)?;
        let lexed: Vec<Lexed> = items.iter().map(|(_, s)| lex(s)).collect();
        let at = |k: usize, e: String| if lines { format!("line {}: {e}", items[k].0) } else { e };
        let (groups, new) = order(&items, &lexed, defs).map_err(|(k, e)| at(k, e))?;
        // After the imports the text starts with, which may be libraries (`import`).
        let mut new = Some(new);
        for (group, together) in groups {
            if !(group.len() == 1 && items[group[0]].1.starts_with("(import"))
                && let Some(new) = new.take()
            {
                for f in new {
                    let (module, name) = split(&f);
                    lets.reserved.push((f.clone(), self.defs.len()));
                    self.defs.push(std::sync::Arc::new(Def::placeholder(name, module)));
                }
            }
            match together {
                false => {
                    let k = group[0];
                    self.item(&items[k].1, lexed[k].as_deref().ok(), defs, lets).map_err(|e| at(k, e))?;
                }
                true => self.forms(&group, &items, &lexed, defs, lets).map_err(|(k, e)| at(k, e))?,
            }
        }
        Ok(())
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
        if !(parsed_defines(&f) || rust_index(&f).is_some() || elsewhere) {
            let lexed;
            let toks = match toks {
                Some(t) => t,
                None => {
                    lexed = lex(item)?;
                    &lexed
                }
            };
            // `NAME = A | B` with a new name is a statement that binds a local variable.
            if super::reader::statement(toks).is_ok_and(|p| p.stages.len() > 1) {
                return self.statement(item, Some(toks), defs, lets);
            }
        }
        if lets.top.has_value(name) && !name.contains('.') {
            return Err(format!("{item}: {name} is a local variable of the statements before; NAME = VALUE defines a global variable"));
        }
        let mut used = Vec::new();
        let r = self.assign_top(&f, val, default, &lets.top, defs, &mut used).map_err(|e| format!("{item}: {e}"));
        lets.used.extend(used);
        r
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
    pub(crate) fn assign_top(&mut self, name: &str, val: &str, default: bool, top: &TopNames, defs: &Defs, used: &mut Vec<String>) -> Result<(), String> {
        let new = match rust_index(name) {
            _ if parsed_defines(name) => false,
            Some(i) => {
                define(i);
                true
            }
            None => {
                let short = split(name).1;
                if defs.get_full(name).is_some_and(|d| d.run && d.params.is_empty()) {
                    return Err(format!("{short} is a function: a source file defines it as (def ({short} ...) ...)"));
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
        let pipe = parse_assign_on(name, val, defs, top, used)?;
        let Pipe::Bind(Slot::Global(i), e) = &pipe else { unreachable!("a definition of a global variable") };
        if let Some(t) = super::flow::defined_type(&top.types, top.input.as_ref().unwrap_or(&Ty::Nothing), &pipe)? {
            if t.has_vars() || !t.is_value() && !matches!(t, Ty::Num | Ty::Text | Ty::Tuple(_)) {
                return Err(format!("{} gives {t}: a variable holds a value of one type, which its definition decides", super::ast::stage(e)));
            }
            super::vars::set_type(*i, t);
        }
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

/// What an item of a source text defines, for the order of its items (`order`).
#[derive(Clone, PartialEq)]
enum Defines {
    /// A `def` that is not `@inline`, of a full name.
    Function(String),
    /// A `def @inline`, of a full name.
    Inline(String),
    /// `NAME = VALUE` of a global variable, by full name.
    Global(String),
    /// `(import ...)`.
    Import,
    /// A statement, or an item that does not read.
    Other,
}

/// The order the items of a source text are read in, as groups: each item after the items it
/// uses, `true` for a group of `def` items that call each other (through `@inline` ones too),
/// which are read together; and the full names of the functions the items define anew, in the
/// order of the items, which take their places in the program in that order. The functions
/// (`def` without `@inline`) of the text are seen from every item, and a global variable's
/// definition from the bodies of `def`s; statements, definitions of variables and imports keep
/// their order, and an `@inline` function is seen from the items after it, an item that uses
/// one before a later definition of it read first. Where items other than functions use each
/// other, an error for one of them.
#[allow(clippy::type_complexity)]
fn order(items: &[(usize, String)], lexed: &[Lexed], defs: &Defs) -> Result<(Vec<(Vec<usize>, bool)>, Vec<String>), (usize, String)> {
    let n = items.len();
    let own = super::names::own();
    let mut kinds = Vec::with_capacity(n);
    // Where each item's body starts: after the head of a `def`, whose parameters it names.
    let mut starts = Vec::with_capacity(n);
    let mut params: Vec<Vec<String>> = Vec::with_capacity(n);
    let mut assigned: Vec<String> = Vec::new();
    for (k, (_, item)) in items.iter().enumerate() {
        let toks = lexed[k].as_deref().unwrap_or(&[]);
        let mut own_params = Vec::new();
        let (kind, start) = if item.starts_with("(import") {
            (Defines::Import, 0)
        } else if item.starts_with("(def") {
            match super::reader::head_at(toks, item).and_then(|(h, at)| super::names::defined(&h.name).ok().map(|f| (h.kind, h.params, f, at))) {
                Some((kind, ps, f, at)) => {
                    own_params = ps;
                    (if kind == DefKind::Run { Defines::Function(f) } else { Defines::Inline(f) }, at)
                }
                None => (Defines::Other, 0),
            }
        } else if let Some(f) = top_assignment(item).and_then(|(name, _)| super::names::defined(name).ok().map(|f| (name, f))).filter(|(name, f)| {
            let known = assigned.contains(f) || parsed_defines(f) || rust_index(f).is_some() || name.contains('.') || super::names::with(|s| s.sees(name));
            known || !super::reader::statement(toks).is_ok_and(|p| p.stages.len() > 1)
        }) {
            assigned.push(f.1.clone());
            (Defines::Global(f.1), 0)
        } else {
            (Defines::Other, 0)
        };
        kinds.push(kind);
        starts.push(start);
        params.push(own_params);
    }
    let named = |w: &str| if w.contains('.') { w.to_string() } else { full(&own, w) };
    let mentions: Vec<Vec<String>> = (0..n)
        .map(|k| {
            let toks = lexed[k].as_deref().unwrap_or(&[]);
            let body = &toks[starts[k].min(toks.len())..];
            let bound = if starts[k] > 0 { bound_names(body) } else { Vec::new() };
            let local = |m: &str| params[k].iter().any(|p| p == m) || bound.contains(&m);
            let mut ns: Vec<String> = body.iter().filter_map(|t| if let Tok::Name(m) = t { Some(m) } else { None }).filter(|m| !local(m)).map(|m| named(m)).collect();
            ns.sort();
            ns.dedup();
            ns
        })
        .collect();
    let (mut functions, mut globals, mut inline) = (FastMap::default(), FastMap::default(), FastMap::<&str, Vec<usize>>::default());
    for (k, d) in kinds.iter().enumerate() {
        match d {
            Defines::Function(f) => {
                functions.entry(f.as_str()).or_insert(k);
            }
            Defines::Global(f) => {
                globals.entry(f.as_str()).or_insert(k);
            }
            Defines::Inline(f) => inline.entry(f.as_str()).or_default().push(k),
            _ => {}
        }
    }
    let mut deps: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut chain: Option<usize> = None;
    let mut import: Option<usize> = None;
    for k in 0..n {
        let body = matches!(kinds[k], Defines::Function(_) | Defines::Inline(_));
        match body {
            true => deps[k].extend(import),
            false => {
                deps[k].extend(chain);
                chain = Some(k);
            }
        }
        match &kinds[k] {
            Defines::Import => import = Some(k),
            Defines::Function(f) => deps[k].extend(functions.get(f.as_str()).filter(|j| **j != k)),
            Defines::Inline(f) => deps[k].extend((0..k).filter(|j| mentions[*j].binary_search(f).is_ok() || kinds[*j] == kinds[k])),
            _ => {}
        }
        for m in &mentions[k] {
            if let Some(&j) = functions.get(m.as_str())
                && defs.get_full(m).is_none()
                && (j != k || matches!(kinds[k], Defines::Function(_)))
            {
                deps[k].push(j);
            }
            match inline.get(m.as_str()) {
                Some(js) if let Some(&j) = js.iter().rev().find(|j| **j < k) => deps[k].push(j),
                Some(_) if body && defs.get_full(m).is_none() => {
                    let what = match kinds[k] == Defines::Inline(m.clone()) {
                        true => "it cannot call itself: define it without @inline",
                        false => "it is used only after its definition: define it before this item, or without @inline",
                    };
                    return Err((k, format!("{} is @inline, a macro put in place where it is written, so {what}", split(m).1)));
                }
                _ => {}
            }
            if body && let Some(&j) = globals.get(m.as_str()) {
                deps[k].push(j);
            }
        }
    }
    let comps = components(&deps);
    let mut out = Vec::with_capacity(comps.len());
    for c in comps {
        let together = c.len() > 1 || deps[c[0]].contains(&c[0]);
        if together && let Some(&k) = c.iter().find(|k| !matches!(kinds[**k], Defines::Function(_) | Defines::Inline(_))) {
            let other = c.iter().find(|j| **j != k).copied().unwrap_or(k);
            let line = |j: usize| items[j].0;
            return Err((k, format!("this item uses the item at line {}, which uses it: only functions (def without @inline) may use each other", line(other))));
        }
        out.push((c, together));
    }
    let new = kinds.iter().enumerate().filter_map(|(k, d)| match d {
        Defines::Function(f) if defs.get_full(f).is_none() && functions.get(f.as_str()) == Some(&k) => Some(f.clone()),
        Defines::Inline(f) => Some(f.clone()),
        _ => None,
    });
    Ok((out, new.collect()))
}

/// The names the tokens `toks` of a body bind: `NAME = ...`, `NAME:TYPE = ...` and the names of
/// `(a, b) = ...`.
fn bound_names(toks: &[Tok]) -> Vec<&str> {
    let mut out = Vec::new();
    for (i, t) in toks.iter().enumerate() {
        match t {
            Tok::Name(n) => {
                let mut j = i + 1;
                if toks.get(j) == Some(&Tok::Colon) {
                    let mut depth = 0i32;
                    j += 1;
                    while let Some(u) = toks.get(j) {
                        match u {
                            Tok::Open | Tok::OpenList => depth += 1,
                            Tok::Close | Tok::CloseList if depth > 0 => depth -= 1,
                            Tok::Name(_) | Tok::Arrow | Tok::Question | Tok::Close | Tok::CloseList => {}
                            Tok::Comma if depth > 0 => {}
                            _ => break,
                        }
                        j += 1;
                    }
                }
                if toks.get(j) == Some(&Tok::Assign) {
                    out.push(n.as_str());
                }
            }
            Tok::Open => {
                let mut depth = 0i32;
                let close = toks[i..].iter().position(|u| {
                    match u {
                        Tok::Open => depth += 1,
                        Tok::Close => depth -= 1,
                        _ => {}
                    }
                    depth == 0
                });
                if let Some(c) = close.map(|c| i + c)
                    && toks.get(c + 1) == Some(&Tok::Assign)
                {
                    out.extend(toks[i..c].windows(2).filter_map(|w| match (&w[0], &w[1]) {
                        (Tok::Name(n), Tok::Comma | Tok::Close | Tok::Colon) => Some(n.as_str()),
                        _ => None,
                    }));
                }
            }
            _ => {}
        }
    }
    out
}

/// The strongly connected components of the graph whose node `k` uses the nodes `deps[k]`,
/// each sorted, in an order where a component comes after those it uses and else by its
/// first node.
fn components(deps: &[Vec<usize>]) -> Vec<Vec<usize>> {
    struct Tarjan<'d> {
        deps: &'d [Vec<usize>],
        index: Vec<Option<usize>>,
        low: Vec<usize>,
        on: Vec<bool>,
        stack: Vec<usize>,
        next: usize,
        comp: Vec<usize>,
        comps: Vec<Vec<usize>>,
    }
    impl Tarjan<'_> {
        fn visit(&mut self, v: usize) {
            self.index[v] = Some(self.next);
            self.low[v] = self.next;
            self.next += 1;
            self.stack.push(v);
            self.on[v] = true;
            for &w in &self.deps[v] {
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
                let mut c = Vec::new();
                while let Some(w) = self.stack.pop() {
                    self.on[w] = false;
                    self.comp[w] = self.comps.len();
                    c.push(w);
                    if w == v {
                        break;
                    }
                }
                c.sort_unstable();
                self.comps.push(c);
            }
        }
    }
    let n = deps.len();
    let mut t = Tarjan { deps, index: vec![None; n], low: vec![0; n], on: vec![false; n], stack: Vec::new(), next: 0, comp: vec![0; n], comps: Vec::new() };
    for v in 0..n {
        if t.index[v].is_none() {
            t.visit(v);
        }
    }
    let m = t.comps.len();
    let mut waits = vec![0usize; m];
    let mut users: Vec<Vec<usize>> = vec![Vec::new(); m];
    for (v, ds) in deps.iter().enumerate() {
        let mut seen: Vec<usize> = ds.iter().map(|w| t.comp[*w]).filter(|c| *c != t.comp[v]).collect();
        seen.sort_unstable();
        seen.dedup();
        waits[t.comp[v]] += seen.len();
        for c in seen {
            users[c].push(t.comp[v]);
        }
    }
    let mut ready: std::collections::BinaryHeap<std::cmp::Reverse<(usize, usize)>> = (0..m).filter(|c| waits[*c] == 0).map(|c| std::cmp::Reverse((t.comps[c][0], c))).collect();
    let mut out = Vec::with_capacity(m);
    while let Some(std::cmp::Reverse((_, c))) = ready.pop() {
        for &u in &users[c] {
            waits[u] -= 1;
            if waits[u] == 0 {
                ready.push(std::cmp::Reverse((t.comps[u][0], u)));
            }
        }
        out.push(std::mem::take(&mut t.comps[c]));
    }
    out
}

/// The shape of the function `d` that its calls are read by: what its parameters take and
/// whether it gives a number or a text.
fn shape(d: &Def) -> (usize, bool, bool, Option<Ty>, Option<bool>) {
    let value = d.value.as_ref().map(|_| d.result().clone());
    (d.params.len(), d.input.is_some(), d.step(), value, d.gives().map(|t| t.positions().is_some()))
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
    /// The places in the program kept for the functions the source read defines, by full name.
    pub(crate) reserved: Vec<(String, usize)>,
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
    /// The place kept for the function `f` (`reserved`), taken.
    fn reserve(&mut self, f: &str) -> Option<usize> {
        let i = self.reserved.iter().position(|(n, _)| n == f)?;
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
