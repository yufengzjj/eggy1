//! Reading programs: the caller's source text and the files it imports, their top-level items
//! `(def ...)`, `(import "PATH")`, `NAME = VALUE` and statements, in order.

use super::ast::{Holds, Pipe, Slot};
use super::defs::{Call, Def, DefKind, Defs, Named, declared, has_steps, sig_of};
use super::reader::head_of;
use super::syntax::Head;
use super::host::{self, Passes, RUST_VARS};
use super::lexer::{NO_EXTERN, Tok, code_part, depth_of, lex};
use super::elab::{TopNames, can_be_local, free_name, parse_assign_on, parse_statement};
use super::run::{Gives, Top};
use super::vars::{PARSED, global_slot, parsed_defines, parsing, rust_index, var_index};

/// A program being read: the passes and steps its items define, the names `def`
/// define, and what the parse keeps between items.
pub struct Program {
    pub passes: Passes,
    defs: Defs,
    state: Lets,
}

impl Default for Program {
    fn default() -> Program {
        Program::new()
    }
}

impl Program {
    /// A program with no items yet but those of the prelude.
    pub fn new() -> Program {
        Program { passes: PRELUDE.0.clone(), defs: prelude(), state: Lets::default() }
    }

    /// The top-level items of `text` added in order; it imports files relative to the current
    /// directory.
    pub fn read(&mut self, text: &str) -> Result<(), String> {
        self.parsing(|p, defs, state| p.apply_source(text, defs, state, false))
    }

    /// `(import "name")` of a source the host registers.
    pub(crate) fn read_registered(&mut self, name: &str) -> Result<(), String> {
        self.parsing(|p, defs, state| p.import(name, defs, state))
    }

    fn parsing(&mut self, f: impl FnOnce(&mut Passes, &mut Defs, &mut Lets) -> Result<(), String>) -> Result<(), String> {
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

    /// The program checked (`Passes::check`), and warnings about parts of it that do
    /// nothing: a `def` defined after the program's libraries and never used, and
    /// what `Passes::warnings` finds.
    pub fn finish(self) -> Result<(Passes, Vec<String>), String> {
        let Program { passes, state: lets, .. } = self;
        let uses = passes.uses();
        passes.check_uses(&uses)?;
        let unused = lets.defined.iter().filter(|(head, _)| !lets.used.iter().any(|n| head.split(' ').next() == Some(n)));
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

impl Passes {
    /// A form of a program: `(def ...)`.
    pub(crate) fn form(&mut self, item: &str, toks: Option<&[Tok]>, defs: &mut Defs, lets: &mut Lets) -> Result<(), String> {
        if item.starts_with("(extern") {
            return Err(NO_EXTERN.into());
        }
        if !item.starts_with("(def") {
            return Err(format!("expected (def ...) or NAME = VALUE: {item}"));
        }
        let d = super::defs::definition(item, toks, defs, &mut lets.used)?;
        lets.notes.extend(d.notes.iter().cloned());
        let head = std::iter::once(d.name.as_str()).chain(d.params.iter().map(|p| p.name.as_str())).collect::<Vec<_>>().join(" ");
        let inline = d.kind == DefKind::Inline;
        let earlier = defs.get(&d.name).filter(|n| n.run).and_then(|n| n.def.clone());
        let ahead = lets.ahead.declared.iter().position(|n| *n == d.name).map(|i| lets.ahead.declared.remove(i)).is_some();
        let (pipe, def) = {
            let body = std::sync::Arc::new(d.value.clone().map_or(d.pipe, |v| Pipe::app("filter", vec![v])));
            let slot = earlier.as_ref().and_then(|e| e.slot);
            let def = std::sync::Arc::new(Def { name: d.name.clone(), params: d.params.clone(), body, inline, flat: inline, input: d.input.clone(), step: d.step, steps: d.value.as_ref().is_some_and(has_steps), value: d.value.clone(), value_ty: d.value_ty.clone(), implicit: d.implicit.clone(), gives: d.gives.clone(), timed: d.timed, picks: d.picks, slot: Some(slot.unwrap_or(self.defs.len())) });
            if let Some(e) = &earlier {
                let (was, now) = (sig_of(e), sig_of(&def));
                if !was.same_shape(&now) {
                    match ahead && !lets.ahead.second {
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
        defs.insert(d.name.clone(), Named::of(pipe, d.kind == DefKind::Run, d.params, def.expect("a definition"), input));
        if !lets.in_library() && (ahead || earlier.is_none()) {
            lets.defined.push((head, d.kind));
        }
        Ok(())
    }

    /// The `def` items of `items` that an earlier item or their own body calls, with names
    /// nothing else defines, each with the item before which it is declared. The items it
    /// lexes are kept in `lexed`.
    fn called_ahead(items: &[(usize, String)], lexed: &mut [Option<Lexed>], defs: &Defs) -> Vec<(usize, Head)> {
        // Only an item starting with `(` lexes to one starting with `Tok::Open`.
        let mut heads: Vec<Option<Head>> = (0..items.len()).map(|k| if items[k].1.starts_with('(') { head_of(tokens(items, lexed, k), &items[k].1) } else { None }).collect();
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
        let mut out = Vec::new();
        for k in 0..heads.len() {
            let Some(n) = heads[k].as_ref().filter(|h| h.kind == DefKind::Run).map(|h| h.name.clone()) else { continue };
            let free = !defs.contains_key(&n) && super::builtins::get(&n).is_none() && var_index(&n).is_none() && free_name(&n) && heads[..k].iter().all(|j| j.as_ref().is_none_or(|j| j.name != n));
            if !free {
                continue;
            }
            let mut uses = |j: usize| tokens(items, lexed, j).iter().filter(|t| matches!(t, Tok::Name(m) if *m == n)).count();
            let found = &words[names.binary_search(&n).expect("the name of a def")];
            let own = found.iter().any(|&(j, count)| j == k && count > 1) && uses(k) > 1;
            let Some(first) = found.iter().map(|&(j, _)| j).take_while(|j| *j < k).find(|j| uses(*j) > 0).or(own.then_some(k)) else { continue };
            // After the imports before that item, which must not see it.
            let at = items[..first].iter().rposition(|(_, s)| s.starts_with("(import")).map_or(0, |i| i + 1);
            out.push((at, heads[k].take().unwrap()));
        }
        out
    }

    /// Makes the functions `ahead` callable before their definitions: each has its place in
    /// `defs` until its definition takes it over, with the signature `found` gives it, else
    /// the one its head declares.
    fn declare<'h>(&mut self, ahead: impl Iterator<Item = &'h Head>, found: &[std::sync::Arc<Def>], defs: &mut Defs, lets: &mut Lets) {
        for h in ahead {
            if defs.contains_key(&h.name) {
                continue;
            }
            let slot = self.defs.len();
            let def = match found.iter().find(|d| d.name == h.name) {
                Some(d) => Def { name: d.name.clone(), params: d.params.clone(), body: std::sync::Arc::new(Pipe::id()), inline: false, flat: false, input: d.input.clone(), step: d.step, steps: d.steps, value: d.value.clone(), value_ty: d.value_ty.clone(), implicit: d.implicit.clone(), gives: d.gives.clone(), timed: d.timed, picks: d.picks, slot: Some(slot) },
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
        let ahead = Passes::called_ahead(&items, &mut lexed, defs);
        if ahead.is_empty() {
            return self.items(&items, &lexed, &[], &[], defs, lets, lines, false);
        }
        // Read twice when a call before a definition took another signature than the
        // definition gives, the second time with the signatures the first found.
        let outer = std::mem::take(&mut lets.ahead);
        let saved = (self.clone(), defs.clone(), lets.clone(), PARSED.with(|g| g.borrow().clone()));
        let first = self.items(&items, &lexed, &ahead, &[], defs, lets, lines, true);
        let r = if first.is_ok() && !lets.ahead.retry {
            first
        } else {
            let found = std::mem::take(&mut lets.ahead.found);
            (*self, *defs, *lets) = (saved.0, saved.1, saved.2);
            PARSED.with(|g| *g.borrow_mut() = saved.3);
            lets.ahead.second = true;
            self.items(&items, &lexed, &ahead, &found, defs, lets, lines, false).map_err(|e| match ahead.iter().map(|(_, h)| h).find(|h| !found.iter().any(|d| d.name == h.name) && e.contains(&h.name)) {
                Some(h) => format!("{e}; {} is called before its definition, where a call reads it by its head: a function that gives a group, its parameters of the types written", h.name),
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

    /// One top-level item.
    fn item(&mut self, item: &str, toks: Option<&[Tok]>, defs: &mut Defs, lets: &mut Lets) -> Result<(), String> {
        let head = item.strip_prefix('(').map(|r| r.split(|c: char| c.is_whitespace() || c == '(' || c == ')').next().unwrap_or(""));
        match head {
            Some("import") => return self.import_item(item, defs, lets),
            Some("def" | "extern") => return self.form(item, toks, defs, lets),
            _ => {}
        }
        let default = lets.in_library();
        let Some((name, val)) = top_assignment(item) else { return self.statement(item, toks, defs, lets) };
        if var_index(name).or_else(|| rust_index(name)).is_some() {
            return self.assign_top(name, val, default, &lets.top, defs).map_err(|e| format!("{item}: {e}"));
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
                self.assign_top(name, val, default, &lets.top, defs).map_err(|e| format!("{item}: {e}"))
            }
        }
    }

    /// A statement: its steps join the program's.
    fn statement(&mut self, item: &str, toks: Option<&[Tok]>, defs: &Defs, lets: &mut Lets) -> Result<(), String> {
        let tops = parse_statement(item, toks, defs, &mut lets.top, &mut lets.used)?;
        self.program.extend(tops);
        Ok(())
    }

    /// `(import "PATH")`.
    fn import_item(&mut self, item: &str, defs: &mut Defs, lets: &mut Lets) -> Result<(), String> {
        let toks = lex(item)?;
        let [Tok::Open, Tok::Name(_), Tok::Str(path), Tok::Close] = toks.as_slice() else {
            return Err(format!("expected (import \"PATH\"): {item}"));
        };
        self.import(path, defs, lets)
    }

    /// The items of the file `path` (relative to the directory of the file importing it, or
    /// of the current one), else of the source the host registers by that name, in place;
    /// nothing when this program imported it before. An import at the start of a program is
    /// its library: what it gives is kept per file and text, which later programs start from.
    pub(crate) fn import(&mut self, path: &str, defs: &mut Defs, lets: &mut Lets) -> Result<(), String> {
        let dir = lets.importing.last().and_then(|(_, d, _)| d.clone());
        let file = dir.map_or_else(|| std::path::PathBuf::from(path), |d| d.join(path));
        let (key, text, dir) = if file.is_file() {
            let text = std::fs::read_to_string(&file).map_err(|e| format!("import \"{path}\": {e}"))?;
            let key = std::fs::canonicalize(&file).map_or_else(|_| file.display().to_string(), |f| f.display().to_string());
            (key, std::borrow::Cow::Owned(text), file.parent().map(std::path::Path::to_path_buf))
        } else if let Some(text) = host::source(path) {
            (path.to_string(), std::borrow::Cow::Borrowed(text), None)
        } else {
            return Err(format!("import \"{path}\": no file {} and no source named {path}", file.display()));
        };
        if let Some(i) = lets.importing.iter().position(|(k, _, _)| *k == key) {
            let cycle: Vec<&str> = lets.importing[i..].iter().map(|(k, _, _)| k.as_str()).chain([key.as_str()]).collect();
            return Err(format!("import cycle: {}", cycle.join(" -> ")));
        }
        if lets.imported.contains(&key) {
            return Ok(());
        }
        let library = lets.importing.is_empty() && self.program.len() == PRELUDE.0.program.len() && self.defs.is_empty() && defs.len() == PRELUDE.1.len() && PARSED.with(|g| g.borrow().as_ref().is_none_or(|g| g.len() == PRELUDE.0.globals.len()));
        if library && let Some(l) = LIBRARIES.lock().unwrap().iter().find(|l| l.0.0 == key && l.0.1 == *text) {
            (*self, *defs) = (l.1.clone(), l.2.clone());
            lets.imported.extend(l.3.iter().cloned());
            lets.used.extend(l.4.iter().cloned());
            lets.top = l.5.clone();
            PARSED.with(|g| *g.borrow_mut() = Some(l.6.clone()));
            return Ok(());
        }
        lets.imported.push(key.clone());
        lets.importing.push((key.clone(), dir, library));
        let r = self.apply_source(&text, defs, lets, true).map_err(|e| format!("{path}: {e}"));
        lets.importing.pop();
        r?;
        if library {
            let globals = PARSED.with(|g| g.borrow().clone().unwrap_or_default());
            self.defaults = self.program.len();
            self.shown_from = self.program.len();
            self.default_defs = self.defs.len();
            self.default_globals = globals.len();
            LIBRARIES.lock().unwrap().push(((key, text.into_owned()), self.clone(), defs.clone(), lets.imported.clone(), lets.used.clone(), lets.top.clone(), globals));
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

    /// `name = val` as a top-level item: the definition of the variable `name`, in place of an
    /// earlier one (`place`). `top`: the local variables the statements before bound, and
    /// whether one gave a value.
    pub(crate) fn assign_top(&mut self, name: &str, val: &str, default: bool, top: &TopNames, defs: &Defs) -> Result<(), String> {
        let defined = parsed_defines(name);
        let new = match var_index(name).or_else(|| rust_index(name)) {
            _ if defined => false,
            Some(i) if i < RUST_VARS => {
                PARSED.with(|p| p.borrow_mut().get_or_insert_with(Vec::new).push(i));
                true
            }
            Some(_) => false,
            None => {
                if defs.get(name).is_some_and(|d| d.run && d.params.is_empty()) {
                    return Err(format!("{name} is a function: a source file defines it as (def ({name}) ...)"));
                }
                if !free_name(name) || defs.contains_key(name) {
                    return Err(format!("{name} names a function or a definition, not a variable"));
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

/// What each library a program started with gave (`Passes::import`): the file and its
/// text, the passes, names, imports, names used, top-level locals and globals.
type Library = ((String, String), Passes, Defs, Vec<String>, Vec<String>, TopNames, Vec<usize>);
static LIBRARIES: std::sync::Mutex<Vec<Library>> = std::sync::Mutex::new(Vec::new());

/// What the prelude (`src/lang/prelude.pipe`) defines, which every program starts with: its
/// variables, and the names of its functions.
static PRELUDE: std::sync::LazyLock<(Passes, Defs)> = std::sync::LazyLock::new(|| {
    let (mut passes, mut defs, mut lets) = (Passes::base(), Defs::default(), Lets::default());
    lets.importing.push(("prelude".into(), None, true));
    let mut globals = Vec::new();
    parsing(&mut globals, || passes.apply_source(include_str!("prelude.pipe"), &mut defs, &mut lets, true)).unwrap_or_else(|e| panic!("src/lang/prelude.pipe: {e}"));
    assert!(passes.defs.iter().all(|d| d.inline), "the prelude only defines variables and @inline functions");
    let mut p = Passes::base();
    (p.defaults, p.shown_from) = (passes.program.len(), passes.program.len());
    (p.program, p.globals, p.default_globals) = (passes.program, globals.clone(), globals.len());
    (p, defs)
});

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

/// `NAME = VALUE` split into its name and value.
pub(crate) fn top_assignment(item: &str) -> Option<(&str, &str)> {
    let (name, val) = item.split_once('=')?;
    let name = name.trim_end();
    (is_name(name) && !val.starts_with('=')).then_some((name, val.trim()))
}

/// An item lexed.
type Lexed = Result<Vec<Tok>, String>;

/// The tokens of item `k`, lexed on first use into `lexed`; none where it does not lex.
fn tokens<'l>(items: &[(usize, String)], lexed: &'l mut [Option<Lexed>], k: usize) -> &'l [Tok] {
    lexed[k].get_or_insert_with(|| lex(&items[k].1)).as_deref().unwrap_or(&[])
}

/// Whether `s` is a name a variable can have.
pub(crate) fn is_name(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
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
    /// The files being imported, innermost last, by key (a path, or the name of a source the
    /// host registers), with the directory their imports are relative to.
    pub(crate) importing: Vec<(String, Option<std::path::PathBuf>, bool)>,
    pub(crate) imported: Vec<String>,
    /// The functions the source read calls before their definitions.
    pub(crate) ahead: Ahead,
}

/// The functions a source text calls before their definitions (`Passes::declare`).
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
}

impl Lets {
    /// Whether the item read is in a library: an import at the start of the program, or the prelude.
    pub(crate) fn in_library(&self) -> bool {
        self.importing.iter().any(|(_, _, library)| *library)
    }
}
