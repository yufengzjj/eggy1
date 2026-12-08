//! A session of `tenon repl` (`tenon-lang/docs/repl.md`): one program that grows an item at a
//! time, each item checked and run where it is read, after the items before.

use crate::sema::ast::{Holds, Pipe, Slot};
use crate::sema::check::holds_fn;
use crate::interp::eval::{StepKind, Value, clear_failed, step_kind, with_output};
use crate::interp::run::{DEFAULT_MAX_DEPTH, Gives, written};
use crate::parse::source::{Program, Text, items_of, shown, top_assignment};
use crate::types::Ty;
use crate::interp::vars::{parsing, with_values};
use crate::{Error, Library, install};
use std::rc::Rc;

/// A program read and run item by item; it reads and writes nothing itself.
pub struct Session {
    pub(crate) prog: Program,
    /// The values of the global variables.
    pub(crate) globals: Vec<Value>,
    /// What the steps so far left in each sequence (`Top::seq`), and its values
    /// (`exec::run_items`).
    pub(crate) left: Vec<crate::ir::Left>,
    pub(crate) left_values: Vec<Vec<Value>>,
    /// The items fed that were read, in order, as `history` writes them; `info` finds the
    /// comments above the definitions of the program in it.
    pub(crate) history: String,
    /// The import the program started with, which is its library and so not among its items.
    library: Option<String>,
    output: Option<Rc<dyn Fn(&str)>>,
}

/// What an item fed to a session gave.
pub struct Reply {
    /// The value its statements gave; none for a definition, an import or an assignment.
    pub value: Option<Value>,
    /// The value as the `show` of its type writes it, a text quoted; for a function value, or a
    /// value that holds one, its type.
    pub shown: Option<String>,
    /// The type of the value.
    pub ty: Option<Ty>,
    pub warnings: Vec<String>,
}

impl Session {
    /// Installs `libs` (`install`) and starts a program in the module `program`, its prelude run.
    pub fn new(libs: Vec<Library>) -> Result<Session, Error> {
        install(libs)?;
        let mut s = Session { prog: Program::new(), globals: Vec::new(), left: Vec::new(), left_values: Vec::new(), history: String::new(), library: None, output: None };
        let before = s.prog.snapshot();
        s.advance(&before, 0)?;
        Ok(s)
    }

    /// Reads the items of `text` as the next items of the program, checks them and runs their
    /// steps on the value the statements before gave; an error leaves the session as it was.
    /// The text is kept as given: a `String` moved in, a `&'static str` borrowed.
    pub fn feed(&mut self, text: impl Into<Text>) -> Result<Reply, Error> {
        let before = self.prog.snapshot();
        self.feed_after(before, text.into(), None)
    }

    /// The output channel of the items fed from now on, as `Options::output`.
    pub fn set_output(&mut self, out: Option<Rc<dyn Fn(&str)>>) {
        self.output = out;
    }

    /// `feed` of `(import "PATH")`, the file read again where it was read before.
    pub fn load(&mut self, path: &str) -> Result<Reply, Error> {
        let before = self.prog.snapshot();
        self.prog.forget_file(std::path::Path::new(path));
        self.feed_after(before, format!("(import {})", crate::quoted(path)).into(), Some(path))
    }

    /// `text` read after `before`; `history` writes it as fed, or as `:load PATH` for `load`.
    fn feed_after(&mut self, before: Program, text: Text, load: Option<&str>) -> Result<Reply, Error> {
        let r = self.prog.read(text.clone()).and_then(|_| self.advance(&before, before.passes.program.len()));
        match r {
            Ok(reply) => {
                if self.prog.passes.defaults > before.passes.defaults {
                    self.library = items_of(&text).ok().and_then(|is| is.into_iter().map(|(_, i)| i).find(|i| i.starts_with("(import")).map(shown));
                }
                match load {
                    Some(path) => self.history += &format!(":load {path}\n"),
                    None => replayed(&text, &mut self.history),
                }
                Ok(reply)
            }
            Err(e) => {
                self.prog = before;
                Err(e)
            }
        }
    }

    /// Checks and runs the top-level steps from `from` on and the functions the program read
    /// past `before`. A definition of a variable defined before runs where it is read, as an
    /// assignment, and the earlier one stays as it ran.
    fn advance(&mut self, before: &Program, from: usize) -> Result<Reply, Error> {
        self.prog.passes.program[..from].clone_from_slice(&before.passes.program[..from]);
        self.prog.passes.program[from..].iter_mut().for_each(|t| t.run = true);
        self.prog.passes.ids.born = crate::host::fun::serial_now();
        let p = &self.prog.passes;
        let changed: Vec<usize> = (0..p.defs.len()).filter(|&k| before.passes.defs.get(k).is_none_or(|d| !std::sync::Arc::ptr_eq(d, &p.defs[k]))).collect();
        if changed.iter().any(|&k| k < before.passes.defs.len()) {
            crate::interp::exec::redefined(p);
        }
        let names = || p.globals.clone();
        let checked = parsing(&mut names(), || p.check_new(from, &changed, before.top(), true)).map_err(Error::new)?;
        parsing(&mut names(), || crate::sema::overlap::check(&p.defs)).map_err(Error::new)?;
        parsing(&mut names(), || crate::types::sums::check_defaults(&p.defs)).map_err(Error::new)?;
        self.prog.passes.program[from..].iter_mut().filter(|t| t.seq == 0).for_each(|t| t.recorded = checked.recorded.clone());
        let mut warnings = self.prog.notes()[before.notes().len()..].to_vec();
        warnings.extend(checked.warnings);
        warnings.dedup();
        let fns = checked.value.as_ref().is_some_and(holds_fn);
        let (value, text) = self.run(from, checked.value.is_some() && !fns, checked.shows)?;
        let shown = match (&checked.value, text) {
            (Some(t), _) if fns => Some(self.prog.passes.in_names(|| t.to_string())),
            (Some(t), Some(w)) if self.prog.passes.in_names(|| is_text(t)) => Some(crate::quoted(&w)),
            (Some(_), w) => w,
            (None, _) => None,
        };
        let value = checked.value.as_ref().and(value);
        Ok(Reply { value, shown, ty: checked.value, warnings })
    }

    /// Runs the top-level steps from `from` on; the functions lowered and made for the items
    /// before are kept, and a call runs the definition now in the place of its own
    /// (`exec::redefined`). The value of the program's own steps, and as `shows` writes it where
    /// `write`. An error puts the values back as they were.
    fn run(&mut self, from: usize, write: bool, shows: crate::sema::ast::Cell) -> Result<(Option<Value>, Option<String>), Error> {
        let p = &self.prog.passes;
        p.lowered_names_now();
        let globals = self.globals.clone();
        let (left, values, output) = (&self.left, &self.left_values, self.output.clone());
        let r = with_values(&mut self.globals, || {
            parsing(&mut p.globals.clone(), || {
                with_output(output, || {
                    crate::host::registry::start();
                    clear_failed();
                    let (left, values) = crate::interp::exec::run_items(p, from, left, values)?;
                    let value = left.first().and_then(|l| l.value.as_ref()).and_then(|_| values.first()?.first().cloned());
                    let env = crate::interp::eval::Run::new(p, DEFAULT_MAX_DEPTH, crate::interp::exec::literals(p)?);
                    let w = match write {
                        true => written(&env, value.as_ref(), shows)?,
                        false => None,
                    };
                    Ok((left, values, value, w))
                })
            })
        });
        match r {
            Ok((left, values, value, w)) => {
                (self.left, self.left_values) = (left, values);
                Ok((value, w))
            }
            Err(e) => {
                self.globals = globals;
                Err(e)
            }
        }
    }

    /// The type of what the statement `expr` gives on its own, with no previous output, as the
    /// check records it; it is not run.
    pub fn type_of(&self, expr: &str) -> Result<String, Error> {
        let items = items_of(expr).map_err(Error::new)?;
        let [(_, item)] = &items[..] else { return Err(Error::new(format!("expected one expression: {expr}"))) };
        let form = ["(def", "(import", "(type", "(trait", "(impl", "(extern", "(foreign", "(rust"].iter().any(|f| item.starts_with(f));
        if form || top_assignment(item).is_some() {
            return Err(Error::new(format!("{} is an item, not an expression", shown(item))));
        }
        let mut p = self.prog.snapshot();
        p.forget_previous();
        let top = p.top().clone();
        let from = p.passes.program.len();
        p.read(expr.to_string())?;
        let c = &p.passes;
        let checked = parsing(&mut c.globals.clone(), || c.check_new(from, &[], &top, false)).map_err(Error::new)?;
        let last = c.program[from..].iter().rfind(|t| t.seq == 0 && (t.gives == Gives::Fn || step_kind(&t.pipe) != StepKind::Nothing));
        let ty = match last.map(|t| (&*t.pipe, t.gives)) {
            Some((Pipe::Var(Slot::Local(_, Holds::Fn(f, _))), Gives::Fn)) => f.clone(),
            Some((pipe, _)) => pipe.cell().and_then(|c| c.ty()).or(checked.value).unwrap_or(Ty::Nothing),
            None => return Err(Error::new(format!("{} gives no value", shown(item)))),
        };
        Ok(c.in_names(|| ty.to_string()))
    }

    /// What the name `name` is: for a function its module, the comment above it in its source,
    /// its signature and its definition; for a variable its type and value.
    pub fn info(&self, name: &str) -> Result<String, Error> {
        let top = self.prog.top();
        let w = crate::sym::Sym::of(name);
        if crate::parse::names::qualified(name).is_none() {
            if let Some(t) = top.fn_type(w) {
                return Ok(format!("{name} is a function variable of the statements so far\n{name}:{t}\n"));
            }
            if top.has_value(w) {
                let (t, v) = self.peek(name)?;
                return Ok(format!("{name} is a variable of the statements so far\n{name}:{t} = {v}\n"));
            }
        }
        let p = &self.prog.passes;
        let full = p.in_names(|| crate::parse::names::with(|s| s.resolve(w))).map_err(Error::new)?;
        let Some(full) = full else { return Err(Error::new(p.did_you_mean(format!("unknown name {name}"), name, []))) };
        let (m, n) = (full.module.as_str(), full.name.as_str());
        let comment = |kind: &str| {
            let lines: String = self.comment(m, n, kind).iter().map(|l| format!("{l}\n")).collect();
            lines
        };
        if let Some(d) = p.defs.iter().rev().find(|d| !d.method && d.full() == full) {
            let (sig, def) = p.in_names(|| (crate::sema::defs::sig_comment(d, false), crate::sema::defs::pretty_def(d)));
            return Ok(format!("{name} is a function of module {m}\n{}# {sig}\n{def}\n", comment("(def")));
        }
        if let Some(b) = crate::parse::names::builtin_of(full) {
            return Ok(format!("{name} is a built-in function of module {m}\n# {}\n{}\n", b.sig.doc, b.sig.decl_full()));
        }
        let text = full.to_string();
        if p.global(&text).is_some() {
            let (t, v) = self.peek(&text)?;
            return Ok(format!("{name} is a variable of module {m}\n{}{name}:{t} = {v}\n", comment(n)));
        }
        Err(Error::new(format!("{name} is neither a function nor a variable")))
    }

    /// The type and value of the variable `name`, read by a copy of the session.
    fn peek(&self, name: &str) -> Result<(String, String), Error> {
        let mut copy = Session { prog: self.prog.snapshot(), globals: self.globals.clone(), left: self.left.clone(), left_values: self.left_values.clone(), history: String::new(), library: None, output: self.output.clone() };
        copy.prog.forget_previous();
        let t = copy.type_of(name)?;
        let shown = copy.feed(name.to_string())?.shown.unwrap_or_default();
        Ok((t, shown))
    }

    /// The comment lines right above the latest item of the module `m` that starts with
    /// `kind` (`(def`, or the name of a variable it defines) and defines `n`.
    fn comment(&self, m: &str, n: &str, kind: &str) -> Vec<String> {
        let p = &self.prog.passes;
        let text: std::borrow::Cow<str> = match crate::host::registry::installed().source(m) {
            Some(s) => s.text.into(),
            None if p.globals.space.own == m => self.history.as_str().into(),
            None => {
                let file = p.globals.space.loaded.iter().rev().find(|(l, ..)| *l == m).map(|(_, key, _)| key);
                file.and_then(|f| std::fs::read_to_string(f).ok()).unwrap_or_default().into()
            }
        };
        let lines: Vec<&str> = text.lines().collect();
        let defines = |l: &str| {
            let l = l.trim_start();
            let Some(rest) = l.strip_prefix(kind) else { return false };
            if kind != "(def" {
                return rest.trim_start().starts_with('=');
            }
            let rest = rest.trim_start();
            let head = rest.split_whitespace().skip_while(|w| w.starts_with('@')).next().unwrap_or("");
            let name = head.trim_start_matches('(').split(|c: char| c == ')' || c.is_whitespace()).next().unwrap_or("");
            name == n || crate::parse::names::split(name) == (m, n)
        };
        let Some(at) = lines.iter().rposition(|l| defines(l)) else { return Vec::new() };
        let start = lines[..at].iter().rposition(|l| !l.trim_start().starts_with('#')).map_or(0, |k| k + 1);
        lines[start..at].iter().map(|l| l.trim().to_string()).collect()
    }

    /// The functions, types and variables of the module `m` (the program's own where `None`), as
    /// `--show-builtins` lists a module.
    pub fn browse(&self, m: Option<&str>) -> Result<String, Error> {
        let p = &self.prog.passes;
        let m = m.unwrap_or(p.globals.space.own.as_str());
        if !p.in_names(|| crate::parse::names::with(|s| s.is_loaded_text(m))) {
            return Err(Error::new(format!("no module {m}")));
        }
        let mut out = crate::host::registry::installed().module_listing(m, p);
        let vars = p.variables(m);
        if !vars.is_empty() {
            out += "# variables:\n";
            let ty = |full: &str| crate::sym::Full::find(full).and_then(crate::interp::vars::position).and_then(crate::interp::vars::type_of).map(|t| t.to_string()).unwrap_or_default();
            for v in vars {
                let full = crate::parse::names::full_text(m, v);
                out += &format!("{full}:{}\n", p.in_names(|| ty(&full)));
            }
        }
        Ok(out)
    }

    /// The program so far, an item a line (a definition after its signature comment), from the
    /// import it started with.
    pub fn show(&self) -> String {
        use crate::sema::view::Item;
        let mut out: String = self.library.iter().map(|l| format!("{l}\n")).collect();
        for item in self.prog.passes.items() {
            out += &match item {
                Item::Assign { shown, value } => format!("{shown} = {value}\n"),
                Item::Import { path, qualified } => format!("(import {}{})\n", if qualified { "@qualified " } else { "" }, crate::quoted(path)),
                Item::Statement(s) | Item::TypeItem(s) => format!("{s}\n"),
                Item::Def { comment, pretty } => format!("# {comment}\n{pretty}\n"),
            };
        }
        out
    }

    /// The items fed that were read, in order, as `tenon repl` reads them: a text fed is
    /// written as it is where its lines read as one item, else between `:{` and `:}`; a `load`
    /// is `:load PATH`.
    pub fn history(&self) -> &str {
        &self.history
    }

    /// The names the program sees that start with `prefix`, sorted: functions and variables as
    /// the program writes them, and the local variables of its statements.
    pub fn complete(&self, prefix: &str) -> Vec<String> {
        let p = &self.prog.passes;
        let mut out = p.in_names(|| crate::parse::names::with(|s| s.written_names()));
        out.extend(self.prog.top().names().into_iter().map(|(n, _)| n.to_string()));
        out.retain(|n| n.starts_with(prefix) && !n.contains('#'));
        out.sort();
        out.dedup();
        out
    }
}

/// `fed` added to `history` as it writes it, with a line end.
fn replayed(fed: &str, history: &mut String) {
    let fed = fed.trim_end_matches('\n');
    let lines: Vec<&str> = fed.lines().collect();
    let first = lines.first().map_or("", |l| l.trim());
    let start = |l: &str| l.as_ptr() as usize - fed.as_ptr() as usize;
    let one = first.starts_with(':') || !first.is_empty() && lines[1..].iter().all(|l| crate::shell::open(&fed[..start(l)]));
    if !one {
        history.push_str(if lines.is_empty() { ":{\n\n" } else { ":{\n" });
    }
    for l in &lines {
        history.push_str(l);
        history.push('\n');
    }
    if !one {
        history.push_str(":}\n");
    }
}

/// Whether a value of type `t` is of the type the `(literal string ...)` item seen binds,
/// which a literal in quotes writes.
fn is_text(t: &Ty) -> bool {
    use crate::parse::names::{Binds, LitKind};
    crate::parse::names::with(|s| matches!(s.literal_binding(LitKind::Str, ""), Ok(Some(b)) if matches!(&b.binds, Binds::Strings(x, _) if x == t)))
}
