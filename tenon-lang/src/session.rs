//! A session of `tenon repl` (`tenon-lang/docs/repl.md`): one program that grows an item at a
//! time, each item checked and run where it is read, after the items before.

use crate::ast::{Holds, Pipe, Slot};
use crate::check::holds_fn;
use crate::eval::{Lex, StepKind, Value, clear_failed, step_kind, with_print};
use crate::run::{DEFAULT_MAX_DEPTH, Gives, Top, run_tops, top_env, written};
use crate::source::{Program, items_of, top_assignment};
use crate::types::Ty;
use crate::vars::{parsing, with_values};
use crate::{Error, Library, install};
use std::rc::Rc;

/// A program read and run item by item; it reads and writes nothing itself.
pub struct Session {
    pub(crate) prog: Program,
    /// The values of the global variables.
    pub(crate) globals: Vec<Value>,
    /// The run of each sequence (`Top::seq`) and the value its steps gave or passed on last.
    pub(crate) lexes: Vec<Rc<Lex>>,
    pub(crate) values: Vec<Option<Value>>,
    /// Where the code made from the IR runs it (`exec::every`), what the steps so far left in
    /// each sequence and its values (`exec::run_items`).
    left: Vec<crate::ir::Left>,
    left_values: Vec<Vec<Value>>,
    /// The items fed that were read, in order, as `history` writes them; `info` finds the
    /// comments above the definitions of the program in it.
    pub(crate) history: String,
    /// The import the program started with, which is its library and so not among its items.
    library: Option<String>,
    print: Option<Rc<dyn Fn(&str)>>,
}

/// What an item fed to a session gave.
pub struct Reply {
    /// The value its statements gave; none for a definition, an import or an assignment.
    pub value: Option<Value>,
    /// The value as the `show` of its type writes it, a text quoted; for a function value, or a
    /// value that holds one, its type.
    pub shown: Option<String>,
    pub warnings: Vec<String>,
}

impl Session {
    /// Installs `libs` (`install`) and starts a program in the module `program`, its prelude run.
    pub fn new(libs: Vec<Library>) -> Result<Session, Error> {
        install(libs)?;
        let mut s = Session { prog: Program::new(), globals: Vec::new(), lexes: Vec::new(), values: Vec::new(), left: Vec::new(), left_values: Vec::new(), history: String::new(), library: None, print: None };
        let before = s.prog.snapshot();
        s.advance(&before, 0)?;
        Ok(s)
    }

    /// Reads the items of `text` as the next items of the program, checks them and runs their
    /// steps on the value the statements before gave; an error leaves the session as it was.
    pub fn feed(&mut self, text: &str) -> Result<Reply, Error> {
        let before = self.prog.snapshot();
        self.feed_after(before, text, text)
    }

    /// Where `print` writes in the items fed from now on, as `Options::print`.
    pub fn set_print(&mut self, sink: Option<Rc<dyn Fn(&str)>>) {
        self.print = sink;
    }

    /// `feed` of `(import "PATH")`, the file read again where it was read before.
    pub fn load(&mut self, path: &str) -> Result<Reply, Error> {
        let before = self.prog.snapshot();
        self.prog.forget_file(std::path::Path::new(path));
        self.feed_after(before, &format!("(import {})", crate::quoted(path)), &format!(":load {path}"))
    }

    /// `text` read after `before`; `fed` is how `history` writes it.
    fn feed_after(&mut self, before: Program, text: &str, fed: &str) -> Result<Reply, Error> {
        let r = self.prog.read(text).and_then(|_| self.advance(&before, before.passes.program.len()));
        match r {
            Ok(reply) => {
                if self.prog.passes.defaults > before.passes.defaults {
                    self.library = items_of(text).ok().and_then(|is| is.into_iter().map(|(_, i)| i).find(|i| i.starts_with("(import")));
                }
                self.history += &replayed(fed);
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
        self.prog.passes.ids.born = crate::fun::serial_now();
        let p = &self.prog.passes;
        let changed: Vec<usize> = (0..p.defs.len()).filter(|&k| before.passes.defs.get(k).is_none_or(|d| !std::sync::Arc::ptr_eq(d, &p.defs[k]))).collect();
        if changed.iter().any(|&k| k < before.passes.defs.len()) {
            crate::exec::redefined();
        }
        let names = || p.globals.clone();
        let checked = parsing(&mut names(), || p.check_new(from, &changed, before.top(), true)).map_err(Error::new)?;
        parsing(&mut names(), || crate::overlap::check(&p.defs)).map_err(Error::new)?;
        parsing(&mut names(), || crate::sums::check_defaults(&p.defs)).map_err(Error::new)?;
        self.prog.passes.program[from..].iter_mut().filter(|t| t.seq == 0).for_each(|t| t.recorded = checked.recorded.clone());
        let mut warnings = self.prog.notes()[before.notes().len()..].to_vec();
        warnings.extend(checked.warnings);
        warnings.dedup();
        let fns = checked.value.as_ref().is_some_and(holds_fn);
        let (value, text) = self.run(from, checked.value.is_some() && !fns, checked.shows)?;
        let shown = match (&checked.value, text) {
            (Some(t), _) if fns => Some(self.prog.passes.in_names(|| t.to_string())),
            (Some(t), Some(w)) if is_text(t) => Some(crate::quoted(&w)),
            (Some(_), w) => w,
            (None, _) => None,
        };
        let value = checked.value.and(value);
        Ok(Reply { value, shown, warnings })
    }

    /// Runs the top-level steps from `from` on; the value of the program's own steps, and as
    /// `shows` writes it where `write`. An error puts the values back as they were.
    fn run(&mut self, from: usize, write: bool, shows: crate::ast::Cell) -> Result<(Option<Value>, Option<String>), Error> {
        if crate::exec::every() {
            return self.run_items(from, write, shows);
        }
        let p = &self.prog.passes;
        while self.lexes.len() <= p.seqs.len() {
            self.lexes.push(Lex::new(None));
            self.values.push(None);
        }
        let regs: Vec<_> = self.lexes.iter().map(|l| l.regs().borrow().clone()).collect();
        let (globals, values) = (self.globals.clone(), self.values.clone());
        let (lexes, vals, print) = (&self.lexes, &mut self.values, self.print.clone());
        let r = with_values(&mut self.globals, || {
            parsing(&mut p.globals.clone(), || {
                with_print(print, || {
                    crate::registry::start();
                    clear_failed();
                    let env = top_env(p, &lexes[0], DEFAULT_MAX_DEPTH);
                    run_tops(p.program[from..].iter(), &env, lexes, vals)?;
                    env.lex.replace(Some(lexes[0].clone()));
                    match write {
                        true => written(&env, vals[0].as_ref(), shows),
                        false => Ok(None),
                    }
                })
            })
        });
        match r {
            Ok(w) => Ok((self.values[0].clone(), w)),
            Err(e) => {
                (self.globals, self.values) = (globals, values);
                for (l, r) in self.lexes.iter().zip(regs) {
                    *l.regs().borrow_mut() = r;
                }
                Err(e)
            }
        }
    }

    /// `run` by the code made from the IR, lowered afresh, so that the functions it calls are
    /// those defined now.
    fn run_items(&mut self, from: usize, write: bool, shows: crate::ast::Cell) -> Result<(Option<Value>, Option<String>), Error> {
        self.prog.passes.lowered = Default::default();
        self.prog.passes.made = Default::default();
        let p = &self.prog.passes;
        let globals = self.globals.clone();
        let (left, values, print) = (&self.left, &self.left_values, self.print.clone());
        let r = with_values(&mut self.globals, || {
            parsing(&mut p.globals.clone(), || {
                with_print(print, || {
                    crate::registry::start();
                    clear_failed();
                    let (left, values) = crate::exec::run_items(p, from, left, values)?;
                    let value = left.first().and_then(|l| l.value.as_ref()).and_then(|_| values.first()?.first().cloned());
                    let env = crate::eval::Run::new(p, DEFAULT_MAX_DEPTH);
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
            return Err(Error::new(format!("{item} is an item, not an expression")));
        }
        let mut p = self.prog.snapshot();
        p.forget_previous();
        let top = p.top().clone();
        let from = p.passes.program.len();
        p.read(expr)?;
        let c = &p.passes;
        let checked = parsing(&mut c.globals.clone(), || c.check_new(from, &[], &top, false)).map_err(Error::new)?;
        let last = c.program[from..].iter().rfind(|t| t.seq == 0 && (t.gives == Gives::Fn || step_kind(&t.pipe) != StepKind::Nothing));
        let ty = match last {
            Some(Top { pipe: Pipe::Var(Slot::Local(_, Holds::Fn(f, _))), gives: Gives::Fn, .. }) => f.clone(),
            Some(t) => t.pipe.cell().and_then(|c| c.ty()).or(checked.value).unwrap_or(Ty::Nothing),
            None => return Err(Error::new(format!("{item} gives no value"))),
        };
        Ok(c.in_names(|| ty.to_string()))
    }

    /// What the name `name` is: for a function its module, the comment above it in its source,
    /// its signature and its definition; for a variable its type and value.
    pub fn info(&self, name: &str) -> Result<String, Error> {
        let top = self.prog.top();
        if !name.contains('.') {
            if let Some(t) = top.fn_type(name) {
                return Ok(format!("{name} is a function variable of the statements so far\n{name}:{t}\n"));
            }
            if top.has_value(name) {
                let (t, v) = self.peek(name)?;
                return Ok(format!("{name} is a variable of the statements so far\n{name}:{t} = {v}\n"));
            }
        }
        let p = &self.prog.passes;
        let full = p.in_names(|| crate::names::with(|s| s.resolve(name))).map_err(Error::new)?;
        let Some(full) = full else { return Err(Error::new(p.did_you_mean(format!("unknown name {name}"), name, []))) };
        let (m, n) = crate::names::split(&full);
        let comment = |kind: &str| {
            let lines: String = self.comment(m, n, kind).iter().map(|l| format!("{l}\n")).collect();
            lines
        };
        if let Some(d) = p.defs.iter().rev().find(|d| !d.method && d.full() == full) {
            let (sig, def) = p.in_names(|| (crate::defs::sig_comment(d, false), crate::defs::pretty_def(d)));
            return Ok(format!("{name} is a function of module {m}\n{}# {sig}\n{def}\n", comment("(def")));
        }
        if let Some(b) = crate::builtins::builtin(&full) {
            return Ok(format!("{name} is a built-in function of module {m}\n# {}\n{}\n", b.sig.doc, b.sig.decl_full()));
        }
        if p.global(&full).is_some() {
            let (t, v) = self.peek(&full)?;
            return Ok(format!("{name} is a variable of module {m}\n{}{name}:{t} = {v}\n", comment(n)));
        }
        Err(Error::new(format!("{name} is neither a function nor a variable")))
    }

    /// The type and value of the variable `name`, read by a copy of the session.
    fn peek(&self, name: &str) -> Result<(String, String), Error> {
        let lexes = self.lexes.iter().map(|l| {
            let copy = Lex::new(None);
            *copy.regs().borrow_mut() = l.regs().borrow().clone();
            copy
        });
        let mut copy = Session { prog: self.prog.snapshot(), globals: self.globals.clone(), lexes: lexes.collect(), values: self.values.clone(), left: self.left.clone(), left_values: self.left_values.clone(), history: String::new(), library: None, print: self.print.clone() };
        copy.prog.forget_previous();
        let t = copy.type_of(name)?;
        let shown = copy.feed(name)?.shown.unwrap_or_default();
        Ok((t, shown))
    }

    /// The comment lines right above the latest item of the module `m` that starts with
    /// `kind` (`(def`, or the name of a variable it defines) and defines `n`.
    fn comment(&self, m: &str, n: &str, kind: &str) -> Vec<String> {
        let p = &self.prog.passes;
        let text = match crate::registry::installed().source(m) {
            Some(s) => s.text.to_string(),
            None if m == p.globals.space.own => self.history.clone(),
            None => {
                let file = p.globals.space.loaded.iter().rev().find(|(l, ..)| l == m).map(|(_, key, _)| key.clone());
                file.and_then(|f| std::fs::read_to_string(f).ok()).unwrap_or_default()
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
            name == n || crate::names::split(name) == (m, n)
        };
        let Some(at) = lines.iter().rposition(|l| defines(l)) else { return Vec::new() };
        let start = lines[..at].iter().rposition(|l| !l.trim_start().starts_with('#')).map_or(0, |k| k + 1);
        lines[start..at].iter().map(|l| l.trim().to_string()).collect()
    }

    /// The functions, types and variables of the module `m` (the program's own where `None`), as
    /// `--show-builtins` lists a module.
    pub fn browse(&self, m: Option<&str>) -> Result<String, Error> {
        let p = &self.prog.passes;
        let m = m.unwrap_or(&p.globals.space.own);
        if !p.in_names(|| crate::names::with(|s| s.is_loaded(m))) {
            return Err(Error::new(format!("no module {m}")));
        }
        let mut out = crate::registry::installed().module_listing(m, p);
        let vars = p.variables(m);
        if !vars.is_empty() {
            out += "# variables:\n";
            let ty = |full: &str| crate::vars::position(full).and_then(crate::vars::type_of).map(|t| t.to_string()).unwrap_or_default();
            for v in vars {
                let full = crate::names::full(m, v);
                out += &format!("{full}:{}\n", p.in_names(|| ty(&full)));
            }
        }
        Ok(out)
    }

    /// The program so far, an item a line (a definition after its signature comment), from the
    /// import it started with.
    pub fn show(&self) -> String {
        use crate::view::Item;
        let mut out: String = self.library.iter().map(|l| format!("{l}\n")).collect();
        for item in self.prog.passes.items() {
            out += &match item {
                Item::Assign { shown, value, .. } => format!("{shown} = {}\n", value.text()),
                Item::Import { path, qualified } => format!("(import {}{})\n", if qualified { "@qualified " } else { "" }, crate::quoted(path)),
                Item::Statement(s) | Item::TypeItem(s) => format!("{s}\n"),
                Item::Def { comment, pretty, .. } => format!("# {comment}\n{pretty}\n"),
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
        let mut out = p.in_names(|| crate::names::with(|s| s.written_names()));
        out.extend(self.prog.top().names().into_iter().map(|(n, _)| n));
        out.retain(|n| n.starts_with(prefix) && !n.contains('#'));
        out.sort();
        out.dedup();
        out
    }
}

/// `fed` as `history` writes it, with a line end.
fn replayed(fed: &str) -> String {
    let lines: Vec<&str> = fed.trim_end_matches('\n').lines().collect();
    let first = lines.first().map_or("", |l| l.trim());
    let one = first.starts_with(':') || !first.is_empty() && (1..lines.len()).all(|k| crate::shell::open(&lines[..k].join("\n")));
    match one {
        true => format!("{}\n", lines.join("\n")),
        false => format!(":{{\n{}\n:}}\n", lines.join("\n")),
    }
}

/// Whether a value of type `t` is a text, the type literals in quotes have.
fn is_text(t: &Ty) -> bool {
    matches!(t, Ty::Foreign(e, _) if e.ty().spelling == Some(crate::types::Spelling::Strings))
}
