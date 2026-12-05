//! Read-only views for printing: the items of a program read, the names it sees, and the
//! declarations of the installed modules.

use super::ast::{Fun, Lit, Pipe, Slot, pretty, show, show_assigned, stage};
use super::defs::{Def, pretty_def, show_def, sig_comment};
use super::program::{Compiled, Import};
use super::registry::{Registry, Source};
use super::source::{Program, top_assignment};
use super::traits::Core;
use super::vars::var;

/// An item of a program past the steps of the library it starts with: the types and traits of
/// its own module, then the statements, imports and functions it defines in the order read.
pub enum Item<'a> {
    /// `NAME = VALUE`: the variable's full name, its name as the program writes it there, and
    /// whether the item defines it rather than assigns it.
    Assign { full: String, shown: String, defines: bool, value: Expr<'a> },
    Import { path: &'a str, qualified: bool },
    Statement(String),
    TypeItem(String),
    /// A `def`: its signature comment, the item over several lines and on one line.
    Def { comment: String, pretty: String, one_line: String },
}

/// A part of a program, written with the names the program sees.
#[derive(Clone, Copy)]
pub struct Expr<'a> {
    pipe: &'a Pipe,
    assigned: bool,
    names: &'a Compiled,
}

impl<'a> Expr<'a> {
    /// The number it is where it is a number written.
    pub fn word(&self) -> Option<u64> {
        match self.pipe {
            Pipe::Lit(Lit::Word(n)) => Some(*n),
            _ => None,
        }
    }

    /// The arguments where it is a call of the built-in function of full name `full`.
    pub fn call_of(&self, full: &str) -> Option<Vec<Expr<'a>>> {
        match self.pipe {
            Pipe::App(Fun::Builtin(b), args) if super::names::is_full(full, b.module, b.name) => {
                Some(args.iter().map(|pipe| Expr { pipe, ..*self }).collect())
            }
            _ => None,
        }
    }

    /// On one line.
    pub fn text(&self) -> String {
        let shown = if self.assigned { show_assigned } else { show };
        self.names.in_names(|| shown(self.pipe))
    }

    /// Over several lines, each about 100 columns at most.
    pub fn pretty(&self) -> String {
        self.names.in_names(|| pretty(self.pipe))
    }
}

impl Compiled {
    /// `f` with the names this program sees, so that names print as it writes them.
    pub(crate) fn in_names<R>(&self, f: impl FnOnce() -> R) -> R {
        super::vars::parsing(&mut self.globals.clone(), f)
    }

    /// The items past the library it starts with, or past `Program::show_from_here`.
    pub fn items(&self) -> Vec<Item<'_>> {
        self.in_names(|| self.items_here())
    }

    fn items_here(&self) -> Vec<Item<'_>> {
        let from = self.shown_from;
        let steps = &self.program[from..];
        let own = &self.globals.space.own;
        let types = super::sums::items_of(own).into_iter().chain(super::traits::items_of(own));
        let mut out: Vec<Item> = types.map(Item::TypeItem).collect();
        let gave = |m: &Import, j: usize| {
            j >= m.defs_from && m.defs.get(j - m.defs_from) == Some(&self.defs[j])
        };
        let imported = |j: usize| self.imports.iter().any(|m| gave(m, j));
        let mut defs = self.defs.iter().zip(&self.def_at).enumerate().skip(self.default_defs).filter(|(j, (d, _))| !imported(*j) && !d.method).map(|(_, (d, at))| (*at, d)).peekable();
        let def_item = |d: &Def| Item::Def { comment: sig_comment(d, false), pretty: pretty_def(d), one_line: show_def(d) };
        let mut imports = self.imports.iter().filter(|m| m.steps.start >= from).peekable();
        let mut i = 0;
        while i < steps.len() {
            while let Some((_, d)) = defs.next_if(|(at, _)| *at <= from + i) {
                out.push(def_item(d));
            }
            if let Some(m) = imports.next_if(|m| m.steps.start <= from + i) {
                out.push(import_item(m));
                i = i.max(m.steps.end - from);
                continue;
            }
            let n = 1 + steps[i + 1..].iter().take_while(|t| t.joins).count();
            if n > 1 {
                let shown: Vec<String> = steps[i..i + n].iter().enumerate().map(|(k, t)| if k == 0 { lead(&t.pipe, false) } else { stage(&t.pipe) }).collect();
                out.push(Item::Statement(shown.join(" | ")));
                i += n;
                continue;
            }
            out.push(match &steps[i].pipe {
                Pipe::Bind(Slot::Global(v), val, _) => {
                    let (v, defines) = (var(*v), self.defines.contains(&(from + i)));
                    let shown = match defines {
                        true => super::names::shown_defined(v.module, v.name),
                        false => v.shown(),
                    };
                    let value = Expr { pipe: val, assigned: true, names: self };
                    Item::Assign { full: v.full(), shown, defines, value }
                }
                p => Item::Statement(lead(p, true)),
            });
            i += 1;
        }
        out.extend(imports.map(import_item));
        out.extend(defs.map(|(_, d)| def_item(d)));
        out
    }

    /// The type of the value the program gives, which the check decides.
    pub fn value_type(&self) -> Option<super::types::Ty> {
        self.value_ty.get()
    }

    /// The body of the function of full name `full`, without the last parameter it starts from.
    pub fn def_body(&self, full: &str) -> Option<Expr<'_>> {
        let pipe = self.body(full)?;
        Some(Expr { pipe, assigned: false, names: self })
    }

    /// The full names the name `n`, written without a module, stands for in this program.
    pub fn full_names(&self, n: &str) -> Vec<String> {
        self.in_names(|| super::names::with(|s| s.candidates(n)))
    }

    /// The variable of full name `full` where this program defines it.
    pub fn global(&self, full: &str) -> Option<super::registry::Global> {
        let at = || super::vars::position(full).filter(|i| super::vars::is_defined(*i));
        self.in_names(at).map(|i| super::registry::Global(super::registry::GlobalAt::Var(i)))
    }

    /// The names of the variables of the module `m` this program defines, in the order they
    /// were first defined.
    pub fn variables(&self, m: &str) -> Vec<&'static str> {
        let vars = || super::vars::defined_vars().into_iter().filter(|v| v.module == m);
        self.in_names(|| vars().map(|v| v.name).collect())
    }

    /// The error `said` about the unknown name `n`, with where this program could find it, or
    /// the nearest of `known` it may be a typo of.
    pub fn did_you_mean<'k>(
        &self,
        said: String,
        n: &str,
        known: impl IntoIterator<Item = &'k str>,
    ) -> String {
        self.in_names(|| super::warn::unknown(said, n, known))
    }

    /// The comment `--show-builtins` writes for each function this program defines in a module
    /// `keep` accepts, with its full name.
    pub fn def_signatures(&self, keep: impl Fn(&str) -> bool) -> Vec<String> {
        let defs = self.defs.iter().filter(|d| keep(&d.module) && !d.method);
        defs.map(|d| sig_comment(d, true)).collect()
    }
}

fn import_item(m: &Import) -> Item<'_> {
    Item::Import { path: &m.path, qualified: m.qualified }
}

impl Program {
    /// The items `Compiled::items` gives start at the next one read.
    pub fn show_from_here(&mut self) {
        self.passes.shown_from = self.passes.program.len();
    }
}

/// A registered module: its name, the line its library describes it by, and whether every
/// program opens it.
pub struct Module {
    pub name: &'static str,
    pub about: &'static str,
    pub opened: bool,
}

impl Registry {
    /// The registered modules: those every program opens, in that order, then the others.
    pub fn modules(&self) -> Vec<Module> {
        let opened = |m: &str| self.opened().contains(&m);
        let module =
            |s: &Source| Module { name: s.module, about: s.about, opened: opened(s.module) };
        let first = self.opened().iter().filter_map(|m| self.source(m));
        let rest = self.sources().iter().filter(|s| !opened(s.module));
        first.chain(rest).map(module).collect()
    }

    /// The declarations of the module `m`, each after its description, in the order of its
    /// source, the foreign types first, then the functions `c` defines in it.
    pub fn module_listing(&self, m: &str, c: &Compiled) -> String {
        let mut out = String::new();
        for t in super::types::foreign_types().iter().filter(|t| t.module == m) {
            out += &format!("# {}\n{}\n", t.doc, t.decl());
        }
        for s in super::builtins::all().iter().filter(|s| s.module == m) {
            out += &format!("# {}\n{}\n", s.doc, s.decl_full());
        }
        let items = || {
            [super::sums::items_of(m), super::traits::items_of(m)].concat()
        };
        for item in c.in_names(items) {
            out += &format!("{item}\n");
        }
        let has = |role: Core| super::traits::core(role).module == m;
        if has(Core::Eq) {
            out += "# a rule: a tuple has eq and ord where the type of each position has them, \
                    compared position by position, ordered by the first position that differs\n";
        }
        if has(Core::Show) {
            out += "# a rule: a tuple has show where the type of each position has it, written \
                    (a, b, ...)\n";
        }
        let defs = c.def_signatures(|d| d == m);
        if !defs.is_empty() {
            out += "# defined by def:\n";
            defs.iter().for_each(|d| out += &format!("{d}\n"));
        }
        out
    }
}

/// The first step of a statement, written as a stage or, `alone`, as the whole statement: a
/// binding of a local variable that would read as `NAME = VALUE`, a global, in parentheses.
fn lead(p: &Pipe, alone: bool) -> String {
    let s = if alone { show(p) } else { stage(p) };
    match p {
        _ if top_assignment(&s).is_none() => s,
        Pipe::Seq(ps) => std::iter::once(lead(&ps[0], false)).chain(ps[1..].iter().map(stage)).collect::<Vec<_>>().join(" | "),
        _ => format!("({s})"),
    }
}
