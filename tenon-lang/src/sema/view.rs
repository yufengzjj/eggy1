//! Read-only views for printing: the items of a program read (a session's `show`), the bodies
//! of its functions, the names it sees, and the declarations of the installed modules.

use super::ast::{Pipe, Slot, show, show_assigned, stage};
use super::defs::{Def, pretty_def, sig_comment};
use super::program::{Compiled, Import};
use crate::host::registry::{Registry, Source};
use crate::parse::source::top_assignment;
use crate::types::traits::Core;
use crate::interp::vars::var;

/// An item of a program past the steps of the library it starts with: the types and traits of
/// its own module, then the statements, imports and functions it defines in the order read.
pub(crate) enum Item<'a> {
    /// `NAME = VALUE`: the variable's name as the program writes it there, and the value.
    Assign { shown: String, value: String },
    Import { path: &'a str, qualified: bool },
    Statement(String),
    TypeItem(String),
    /// A `def`: its signature comment and the item over several lines.
    Def { comment: String, pretty: String },
}

/// A part of a program, written with the names the program sees.
#[derive(Clone, Copy)]
pub struct Expr<'a> {
    pipe: &'a Pipe,
    names: &'a Compiled,
}

impl Expr<'_> {
    /// On one line.
    pub fn text(&self) -> String {
        self.names.in_names(|| show(self.pipe))
    }
}

impl Compiled {
    /// `f` with the names this program sees, so that names print as it writes them.
    pub(crate) fn in_names<R>(&self, f: impl FnOnce() -> R) -> R {
        crate::interp::vars::parsing(&mut self.globals.clone(), f)
    }

    /// The items past the library it starts with.
    pub(crate) fn items(&self) -> Vec<Item<'_>> {
        self.in_names(|| self.items_here())
    }

    fn items_here(&self) -> Vec<Item<'_>> {
        let from = self.defaults;
        let steps = &self.program[from..];
        let own = &self.globals.space.own;
        let types = crate::types::sums::items_of(*own).into_iter().chain(crate::types::traits::items_of(own.as_str()));
        let mut out: Vec<Item> = types.map(Item::TypeItem).collect();
        let gave = |m: &Import, j: usize| {
            j >= m.defs_from && m.defs.get(j - m.defs_from) == Some(&self.defs[j])
        };
        let imported = |j: usize| self.imports.iter().any(|m| gave(m, j));
        let mut defs = self.defs.iter().zip(&self.def_at).enumerate().skip(self.default_defs).filter(|(j, (d, _))| !imported(*j) && !d.method).map(|(_, (d, at))| (*at, d)).peekable();
        let def_item = |d: &Def| Item::Def { comment: sig_comment(d, false), pretty: pretty_def(d) };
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
                out.push(Item::Statement(shown.join(" |> ")));
                i += n;
                continue;
            }
            out.push(match &*steps[i].pipe {
                Pipe::Bind(Slot::Global(v), val, _) => {
                    let (v, defines) = (var(*v), self.defines.contains(&(from + i)));
                    let shown = match defines {
                        true => crate::parse::names::shown_defined(v.module, v.name),
                        false => v.shown(),
                    };
                    Item::Assign { shown, value: show_assigned(val) }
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
    pub fn value_type(&self) -> Option<crate::types::Ty> {
        self.value_ty.get()
    }

    /// The body of the function of full name `full`, without the last parameter it starts from.
    pub fn def_body(&self, full: &str) -> Option<Expr<'_>> {
        let pipe = self.body(full)?;
        Some(Expr { pipe, names: self })
    }

    /// The full names the name `n`, written without a module, stands for in this program.
    pub fn full_names(&self, n: &str) -> Vec<String> {
        let Some(n) = crate::sym::Sym::find(n) else { return Vec::new() };
        self.in_names(|| crate::parse::names::with(|s| s.candidates(n).iter().map(crate::sym::Full::to_string).collect()))
    }

    /// The variable of full name `full` where this program defines it.
    pub fn global(&self, full: &str) -> Option<crate::host::registry::Global> {
        let at = || crate::sym::Full::find(full).and_then(crate::interp::vars::position).filter(|i| crate::interp::vars::is_defined(*i));
        self.in_names(at).map(|i| crate::host::registry::Global(crate::host::registry::GlobalAt::Var(i)))
    }

    /// The names of the variables of the module `m` this program defines, in the order they
    /// were first defined.
    pub fn variables(&self, m: &str) -> Vec<&'static str> {
        let vars = || crate::interp::vars::defined_vars().into_iter().filter(|v| v.module == m);
        self.in_names(|| vars().map(|v| v.name.as_str()).collect())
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
        let opened = |m: &str| self.opened().iter().any(|o| *o == m);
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
        for t in crate::types::foreign_types().iter().filter(|t| t.module == m) {
            out += &format!("# {}\n{}\n", t.doc, t.decl());
        }
        for d in c.in_names(|| crate::parse::names::with(|s| crate::sym::Sym::find(m).map_or_else(Vec::new, |m| s.declarations_of(m)))) {
            out += &format!("{d}\n");
        }
        for s in crate::host::builtins::all().iter().filter(|s| s.module == m) {
            out += &format!("# {}\n{}\n", s.doc, s.decl_full());
        }
        let items = || {
            [crate::sym::Sym::find(m).map_or_else(Vec::new, crate::types::sums::items_of), crate::types::traits::items_of(m)].concat()
        };
        for item in c.in_names(items) {
            out += &format!("{item}\n");
        }
        let has = |role: Core| crate::types::traits::core(role).is_some_and(|t| t.module == m);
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
        Pipe::Seq(ps) => std::iter::once(lead(&ps[0], false)).chain(ps[1..].iter().map(stage)).collect::<Vec<_>>().join(" |> "),
        _ => format!("({s})"),
    }
}
