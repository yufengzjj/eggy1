//! The `--passes` spec: its items (`key=value`, `off=`, `pre=`, `polish=a,b`, `pipeline=P`,
//! `file=PATH`, definitions), written as the program source they stand for, and the
//! `--passes` form of a program read back.

use crate::lang::Program;
use crate::lang::ast::Lit;
use crate::lang::ast::{Pipe, Slot, pretty, show, show_assigned};
use crate::lang::defs::{pretty_def, show_def, sig_comment};
use crate::lang::lexer::{code_part, quoted};
use crate::lang::source::{is_name, top_assignment};
use crate::lang::vars::{var, var_names};
use crate::passes::{DEFAULT, Passes};
use crate::schedule::{RULESETS, STEPS, Step};
use std::fmt;

/// The items `NAME=P` that define a function of `mba.pipe` without parameters again, `(def
/// (DEF) P)`, by `NAME` and the full name `DEF`.
pub const PIPELINES: [(&str, &str); 5] = [("pipeline", "mba.pipeline"), ("prepass", "mba.prepass_steps"), ("polish", "mba.polish_steps"), ("rewrite", "mba.rewrite"), ("simba", "mba.simba_steps")];

/// The full name of the variable `key` of `mba` or a module of the language, as an item
/// `key=value` assigns it; `key` itself where it names its module, or where no module has it
/// (a variable of the program); an error where it names a function.
fn variable(key: &str) -> Result<String, String> {
    if key.contains('.') {
        return Ok(key.to_string());
    }
    let found = crate::lang::names::with(|s| s.candidates(key));
    match found.iter().find(|f| crate::lang::vars::position(f).is_some()) {
        Some(f) => Ok(f.clone()),
        None if found.is_empty() => Ok(key.to_string()),
        None => Err(format!("{key} names a function or a definition, not a variable")),
    }
}

/// The switches `mba.use_NAME` of the passes, by position and `NAME`, in the order `mba.pipe`
/// defines them.
pub(crate) fn switches() -> Vec<(usize, &'static str)> {
    let mut out: Vec<(usize, &str)> = var_names().into_iter().filter_map(|n| Some((crate::lang::vars::position(&format!("mba.{n}"))?, n.strip_prefix("use_")?))).collect();
    out.sort_unstable();
    out.dedup();
    out
}

/// A change of the egglog schedule a `schedule` item makes.
pub type ScheduleEdit = Box<dyn Fn(&mut Vec<(Step, &'static str)>)>;

/// The items of `spec`: separated by `;`, or by white space before a `key=`, `NAME =`
/// or `(def`, `(extern` or `(import` outside parentheses that does not follow a `|` (so `prepass=a | split_runs=4 | b`
/// is one item); `#` starts a comment to the end of the line.
fn items(spec: &str) -> Vec<String> {
    let spec: String = spec.lines().map(code_part).collect::<Vec<_>>().join("\n");
    let mut items: Vec<String> = Vec::new();
    let (mut depth, mut cur, mut fresh, mut after_bar) = (0i32, String::new(), true, false);
    let (mut in_str, mut esc) = (false, false);
    let mut chunks = Vec::new();
    for c in spec.chars() {
        match c {
            _ if esc => esc = false,
            '\\' if in_str => esc = true,
            '"' => in_str = !in_str,
            '(' if !in_str => depth += 1,
            ')' if !in_str => depth -= 1,
            _ => {}
        }
        if depth == 0 && !in_str && (c.is_whitespace() || c == ';') {
            chunks.push((std::mem::take(&mut cur), c == ';'));
        } else {
            cur.push(c);
        }
    }
    chunks.push((cur, false));
    chunks.retain(|(c, ends)| !c.is_empty() || *ends);
    let spaced: Vec<bool> = (0..chunks.len()).map(|k| is_name(&chunks[k].0) && chunks.get(k + 1).is_some_and(|(c, _)| c == "=")).collect();
    for (k, (chunk, ends)) in chunks.into_iter().enumerate() {
        if !chunk.is_empty() {
            let key: String = chunk.chars().take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '/' || *c == '.').collect();
            let def = ["(def", "(extern", "(import"].iter().any(|s| chunk.starts_with(s));
            let starts = def || spaced[k] || !key.is_empty() && ["=", "+=", "-="].iter().any(|op| chunk[key.len()..].starts_with(op));
            let bar = chunk.ends_with('|');
            match items.last_mut() {
                Some(last) if !fresh && (!starts || after_bar) => *last = format!("{last} {chunk}"),
                _ => items.push(chunk),
            }
            fresh = def;
            after_bar = bar;
        }
        fresh |= ends;
        after_bar &= !ends;
    }
    items
}

/// The program source the items of `spec` stand for, one item a line or form, and the changes
/// its `schedule` items make. The names of `PIPELINES` take a pipeline, `(def (DEF g) g | P)`, and
/// `polish` also a list of polish pass names (`polish`); `file=PATH` is `(import "PATH")`; `off`, `pre` and `schedule` take lists of
/// names separated by `,`, also as `key+=names` and `key-=names` (`pre` the switches `pre_NAME`
/// by `NAME`, `schedule` the steps `run:`, `once:` or `sat:` and a ruleset); any other key is a
/// variable that exists, assigned. Definitions and `NAME = VALUE` with spaces around `=` are
/// items of the source as they are. Names are read as a program after `(import "mba")` sees
/// them.
pub fn translate(spec: &str) -> Result<(String, Vec<ScheduleEdit>), String> {
    crate::passes::with_mba(|| translate_items(spec))
}

fn translate_items(spec: &str) -> Result<(String, Vec<ScheduleEdit>), String> {
    let mut out = String::new();
    let mut edits: Vec<ScheduleEdit> = Vec::new();
    let mut line = |s: &str| {
        out.push_str(s);
        out.push('\n');
    };
    let mut named: Vec<String> = Vec::new();
    for item in items(spec) {
        let item = item.as_str();
        if item.starts_with('(') {
            named.extend(defined_name(item));
            line(item);
            continue;
        }
        if let Some((n, _)) = top_assignment(item).filter(|(n, _)| item[n.len()..].starts_with(char::is_whitespace)) {
            named.push(n.to_string());
            line(&item.replace(['\n', '\r'], " "));
            continue;
        }
        let g = last_name(&named, item);
        if let Some(path) = item.strip_prefix("file=") {
            line(&format!("(import {})", quoted(path)));
            continue;
        }
        if let Some(val) = item.strip_prefix("polish=") {
            let names: Vec<&str> = val.split(',').filter(|s| !s.is_empty()).collect();
            let all_polish = names.iter().all(|n| crate::linear_mba::POLISH.iter().any(|(m, _)| m == n));
            match all_polish {
                true => line(&format!("(def (mba.polish_steps {g}) {g} | {})", polish(&names))),
                false => line(&format!("(def (mba.polish_steps {g}) {g} | {val})")),
            }
            continue;
        }
        if let Some((name, val)) = item.split_once('=') {
            if let Some((_, def)) = PIPELINES.iter().find(|(n, _)| *n == name) {
                line(&format!("(def ({def} {g}) {g} | {val})"));
                continue;
            }
        }
        let (key, op, val) = ["+=", "-=", "="]
            .iter()
            .find_map(|op| item.split_once(op).map(|(k, v)| (k, *op, v)))
            .ok_or_else(|| format!("expected key=value: {item}"))?;
        let names = |known: &[&'static str]| -> Result<Vec<&'static str>, String> {
            let unknown = |n: &str| crate::lang::warn::unknown(format!("unknown {key} name {n}"), n, known.iter().copied());
            val.split(',').filter(|s| !s.is_empty()).map(|n| known.iter().find(|k| **k == n).copied().ok_or_else(|| unknown(n))).collect()
        };
        // `pre=a,b` sets the switches `pre_a`, `pre_b` to 1 and the other `pre_*` to 0.
        if key == "pre" {
            let all: Vec<&'static str> = var_names().into_iter().filter_map(|n| n.strip_prefix("pre_")).collect();
            let ns = names(&all)?;
            let set: Vec<(&str, bool)> = match op {
                "=" => all.iter().map(|n| (*n, ns.contains(n))).collect(),
                _ => ns.iter().map(|n| (*n, op == "+=")).collect(),
            };
            for (n, on) in set {
                line(&format!("{} = {}", variable(&format!("pre_{n}"))?, u8::from(on)));
            }
            continue;
        }
        // `off=a,b` sets the switches `use_a`, `use_b` to 0 and the other `use_*` to 1.
        if key == "off" {
            let all: Vec<&'static str> = switches().into_iter().map(|(_, n)| n).collect();
            let ns = names(&all)?;
            let set: Vec<(&str, bool)> = match op {
                "=" => all.iter().map(|n| (*n, !ns.contains(n))).collect(),
                _ => ns.iter().map(|n| (*n, op == "-=")).collect(),
            };
            for (n, on) in set {
                line(&format!("{} = {}", variable(&format!("use_{n}"))?, u8::from(on)));
            }
            continue;
        }
        if key == "schedule" {
            let steps = val
                .split(',')
                .filter(|s| !s.is_empty())
                .map(|s| {
                    let (kind, rs) = s.split_once(':').ok_or_else(|| format!("expected run:, once: or sat: and a ruleset: {s}"))?;
                    let step = STEPS.iter().find(|(_, k)| *k == kind).ok_or_else(|| format!("unknown step kind {kind}; known: run once sat"))?.0;
                    let rs = RULESETS.iter().find(|r| **r == rs).ok_or_else(|| format!("unknown ruleset {rs}; known: {}", RULESETS.join(",")))?;
                    Ok((step, *rs))
                })
                .collect::<Result<Vec<_>, String>>()?;
            edits.push(match op {
                "=" => Box::new(move |s: &mut Vec<_>| *s = steps.clone()),
                "+=" => Box::new(move |s: &mut Vec<_>| s.extend(steps.iter().copied())),
                _ => Box::new(move |s: &mut Vec<_>| s.retain(|x| !steps.contains(x))),
            });
            continue;
        }
        if op != "=" {
            return Err(format!("{key} is not a list: {item}"));
        }
        let val = val.replace(['\n', '\r'], " ");
        // `time_limit` holds a deadline; the item gives the milliseconds from when it runs.
        let var = variable(key).map_err(|e| format!("{key} = {val}: {e}"))?;
        match var.as_str() {
            crate::builtin_passes::TIME_LIMIT => line(&format!("{var} = clock + ({val})")),
            _ => line(&format!("{var} = {val}")),
        }
    }
    Ok((out, edits))
}

impl Passes {
    /// The program `(import "mba")` changed by the `--passes` items of `spec` (`translate`).
    pub fn parse(spec: &str) -> Result<Passes, String> {
        Passes::parse_noting(spec).map(|(p, _)| p)
    }

    /// `parse`, and the warnings of reading it (`Program::finish`).
    pub fn parse_noting(spec: &str) -> Result<(Passes, Vec<String>), String> {
        crate::install();
        if spec.trim().is_empty() {
            return Ok((DEFAULT.0.clone(), Vec::new()));
        }
        let (source, schedule) = translate(spec)?;
        let mut prog = Program::new();
        prog.read("(import \"mba\")").map_err(|e| e.to_string())?;
        prog.read(&source).map_err(|e| e.to_string())?;
        let (compiled, warnings) = prog.finish().map_err(|e| e.to_string())?;
        let mut p = Passes::new(compiled);
        schedule.into_iter().for_each(|edit| edit(&mut p.schedule));
        Ok((p, warnings))
    }
}

/// The name a definition item `item` defines: `NAME` of `(def [@ATTR ...] (NAME ...) ...)`.
fn defined_name(item: &str) -> Option<String> {
    let rest = item.strip_prefix("(def")?.trim_start();
    let rest = rest.split('(').nth(1)?;
    rest.split(|c: char| c.is_whitespace() || c == ')').next().map(str::to_string)
}

/// The name of the last parameter of a pipeline item's definition: `g`, or `g1`, `g2`, ...
/// where an earlier item or a module seen defines that name, or the item writes it.
fn last_name(named: &[String], item: &str) -> String {
    let written: Vec<&str> = item.split(|c: char| !(c.is_alphanumeric() || c == '_')).collect();
    (0..).map(|i| if i == 0 { "g".to_string() } else { format!("g{i}") }).find(|n| !named.contains(n) && !written.contains(&n.as_str()) && crate::lang::names::with(|s| s.candidates(n)).is_empty()).unwrap()
}

/// The polish `polish=a,b,...` writes: the polish passes `names` in turn, each kept when
/// smaller, repeated while a round makes it smaller, at most `polish_wins` rounds, as the default in `mba.pipe`,
/// with the functions it gives them.
pub fn polish(names: &[&str]) -> String {
    let step = |n: &&str| {
        let call = match *n {
            "join_constants" | "join_linear" => format!("(polish_{n} polish_lims rewrite)"),
            "recombine" => format!("(polish_{n} lowbits_lims rewrite)"),
            "over_const_bitwise" | "over_shared_bitwise" => format!("(polish_{n} (rebuild rewrite))"),
            "over_products" => format!("(polish_{n} lowbits_lims (rebuild rewrite))"),
            "shift_cases" => format!("(polish_{n} polish_lims (rebuild rewrite))"),
            "decompose" => format!("(polish_{n} dec_lims)"),
            _ => format!("polish_{n}"),
        };
        let run = format!("{call} | drop_identities");
        let run = if *n == "join_linear" { format!("(semi_leaves = 2 | {run})") } else { format!("({run})") };
        format!("(smaller \"polish_{n}\" {run})")
    };
    let steps: Vec<String> = names.iter().map(step).collect();
    let steps = steps.join("
  | ");
    format!("(scope (rewrites = (counter polish_rewrites rewrites)\n  | (repeat_smaller polish_wins\n  ({steps}))))")
}

/// The spec `Passes::parse` reads back to these passes: the top-level steps from `shown_from`
/// on as `--passes` items, the functions defined past `mba`, the pipelines; `{:#}` puts
/// each pipeline on its own lines.
/// `ms` where `val` is `clock + ms`, as `time_limit=MS` writes it.
fn from_clock(val: &Pipe) -> Option<&Pipe> {
    match val {
        Pipe::App(crate::lang::ast::Fun::Builtin(p), args) if p.name == "+" && matches!(&args[..], [Pipe::App(crate::lang::ast::Fun::Builtin(b), a), _] if b.name == "clock" && a.is_empty()) => Some(&args[1]),
        _ => None,
    }
}

/// `m` as a `--passes` item: `file=PATH`, or the form `(import ...)` where the path does not
/// fit an item or the import is `@qualified`.
fn write_import(f: &mut fmt::Formatter, m: &crate::lang::Import) -> fmt::Result {
    let plain = !m.qualified && !m.path.is_empty() && !m.path.contains(|c: char| c.is_whitespace() || ";#\"()".contains(c));
    match plain {
        true => write!(f, " file={}", m.path),
        false => write!(f, " (import {}{})", if m.qualified { "@qualified " } else { "" }, quoted(&m.path)),
    }
}

impl fmt::Display for Passes {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        crate::lang::vars::parsing(&mut self.globals.clone(), || self.write_spec(f))
    }
}

impl Passes {
    fn write_spec(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let steps: Vec<String> = self.schedule.iter().map(|(s, rs)| format!("{}:{rs}", STEPS.iter().find(|(k, _)| k == s).unwrap().1)).collect();
        write!(f, "schedule={}", steps.join(","))?;
        let spec: Vec<&Pipe> = self.program[self.shown_from..].iter().map(|t| &t.pipe).collect();
        let mut imports = self.imports.iter().filter(|m| m.steps.start >= self.shown_from).peekable();
        let sw = switches();
        let mut i = 0;
        while i < spec.len() {
            if let Some(m) = imports.next_if(|m| m.steps.start <= self.shown_from + i) {
                write_import(f, m)?;
                i = i.max(m.steps.end - self.shown_from);
                continue;
            }
            // The switches `off=`, `off+=` and `off-=` set: every `use_*` in order, or a run of
            // them set to 0 or to 1.
            let switch = |k: usize| match spec.get(k) {
                Some(Pipe::Bind(Slot::Global(v), val, _)) if !self.defines.contains(&(self.shown_from + k)) => match (sw.iter().position(|(p, _)| p == v), &**val) {
                    (Some(j), Pipe::Lit(Lit::Word(on @ (0 | 1)))) => Some((j, *on == 1)),
                    _ => None,
                },
                _ => None,
            };
            if !sw.is_empty() && (0..sw.len()).all(|j| switch(i + j).is_some_and(|(v, _)| v == j)) {
                let off: Vec<&str> = (0..sw.len()).filter(|j| switch(i + j).is_some_and(|(_, on)| !on)).map(|j| sw[j].1).collect();
                write!(f, " off={}", off.join(","))?;
                i += sw.len();
                continue;
            }
            if let Some((_, on)) = switch(i) {
                let mut ns = Vec::new();
                while let Some((v, _)) = switch(i).filter(|(_, o)| *o == on) {
                    ns.push(sw[v].1);
                    i += 1;
                }
                write!(f, " off{}={}", if on { "-" } else { "+" }, ns.join(","))?;
                continue;
            }
            match spec[i] {
                Pipe::Bind(Slot::Global(v), val, _) if self.defines.contains(&(self.shown_from + i)) => {
                    let v = var(*v);
                    write!(f, " {} = {}", crate::lang::names::shown_defined(v.module, v.name), show_assigned(val))?
                }
                Pipe::Bind(Slot::Global(v), val, _) if var(*v).full() == crate::builtin_passes::TIME_LIMIT && let Some(ms) = from_clock(val) => write!(f, " time_limit={}", show_assigned(ms))?,
                Pipe::Bind(Slot::Global(v), val, _) => write!(f, " {}={}", var(*v).shown(), show_assigned(val))?,
                p => write!(f, " {}", show(p))?,
            }
            i += 1;
        }
        imports.try_for_each(|m| write_import(f, m))?;
        let show = if f.alternate() { pretty } else { show };
        let sep = if f.alternate() { "\n" } else { " " };
        for t in crate::lang::sums::items_of(&self.globals.space.own).into_iter().chain(crate::lang::traits::items_of(&self.globals.space.own)) {
            write!(f, "{sep}{t}")?;
        }
        let imported = |j: usize| self.imports.iter().any(|m| j >= m.defs_from && m.defs.get(j - m.defs_from) == Some(&self.defs[j]));
        for (j, d) in self.defs.iter().enumerate().skip(self.default_defs) {
            if imported(j) || d.method {
                continue;
            }
            if f.alternate() {
                write!(f, "\n# {}\n{}", sig_comment(d, false), pretty_def(d))?;
            } else {
                write!(f, " {}", show_def(d))?;
            }
        }
        for (name, def) in PIPELINES {
            if let Some(p) = self.body(def) {
                write!(f, "{sep}{name}={}", show(p))?;
            }
        }
        Ok(())
    }
}
