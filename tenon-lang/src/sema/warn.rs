//! Warnings about parts of the pipelines that do nothing.

use super::ast::{Pipe, Slot, show};
use super::defs::show_def;
use super::program::Compiled;
use crate::sym::{Name, Sym};
use crate::interp::vars::{parsing, var, var_names};

impl Compiled {
    /// Parts of the pipelines that do nothing, given what each function's body uses (`uses`): a
    /// value variable never read in its pipeline or bound again before any read on every path, a
    /// global variable assigned at the end of its sequence, and one assigned again in its
    /// sequence before any read of it or any other step.
    pub(crate) fn warnings_of(&self, all: &[(String, super::check::Uses)]) -> Vec<String> {
        parsing(&mut self.globals.clone(), || self.warnings_here(all))
    }

    /// The warnings of the steps and functions a session read last (`Compiled::check_new`):
    /// `tops` by sequence, `defs` by name; no variable is reported as never read.
    pub(crate) fn warnings_new(&self, tops: &[(String, super::check::Uses)], defs: &[(String, super::check::Uses)]) -> Vec<String> {
        let mut out = Vec::new();
        parsing(&mut self.globals.clone(), || {
            let globals = var_names();
            self.seq_warnings(tops, &mut out);
            self.def_warnings(defs, &globals, &mut out);
        });
        out
    }

    fn seq_warnings(&self, tops: &[(String, super::check::Uses)], out: &mut Vec<String>) {
        for (name, top) in tops {
            let at = |w: String| if name.is_empty() { w } else { format!("{name}: {w}") };
            out.extend(top.dropped_steps().iter().map(|v| at(format!("{v} does not read the previous step's output, which is dropped"))));
            out.extend(top.idle_cases.iter().map(|c| at(format!("the branch _ of case covers no tag: {c}"))));
            out.extend(top.idle_value.iter().map(|v| at(format!("{v} gives a value nobody reads"))));
        }
    }

    fn def_warnings(&self, defs: &[(String, super::check::Uses)], globals: &[&str], out: &mut Vec<String>) {
        let mut last: crate::hash::FastMap<Sym, Option<&super::defs::Def>> = defs.iter().filter_map(|(n, _)| Sym::find(n)).map(|n| (n, None)).collect();
        for d in self.defs.iter().rev() {
            if let Some(e @ None) = last.get_mut(&d.name) {
                *e = Some(d);
            }
        }
        let spelled = std::cell::OnceCell::new();
        for (name, uses) in defs {
            let reads: rustc_hash::FxHashSet<&Name> = uses.reads.iter().collect();
            let mut unread: Vec<&Name> = uses.bound.iter().filter(|r| !reads.contains(r) && (!r.is_fresh() || crate::types::sums::branch_local(**r))).collect();
            unread.dedup();
            out.extend(unread.into_iter().map(|r| format!("{name}: {} {} is bound and never read", uses.kind(*r), r.written())));
            out.extend(uses.idle_cases.iter().map(|c| format!("{name}: the branch _ of case covers no tag: {c}")));
            let own = |r: &&Name| !r.is_fresh() || crate::types::sums::branch_local(**r);
            let mut dead: Vec<&Name> = Vec::new();
            let mut seen: rustc_hash::FxHashSet<std::borrow::Cow<'static, str>> = Default::default();
            for r in uses.dead.iter().filter(own) {
                if seen.insert(r.written()) {
                    dead.push(r);
                }
            }
            out.extend(dead.iter().map(|r| {
                let (kind, r) = (uses.kind(**r), r.written());
                format!("{name}: {kind} {r} is bound again before its value is read")
            }));
            out.extend(uses.idle_assign.iter().map(|t| format!("{name}: {} {t} is bound and never read", uses.kind_text(t))));
            out.extend(uses.reassigned.iter().map(|v| format!("{name}: {v} is assigned again before anything reads it")));
            out.extend(uses.dropped_steps().iter().map(|v| format!("{name}: {v} does not read the previous step's output, which is dropped")));
            let params = Sym::find(name).and_then(|n| last[&n]).map_or_else(Vec::new, |d| d.bound());
            let locals = uses.bound.iter().filter(|r| !params.iter().any(|p| **r == *p) && own(r));
            let mut locals: Vec<(std::borrow::Cow<str>, &Name)> = locals.map(|r| (r.written(), r)).collect();
            locals.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.to_string().cmp(&b.1.to_string())));
            locals.dedup_by(|a, b| a.0 == b.0);
            for (r, bound) in locals {
                let (r, globals) = (Spelled::of(&r), spelled.get_or_init(|| spelled_all(globals)));
                if let Some(g) = globals.iter().find(|g| typo_distance(r, **g).is_some()) {
                    let kind = uses.kind(*bound);
                    let new = format!("{kind} {} is a new local variable", r.text);
                    out.push(format!("{name}: {new}; did you mean {}?", g.text));
                }
            }
        }
    }

    fn warnings_here(&self, all: &[(String, super::check::Uses)]) -> Vec<String> {
        let mut out = Vec::new();
        let globals = var_names();
        let tops = self.seqs.len() + 1;
        self.seq_warnings(&all[..tops], &mut out);
        self.def_warnings(&all[tops..], &globals, &mut out);
        let unread = self.unread_globals();
        let skip: rustc_hash::FxHashSet<&str> = unread.iter().map(String::as_str).collect();
        let globals = spelled_all(&globals);
        let known = |n: &str| {
            let r = Spelled::of(n);
            globals.iter().filter(|g| g.text != n && !skip.contains(g.text) && typo_distance(r, **g).is_some()).map(|g| g.text).collect::<Vec<_>>()
        };
        out.extend(unread.iter().map(|n| unknown(format!("{n} is defined and never read"), n, known(n))));
        out
    }

    /// The variables of the program's own module that no pipeline or top-level step reads, as
    /// the program writes them.
    pub(crate) fn unread_globals(&self) -> Vec<String> {
        let own = &self.globals.space.own;
        let defined: Vec<usize> = self.globals.vars[self.default_globals..].iter().copied().filter(|i| var(*i).module == *own).collect();
        if defined.is_empty() {
            return Vec::new();
        }
        let mut text: Vec<String> = self.program.iter().map(|t| if let Pipe::Bind(Slot::Global(_), v, _) = &*t.pipe { show(v) } else { show(&t.pipe) }).collect();
        text.extend(self.defs.iter().map(|d| show_def(d)));
        let words: rustc_hash::FxHashSet<&str> = text.iter().flat_map(|t| t.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.'))).collect();
        defined.into_iter().map(|i| var(i).shown()).filter(|n| !words.contains(n.as_str())).collect()
    }
}

/// A name and the characters it has, by a hash of 128 bits.
#[derive(Clone, Copy)]
struct Spelled<'a> {
    text: &'a str,
    chars: u128,
}

impl<'a> Spelled<'a> {
    fn of(text: &'a str) -> Spelled<'a> {
        Spelled { text, chars: text.chars().fold(0, |m, c| m | 1 << (c as u32 % 128)) }
    }
}

fn spelled_all<'a>(names: &[&'a str]) -> Vec<Spelled<'a>> {
    names.iter().map(|n| Spelled::of(n)).collect()
}

/// The error `said` about the unknown name `n`, with the module that has it where the program
/// does not open it (`names::Space::hint`), else `; did you mean X?` for the nearest of `known`
/// it may be a typo of.
pub fn unknown<'k>(said: String, n: &str, known: impl IntoIterator<Item = &'k str>) -> String {
    if let Some(h) = crate::parse::names::with(|s| s.hint(n)) {
        return format!("{said}; {h}");
    }
    let n = Spelled::of(n);
    let best = known.into_iter().filter_map(|g| typo_distance(n, Spelled::of(g)).map(|d| (d, g))).min_by_key(|(d, _)| *d);
    match best {
        Some((_, g)) => format!("{said}; did you mean {g}?"),
        None => said,
    }
}

/// The edit distance from `r` to `g` where it makes `r` a likely typo of `g`: 1 for names of 3
/// or 4 characters, 1 or 2 for longer ones.
fn typo_distance(r: Spelled, g: Spelled) -> Option<usize> {
    let most = match r.text.len() {
        0..=2 => return None,
        3 | 4 => 1,
        _ => 2,
    };
    // Each character one name has and the other lacks takes an edit of its own.
    let lacks = |a: u128, b: u128| (0..most).fold(a & !b, |x, _| x & x.wrapping_sub(1)) != 0;
    let (rc, gc, r, g) = (r.chars, g.chars, r.text, g.text);
    if r.len().abs_diff(g.len()) > most || lacks(rc, gc) || lacks(gc, rc) || r.contains('#') {
        return None;
    }
    if !(r.is_ascii() && g.is_ascii()) {
        let (a, b): (Vec<char>, Vec<char>) = (r.chars().collect(), g.chars().collect());
        return Some(edits(&a, &b)).filter(|d| (1..=most).contains(d));
    }
    Some(edits(r.as_bytes(), g.as_bytes())).filter(|d| (1..=most).contains(d))
}

/// The edit distance from `a` to `b`.
fn edits<T: PartialEq>(a: &[T], b: &[T]) -> usize {
    let mut row: Vec<usize> = (0..=b.len()).collect();
    for (i, ca) in a.iter().enumerate() {
        let mut prev = row[0];
        row[0] = i + 1;
        for (j, cb) in b.iter().enumerate() {
            let cur = row[j + 1];
            row[j + 1] = (prev + usize::from(ca != cb)).min(row[j] + 1).min(cur + 1);
            prev = cur;
        }
    }
    row[b.len()]
}
