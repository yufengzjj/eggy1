//! The choice of `docs/core-design.md` §16 made beside the junction rules in force, for
//! comparison only: at each site the check decides a `Feed` for, the `@junction` definition
//! whose signature matches the value that flows and the step (the most specific one), and a
//! `@convert` for each argument it fills, or for a value argument the `@convert` alone. Set
//! `EGGY_JUNCTION_SHADOW` to `1` to write each site where they differ to stderr, or to a file
//! to append them there; a summary follows each program read. It changes nothing the check
//! decides.

use super::ast::Feed;
use super::defs::{Def, Role};
use super::types::Ty;
use std::cell::RefCell;
use std::sync::Arc;

/// What a site the rules in force decide is under §16.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Kind {
    /// A call whose last parameters are left, or an expression that reads the value given.
    Filled,
    /// A last parameter written: an argument, made by a `@convert` alone.
    Written,
    /// An `@inline` call: its body put in place holds the sites.
    Inline,
    /// A step that gives no value: `keep`.
    NoResult,
    /// A function written alone where a function is taken: a function value.
    FnValue,
    /// An argument, an operand or the value of a global variable: a `@convert` alone.
    Value,
    /// What a step where a function is taken gives, or a `def`'s body: as it is.
    Result,
    /// A site merged into the expression that reads the same value.
    Merged,
}

/// A site as the check met it: the value that flows (`g`, written out at the end) and the
/// step's parameters and result as they were before the decision.
#[derive(Clone)]
pub(crate) struct Site {
    pub(crate) kind: Kind,
    pub(crate) what: String,
    pub(crate) g: Ty,
    pub(crate) params: Vec<Ty>,
    pub(crate) result: Ty,
    pub(crate) feed: Option<Feed>,
    pub(crate) inside: Vec<String>,
    /// For an expression, the sites of the calls in it that read the value.
    pub(crate) parts: Vec<usize>,
    /// The variables of the signature of the function called, which the site may choose;
    /// others are the types the check gives.
    pub(crate) generic: std::ops::Range<u32>,
}

/// What a site is recorded as, given before the junction is decided.
pub(crate) struct Next {
    pub(crate) kind: Kind,
    pub(crate) what: String,
    /// The step's parameters and result where it lacks more than its last parameter.
    pub(crate) step: Option<(Vec<Ty>, Ty)>,
    pub(crate) generic: std::ops::Range<u32>,
}

thread_local! {
    /// The `@junction` and `@convert` definitions of the program whose check is under way;
    /// `None` outside the checks compared.
    static ROLES: RefCell<Option<Arc<Vec<Arc<Def>>>>> = const { RefCell::new(None) };
    static TALLY: RefCell<Tally> = RefCell::new(Tally::default());
}

#[derive(Default)]
struct Tally {
    sites: usize,
    differ: usize,
    keep: usize,
}

/// Where the differences go, from `EGGY_JUNCTION_SHADOW`; `None` when it is not set.
fn sink() -> Option<&'static str> {
    static SINK: std::sync::LazyLock<Option<String>> = std::sync::LazyLock::new(|| {
        std::env::var("EGGY_JUNCTION_SHADOW").ok().filter(|v| !v.is_empty())
    });
    SINK.as_deref()
}

fn write(line: &str) {
    match sink() {
        Some("1") => eprintln!("{line}"),
        Some(path) => {
            use std::io::Write;
            if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(path) {
                let _ = writeln!(f, "{line}");
            }
        }
        None => {}
    }
}

/// Whether the check under way records its sites.
pub(crate) fn active() -> bool {
    sink().is_some() && ROLES.with(|r| r.borrow().is_some())
}

/// `f` with the sites of the checks in it compared, the definitions of `defs` those chosen
/// from; as `f` alone where the comparison is off or the program defines none.
pub(crate) fn scope<'d, R>(defs: impl Iterator<Item = &'d Arc<Def>>, f: impl FnOnce() -> R) -> R {
    if sink().is_none() {
        return f();
    }
    let mut roles: Vec<Arc<Def>> = Vec::new();
    for d in defs.filter(|d| d.role.is_some()) {
        roles.retain(|e| !e.is(&d.full()));
        roles.push(d.clone());
    }
    let now = (!roles.is_empty()).then(|| Arc::new(roles));
    let outer = ROLES.with(|r| std::mem::replace(&mut *r.borrow_mut(), now));
    let out = f();
    ROLES.with(|r| *r.borrow_mut() = outer);
    out
}

/// Writes the summary of the sites compared since the last one.
pub(crate) fn summary(what: &str) {
    if sink().is_none() {
        return;
    }
    let t = TALLY.with(|t| std::mem::take(&mut *t.borrow_mut()));
    if t.sites > 0 {
        let (n, d, k) = (t.sites, t.differ, t.keep);
        write(&format!("junction shadow {what}: {n} sites, {d} differ, {k} keep"));
    }
}

/// The variables of the types compared: rigid ones stand for a type the site does not choose.
#[derive(Clone, Default)]
struct M {
    binds: Vec<Option<Ty>>,
    rigid: Vec<bool>,
}

impl M {
    fn fresh(&mut self, rigid: bool) -> u32 {
        self.binds.push(None);
        self.rigid.push(rigid);
        self.binds.len() as u32 - 1
    }

    fn top<'t>(&'t self, mut t: &'t Ty) -> &'t Ty {
        while let Ty::Var(k) = t {
            match &self.binds[*k as usize] {
                Some(u) => t = u,
                None => break,
            }
        }
        t
    }

    fn occurs(&self, k: u32, t: &Ty) -> bool {
        match self.top(t) {
            Ty::Var(j) => *j == k,
            Ty::Returned(t) => self.occurs(k, t),
            Ty::Fn(a, b) => self.occurs(k, a) || self.occurs(k, b),
            Ty::Tuple(ts) | Ty::Foreign(_, ts) => ts.iter().any(|t| self.occurs(k, t)),
            Ty::Sum(s) | Ty::Rec(s) => s.parts().any(|t| self.occurs(k, t)),
            _ => false,
        }
    }

    fn bind(&mut self, k: u32, t: &Ty) -> bool {
        if matches!(t, Ty::Nothing) || self.occurs(k, t) {
            return false;
        }
        self.binds[k as usize] = Some(t.clone());
        true
    }

    fn unify(&mut self, a: &Ty, b: &Ty) -> bool {
        let (a, b) = (self.top(a).clone(), self.top(b).clone());
        match (&a, &b) {
            (Ty::Var(x), Ty::Var(y)) if x == y => true,
            (Ty::Var(x), t) if !self.rigid[*x as usize] => self.bind(*x, t),
            (t, Ty::Var(x)) if !self.rigid[*x as usize] => self.bind(*x, t),
            (Ty::Var(_), _) | (_, Ty::Var(_)) => false,
            (Ty::Returned(x), Ty::Returned(y)) => self.unify(x, y),
            (Ty::Fn(p, q), Ty::Fn(r, s)) => self.unify(p, r) && self.unify(q, s),
            (Ty::Tuple(xs), Ty::Tuple(ys)) => self.all(xs, ys),
            (Ty::Foreign(e, xs), Ty::Foreign(f, ys)) => e == f && self.all(xs, ys),
            (Ty::Sum(x), Ty::Sum(y)) | (Ty::Rec(x), Ty::Rec(y)) => {
                x.same_tags(y)
                    && x.tags.iter().zip(y.tags.iter()).all(|(p, q)| match (&p.1, &q.1) {
                        (Some(p), Some(q)) => self.unify(p, q),
                        _ => true,
                    })
            }
            (x, y) => x == y,
        }
    }

    fn all(&mut self, xs: &[Ty], ys: &[Ty]) -> bool {
        xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| self.unify(x, y))
    }

    /// `t`, its variables `Var(i)` each a new one of these.
    fn renamed(&mut self, t: &Ty, rigid: bool, map: &mut Vec<(u32, u32)>) -> Ty {
        t.map_vars(&mut |k| {
            let v = match map.iter().find(|(o, _)| *o == k) {
                Some((_, v)) => *v,
                None => {
                    let v = self.fresh(rigid);
                    map.push((k, v));
                    v
                }
            };
            Ty::Var(v)
        })
    }
}

/// Whether the pattern `a` is an instance of `b`.
fn instance_of(a: &Ty, b: &Ty) -> bool {
    let mut m = M::default();
    let a = m.renamed(a, true, &mut Vec::new());
    let b = m.renamed(b, false, &mut Vec::new());
    m.unify(&b, &a)
}

fn pair((x, y): (Ty, Ty)) -> Ty {
    Ty::Tuple(Arc::from([x, y]))
}

fn short(d: &Def) -> String {
    d.name.clone()
}

/// The one of `found` more specific than every other, by their patterns; else all of them.
fn most_specific<T: Clone>(
    found: Vec<(T, Ty, String)>,
) -> Result<Option<(T, String)>, Vec<String>> {
    let pick = found.iter().find(|(_, p, _)| found.iter().all(|(_, q, _)| instance_of(p, q)));
    match (pick, found.is_empty()) {
        (_, true) => Ok(None),
        (Some((t, _, n)), _) => Ok(Some((t.clone(), n.clone()))),
        (None, _) => Err(found.into_iter().map(|(_, _, n)| n).collect()),
    }
}

/// The `@convert` that makes a value of `from` one of `to` in `m`, its bindings kept; `None`
/// where the value goes as it is.
fn convert(m: &mut M, roles: &[Arc<Def>], from: &Ty, to: &Ty) -> Result<Option<String>, String> {
    let mut trial = m.clone();
    if trial.unify(from, to) {
        *m = trial;
        return Ok(None);
    }
    let mut found = Vec::new();
    for d in roles {
        let Some(r) = d.role.as_ref().filter(|r| r.role == Role::Convert) else { continue };
        let mut t = m.clone();
        let mut map = Vec::new();
        let (f, g) = r.pattern();
        let (f, g) = (t.renamed(&f, false, &mut map), t.renamed(&g, false, &mut map));
        if t.unify(&f, from) && t.unify(&g, to) {
            found.push((t, pair(r.pattern()), short(d)));
        }
    }
    match most_specific(found) {
        Ok(Some((t, n))) => {
            *m = t;
            Ok(Some(n))
        }
        Ok(None) => Err(format!("no @convert from {from} to {to}")),
        Err(ns) => Err(format!("@convert {} all fit", ns.join(", "))),
    }
}

/// The choice at a site: the junction's name or none, and each filled argument's `@convert`.
#[derive(PartialEq, Debug)]
enum Choice {
    Junction(Option<String>, Vec<Option<String>>),
    Converted(Option<String>),
    Fails(String),
}

impl std::fmt::Display for Choice {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        let conv = |c: &Option<String>| c.as_ref().map_or(String::new(), |c| format!(" + {c}"));
        match self {
            Choice::Junction(None, _) => write!(f, "no junction"),
            Choice::Junction(Some(j), cs) => {
                write!(f, "{j}{}", cs.iter().map(conv).collect::<String>())
            }
            Choice::Converted(None) => write!(f, "as it is"),
            Choice::Converted(Some(c)) => write!(f, "@convert {c}"),
            Choice::Fails(e) => write!(f, "{e}"),
        }
    }
}

/// The junction of `roles` for the value of type `g` and a step taking `params` and giving
/// `result`, its variables `flex` ones the site may choose.
fn junction(roles: &[Arc<Def>], m: &M, g: &Ty, params: &[Ty], result: &Ty, flex: &[u32]) -> Choice {
    let mut found = Vec::new();
    for d in roles {
        let Some(r) = d.role.as_ref().filter(|r| r.role == Role::Junction) else { continue };
        let mut t = m.clone();
        let mut map = Vec::new();
        let (flow, step) = r.pattern();
        let (flow, step) = (t.renamed(&flow, false, &mut map), t.renamed(&step, false, &mut map));
        let (takes, gives) = step.params_of();
        if takes.len() != params.len() || !t.unify(&flow, g) {
            continue;
        }
        let mut converts = Vec::new();
        let mut ok = true;
        for (a, p) in takes.iter().zip(params) {
            match convert(&mut t, roles, a, p) {
                Ok(c) => converts.push(c),
                Err(_) => {
                    ok = false;
                    break;
                }
            }
        }
        for v in flex {
            if t.binds[*v as usize].is_none() {
                t.rigid[*v as usize] = true;
            }
        }
        if ok && t.unify(gives, result) {
            found.push((converts, pair(r.pattern()), short(d)));
        }
    }
    match most_specific(found) {
        Ok(Some((cs, n))) => Choice::Junction(Some(n), cs),
        Ok(None) => Choice::Junction(None, Vec::new()),
        Err(ns) => Choice::Fails(format!("ambiguous: {}", ns.join(", "))),
    }
}

/// What the rules in force decided at a site of `kind` with `feed`, as §16 with mba's
/// definitions writes it.
fn expected(kind: Kind, feed: Feed) -> Option<Choice> {
    let some = || Some("wrap".to_string());
    let j = |n: &str, c| Some(Choice::Junction(Some(n.to_string()), vec![c]));
    match (kind, feed) {
        (Kind::Filled, Feed::Whole) => j("apply", None),
        (Kind::Filled, Feed::WholePure) => j("apply", some()),
        (Kind::Filled, Feed::SeqMap) => j("map", None),
        (Kind::Filled, Feed::SeqMapPure) => j("map", some()),
        (Kind::Filled, Feed::SeqJoin) => j("flat_each", None),
        (Kind::Filled, Feed::SeqJoinPure) => j("flat_each", some()),
        (Kind::Filled, Feed::SeqConv) => j("keep_some", None),
        (Kind::Filled, Feed::SeqConvPure) => j("keep_some", some()),
        (Kind::Written | Kind::Value, Feed::Whole) => Some(Choice::Converted(None)),
        (Kind::Written | Kind::Value, Feed::WholePure) => Some(Choice::Converted(some())),
        _ => None,
    }
}

/// Compares the sites `sites` of a check, `zonk` writing out the types it gave at its end.
pub(crate) fn compare(sites: &[Site], zonk: &dyn Fn(&Ty) -> Ty, context: &str) {
    let Some(roles) = ROLES.with(|r| r.borrow().clone()) else { return };
    for s in sites {
        if s.kind == Kind::Merged {
            continue;
        }
        let feed = match feed_of(sites, s) {
            Ok(f) => f,
            Err(fs) => {
                let (g, old) = (zonk(&s.g), format!("{fs:?}"));
                report(s, &g, context, &old, "one junction for the expression");
                continue;
            }
        };
        let Some(feed) = feed else { continue };
        TALLY.with(|t| t.borrow_mut().sites += 1);
        let got = match s.kind {
            Kind::Inline | Kind::FnValue | Kind::Result if feed == Feed::Whole => continue,
            Kind::NoResult if feed == Feed::Whole => {
                TALLY.with(|t| t.borrow_mut().keep += 1);
                continue;
            }
            Kind::Inline | Kind::FnValue | Kind::Result | Kind::NoResult => {
                Choice::Fails("no conversion".into())
            }
            Kind::Written | Kind::Value => {
                let mut m = M::default();
                let mut map = Vec::new();
                let g = m.renamed(&zonk(&s.g), false, &mut map);
                let p = m.renamed(&zonk(&s.params[0]), false, &mut map);
                match convert(&mut m, &roles, &g, &p) {
                    Ok(c) => Choice::Converted(c),
                    Err(e) => Choice::Fails(e),
                }
            }
            Kind::Filled => {
                let mut m = M::default();
                let mut rigid = Vec::new();
                let g = m.renamed(&zonk(&s.g), true, &mut rigid);
                let mut flex = Vec::new();
                let mut step = |t: &Ty, m: &mut M| {
                    t.map_vars(&mut |k| match s.generic.contains(&k) {
                        true => {
                            let v = match flex.iter().find(|(o, _)| *o == k) {
                                Some((_, v)) => *v,
                                None => {
                                    let v = m.fresh(false);
                                    flex.push((k, v));
                                    v
                                }
                            };
                            Ty::Var(v)
                        }
                        false => m.renamed(&zonk(&Ty::Var(k)), true, &mut rigid),
                    })
                };
                let params: Vec<Ty> = s.params.iter().map(|p| step(p, &mut m)).collect();
                let result = step(&s.result, &mut m);
                let flex: Vec<u32> = flex.iter().map(|(_, v)| *v).collect();
                junction(&roles, &m, &g, &params, &result, &flex)
            }
            Kind::Merged => unreachable!("skipped"),
        };
        if expected(s.kind, feed).as_ref() != Some(&got) {
            report(s, &zonk(&s.g), context, &format!("{feed:?}"), &got.to_string());
        }
    }
}

/// The feed the rules decided at `s`; for an expression, the one of every call in it that
/// reads the value, else all of them.
fn feed_of(sites: &[Site], s: &Site) -> Result<Option<Feed>, Vec<Option<Feed>>> {
    if s.parts.is_empty() {
        return Ok(s.feed);
    }
    let fs = s.parts.iter().map(|i| feed_of(sites, &sites[*i])).collect::<Result<Vec<_>, _>>()?;
    match fs.iter().all(|f| *f == fs[0]) {
        true => Ok(fs[0]),
        false => Err(fs),
    }
}

fn report(s: &Site, g: &Ty, context: &str, old: &str, new: &str) {
    TALLY.with(|t| t.borrow_mut().differ += 1);
    let inside: String = s.inside.iter().map(|c| format!(" in {c}")).collect();
    let step = s.params.iter().map(ToString::to_string).collect::<Vec<_>>().join(", ");
    let (k, w, r) = (s.kind, &s.what, &s.result);
    let site = format!("{context}{inside}: {k:?} {w}");
    write(&format!("junction shadow: {site}: rules {old}, defs {new}; {g} to ({step}) -> {r}"));
}
