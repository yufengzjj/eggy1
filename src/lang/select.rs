//! The junction a site takes, chosen from the `@junction` and `@convert` definitions of the
//! program (`docs/core-design.md` 16): the definitions whose patterns the value that flows and
//! the step match one way, the most specific of them, and for the value it fills at most one
//! `@convert` where its type is not the one the step takes. A definition of a shape the run
//! knows is run in place (`ast::Feed`).

use super::ast::Feed;
use super::defs::{Def, Role};
use super::types::Ty;
use std::cell::RefCell;
use std::sync::Arc;

thread_local! {
    /// The `@junction` and `@convert` definitions of the program whose check is under way.
    static ROLES: RefCell<Arc<[Arc<Def>]>> = RefCell::new(Arc::from([]));
}

/// `f` with the definitions of `defs` those its checks choose from.
pub(crate) fn scope<'d, R>(defs: impl Iterator<Item = &'d Arc<Def>>, f: impl FnOnce() -> R) -> R {
    let mut roles: Vec<Arc<Def>> = Vec::new();
    for d in defs.filter(|d| d.role.is_some()) {
        roles.retain(|e| !e.is(&d.full()));
        roles.push(d.clone());
    }
    roles.sort_by_key(|d| d.full());
    let outer = ROLES.with(|r| std::mem::replace(&mut *r.borrow_mut(), Arc::from(roles)));
    let out = f();
    ROLES.with(|r| *r.borrow_mut() = outer);
    out
}

/// The definitions the check under way chooses from.
pub(crate) fn roles() -> Arc<[Arc<Def>]> {
    ROLES.with(|r| r.borrow().clone())
}

/// What a choice found: one, none, or several none of which is the most specific (their names).
#[derive(Clone)]
pub(crate) enum Pick<T> {
    One(T),
    Zero,
    Many(Vec<String>),
}

/// A junction chosen, and the `@convert` its filled value takes.
#[derive(Clone)]
pub(crate) struct Chosen {
    pub(crate) junction: Arc<Def>,
    pub(crate) convert: Option<Arc<Def>>,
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

    /// `t`, its variables `Var(i)` each a new one of these, rigid where `rigid` says.
    fn renamed(&mut self, t: &Ty, rigid: &dyn Fn(u32) -> bool, map: &mut Vec<(u32, u32)>) -> Ty {
        t.map_vars(&mut |k| {
            let v = match map.iter().find(|(o, _)| *o == k) {
                Some((_, v)) => *v,
                None => {
                    let v = self.fresh(rigid(k));
                    map.push((k, v));
                    v
                }
            };
            Ty::Var(v)
        })
    }

    /// The first `n` variables, of the site, made rigid where not bound yet: a type the rest
    /// of a match does not choose.
    fn freeze(&mut self, n: usize) {
        for (b, r) in self.binds.iter().zip(self.rigid.iter_mut()).take(n) {
            if b.is_none() {
                *r = true;
            }
        }
    }
}

/// Whether the pattern `a` is an instance of `b`.
fn instance_of(a: &Ty, b: &Ty) -> bool {
    let mut m = M::default();
    let a = m.renamed(a, &|_| true, &mut Vec::new());
    let b = m.renamed(b, &|_| false, &mut Vec::new());
    m.unify(&b, &a)
}

fn pair((x, y): (Ty, Ty)) -> Ty {
    Ty::Tuple(Arc::from([x, y]))
}

/// The one of `found` more specific than every other, by their patterns; else all of them.
fn most_specific<T: Clone>(found: Vec<(T, Ty, String)>) -> Pick<T> {
    if found.is_empty() {
        return Pick::Zero;
    }
    let pick = found.iter().find(|(_, p, _)| found.iter().all(|(_, q, _)| instance_of(p, q)));
    match pick {
        Some((t, ..)) => Pick::One(t.clone()),
        None => Pick::Many(found.into_iter().map(|(_, _, n)| n).collect()),
    }
}

fn of_role(d: &Def, role: Role) -> Option<(Ty, Ty)> {
    d.role.as_ref().filter(|r| r.role == role).map(|r| r.pattern())
}

/// The `@convert` of `roles` that makes a value of `from` one of `to` in `m`, its bindings
/// kept.
fn convert_in(m: &mut M, roles: &[Arc<Def>], from: &Ty, to: &Ty) -> Pick<Arc<Def>> {
    let mut found = Vec::new();
    for d in roles {
        let Some((f, g)) = of_role(d, Role::Convert) else { continue };
        let mut t = m.clone();
        let mut map = Vec::new();
        let (f, g) = (t.renamed(&f, &|_| false, &mut map), t.renamed(&g, &|_| false, &mut map));
        if t.unify(&f, from) && t.unify(&g, to) {
            found.push(((t, d.clone()), pair((f, g)), d.name.clone()));
        }
    }
    match most_specific(found) {
        Pick::One((t, d)) => {
            *m = t;
            Pick::One(d)
        }
        Pick::Zero => Pick::Zero,
        Pick::Many(ns) => Pick::Many(ns),
    }
}

/// The `@convert` of `roles` from `from` to `to`, types of the check: the variables of `from`
/// held, those of `to` chosen by the match.
pub(crate) fn convert(roles: &[Arc<Def>], from: &Ty, to: &Ty) -> Pick<Arc<Def>> {
    let mut m = M::default();
    let mut map = Vec::new();
    let from = m.renamed(from, &|_| true, &mut map);
    let to = m.renamed(to, &|_| false, &mut map);
    convert_in(&mut m, roles, &from, &to)
}

/// The junction of `roles` for a value of type `g` and a step taking `param` and giving
/// `result`, types of the check: the variables of the step's parameter not in `g` are chosen
/// by the match, the others held (`docs/core-design-16-inventory.md` Q1). A junction that
/// fills the step with no `@convert` is taken before one that needs one.
pub(crate) fn junction(roles: &[Arc<Def>], g: &Ty, param: &Ty, result: &Ty) -> Pick<Chosen> {
    // The choice depends on the types up to the names of their variables, which repeat often.
    type Seen = Vec<(Vec<Arc<Def>>, Ty, Pick<Chosen>)>;
    thread_local! {
        static SEEN: RefCell<Seen> = const { RefCell::new(Vec::new()) };
    }
    let mut order: Vec<u32> = Vec::new();
    let mut named = |k: u32| {
        let i = order.iter().position(|o| *o == k).unwrap_or_else(|| {
            order.push(k);
            order.len() - 1
        });
        Ty::Var(i as u32)
    };
    let key = [g.map_vars(&mut named), param.map_vars(&mut named), result.map_vars(&mut named)];
    let key = Ty::Tuple(Arc::from(key));
    let same = |r: &[Arc<Def>]| {
        r.len() == roles.len() && r.iter().zip(roles).all(|(a, b)| Arc::ptr_eq(a, b))
    };
    let hit = SEEN.with(|s| {
        s.borrow().iter().find(|(r, k, _)| *k == key && same(r)).map(|(_, _, p)| p.clone())
    });
    if let Some(p) = hit {
        return p;
    }
    let p = choose(roles, g, param, result);
    SEEN.with(|s| {
        let mut s = s.borrow_mut();
        if s.len() >= 512 {
            s.clear();
        }
        s.push((roles.to_vec(), key, p.clone()));
    });
    p
}

fn choose(roles: &[Arc<Def>], g: &Ty, param: &Ty, result: &Ty) -> Pick<Chosen> {
    let mut in_g = Vec::new();
    g.map_vars(&mut |k| {
        in_g.push(k);
        Ty::Var(k)
    });
    let mut base = M::default();
    let mut map = Vec::new();
    let g = base.renamed(g, &|_| true, &mut map);
    let param = base.renamed(param, &|k| in_g.contains(&k), &mut map);
    let result = base.renamed(result, &|_| true, &mut map);
    let site = base.binds.len();
    let mut many = None;
    for converts in [false, true] {
        let mut found = Vec::new();
        for d in roles {
            let Some((flow, step)) = of_role(d, Role::Junction) else { continue };
            let mut t = base.clone();
            let mut map = Vec::new();
            let flow = t.renamed(&flow, &|_| false, &mut map);
            let step = t.renamed(&step, &|_| false, &mut map);
            let Ty::Fn(takes, gives) = &step else { continue };
            if !t.unify(&flow, &g) {
                continue;
            }
            let mut trial = t.clone();
            let convert = match trial.unify(takes, &param) {
                true => {
                    t = trial;
                    None
                }
                false if !converts => continue,
                false => match convert_in(&mut t, roles, takes, &param) {
                    Pick::One(c) => Some(c),
                    Pick::Zero => continue,
                    Pick::Many(ns) => {
                        many.get_or_insert(ns);
                        continue;
                    }
                },
            };
            t.freeze(site);
            if t.unify(gives, &result) {
                let chosen = Chosen { junction: d.clone(), convert };
                found.push((chosen, pair((flow, step.clone())), d.name.clone()));
            }
        }
        match most_specific(found) {
            Pick::Zero => {}
            p => return p,
        }
    }
    many.map_or(Pick::Zero, Pick::Many)
}

/// How the run feeds a value at a site where the junction `j` (none: the value as it is) and
/// the `@convert` `c` were chosen, where their bodies are of a shape it runs in place; `None`
/// for any other.
pub(crate) fn feed(j: Option<&Def>, c: Option<&Def>) -> Option<Feed> {
    let made = match c {
        None => Made::AsIs,
        Some(c) => match called(c)? {
            "opt.some" => Made::Some,
            "list.one" => Made::One,
            _ => return None,
        },
    };
    let each = match j {
        None => "",
        Some(j) => match called(j) {
            Some("list.map") => "list.map",
            Some("list.flat_map") => "list.flat_map",
            Some("list.filter_map") => "list.filter_map",
            Some(_) => return None,
            None if applies(j) => "",
            None => return None,
        },
    };
    Some(match (each, made) {
        ("", Made::AsIs) => Feed::Whole,
        ("", Made::Some) => Feed::WholePure,
        ("", Made::One) => Feed::ToSeq,
        ("list.map", Made::AsIs) => Feed::SeqMap,
        ("list.map", Made::Some) => Feed::SeqMapPure,
        ("list.flat_map", Made::AsIs) => Feed::SeqJoin,
        ("list.flat_map", Made::Some) => Feed::SeqJoinPure,
        ("list.filter_map", Made::AsIs) => Feed::SeqConv,
        ("list.filter_map", Made::Some) => Feed::SeqConvPure,
        _ => return None,
    })
}

enum Made {
    AsIs,
    Some,
    One,
}

/// The full name of the built-in the body of the role definition `d` is a call of, its
/// arguments its parameters in order.
fn called(d: &Def) -> Option<&'static str> {
    use super::ast::{Fun, Pipe, Slot};
    let params: Vec<&str> = d.params.iter().map(|p| p.name.as_str()).chain(d.last.as_deref()).collect();
    let reads = |args: &[Pipe]| {
        args.len() == params.len()
            && args.iter().zip(&params).all(|(a, n)| match a {
                Pipe::Var(Slot::Param(_, m, _)) | Pipe::Var(Slot::Local(m, _)) => m == n,
                _ => false,
            })
    };
    match &*d.body {
        Pipe::App(Fun::Builtin(b), args) if reads(args) => Some(full_of(b)),
        _ => None,
    }
}

fn full_of(b: &super::builtins::Builtin) -> &'static str {
    static NAMES: std::sync::Mutex<Vec<(usize, &'static str)>> = std::sync::Mutex::new(Vec::new());
    let mut names = NAMES.lock().unwrap_or_else(|e| e.into_inner());
    if let Some((_, n)) = names.iter().find(|(i, _)| *i == b.id) {
        return n;
    }
    let n: &'static str = Box::leak(format!("{}.{}", b.module, b.name).into_boxed_str());
    names.push((b.id, n));
    n
}

/// Whether the body of the junction `d` is its step applied to the value that flows.
fn applies(d: &Def) -> bool {
    use super::ast::{Pipe, Slot};
    let (Some(step), Some(x)) = (d.params.first(), d.params.get(1)) else { return false };
    let named = |p: &Pipe, n: &str| matches!(p, Pipe::Var(Slot::Param(_, m, _) | Slot::Local(m, _)) if m == n);
    match &*d.body {
        Pipe::Apply(a) => match &a.head {
            super::ast::Head::Value(f, args) => {
                let one = matches!(&args[..], [(v, _)] if named(v, &x.name));
                a.holes.is_empty() && named(f, &step.name) && one
            }
            _ => false,
        },
        _ => false,
    }
}
