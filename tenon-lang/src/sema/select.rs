//! The junction a site takes, chosen from the `@junction` and `@convert` definitions that apply
//! in the module the site is in (`docs/modules.md` 3): the definitions whose patterns the value that flows and
//! the step match one way, the most specific of them, and for the value it fills at most one
//! `@convert` where its type is not the one the step takes; and how a run calls them
//! (`ast::Joint`).

use super::ast::{Joint, RoleCall};
use super::defs::{Def, Role};
use crate::types::Ty;
use std::cell::RefCell;
use std::sync::{Arc, Weak};

/// A joint and the calls it holds, held weakly.
type JointCalls = (Option<Weak<RoleCall>>, Option<Weak<RoleCall>>, Weak<Joint>);

thread_local! {
    /// The `@junction` and `@convert` definitions the check under way chooses from (`scope`).
    static ROLES: RefCell<Arc<[Arc<Def>]>> = RefCell::new(Arc::from([]));
    /// The choices `junction` made, by the definitions chosen from, held weakly: the address of
    /// one held so is not given to another.
    static SEEN: RefCell<Seen> = const { RefCell::new(Vec::new()) };
    /// The joints `joint` made, by the calls they hold, held weakly as `SEEN`'s.
    static JOINTS: RefCell<Vec<JointCalls>> = const { RefCell::new(Vec::new()) };
}

type Seen = Vec<(Vec<Weak<Def>>, (Ty, bool), Pick<(Weak<Def>, Option<Weak<Def>>)>)>;

/// `f` with the definitions of `defs` that apply in the module of the text read
/// (`Space::read_by`) those its checks choose from.
pub(crate) fn scope<'d, R>(defs: impl Iterator<Item = &'d Arc<Def>>, f: impl FnOnce() -> R) -> R {
    let mut roles: Vec<Arc<Def>> = Vec::new();
    crate::parse::names::with(|s| {
        let read = s.read_by(s.own);
        for d in defs.filter(|d| d.role.is_some() && read.contains(&d.module)) {
            roles.retain(|e| e.module != d.module || e.name != d.name);
            roles.push(d.clone());
        }
    });
    roles.sort_by(|a, b| (a.module.as_str(), a.name.as_str()).cmp(&(b.module.as_str(), b.name.as_str())));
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
    Many(Vec<crate::sym::Sym>),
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
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.occurs(k, t));
        }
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
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.unify(a, b));
        }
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
pub(crate) fn instance_of(a: &Ty, b: &Ty) -> bool {
    let mut m = M::default();
    let a = m.renamed(a, &|_| true, &mut Vec::new());
    let b = m.renamed(b, &|_| false, &mut Vec::new());
    m.unify(&b, &a)
}

fn pair((x, y): (Ty, Ty)) -> Ty {
    Ty::Tuple(crate::types::Tys::from([x, y]))
}

/// The one of `found` more specific than every other, by their patterns; else all of them.
fn most_specific<T: Clone>(found: Vec<(T, Ty, crate::sym::Sym)>) -> Pick<T> {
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
            found.push(((t, d.clone()), pair((f, g)), d.name));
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
/// fills the step with no `@convert` is taken before one that needs one, which `converts`
/// false leaves out.
pub(crate) fn junction(roles: &[Arc<Def>], g: &Ty, param: &Ty, result: &Ty, converts: bool) -> Pick<Chosen> {
    // The choice depends on the types up to the names of their variables, which repeat often.
    let mut order: Vec<u32> = Vec::new();
    let mut named = |k: u32| {
        let i = order.iter().position(|o| *o == k).unwrap_or_else(|| {
            order.push(k);
            order.len() - 1
        });
        Ty::Var(i as u32)
    };
    let key = [g.map_vars(&mut named), param.map_vars(&mut named), result.map_vars(&mut named)];
    let key = Ty::Tuple(crate::types::Tys::from(key));
    let key = (key, converts);
    let same = |r: &[Weak<Def>]| {
        r.len() == roles.len() && r.iter().zip(roles).all(|(a, b)| std::ptr::eq(a.as_ptr(), Arc::as_ptr(b)))
    };
    let held = |p: &Pick<(Weak<Def>, Option<Weak<Def>>)>| -> Option<Pick<Chosen>> {
        Some(match p {
            Pick::One((j, c)) => Pick::One(Chosen { junction: j.upgrade()?, convert: c.as_ref().map(Weak::upgrade).map_or(Some(None), |c| c.map(Some))? }),
            Pick::Zero => Pick::Zero,
            Pick::Many(ns) => Pick::Many(ns.clone()),
        })
    };
    let hit = SEEN.with(|s| {
        s.borrow().iter().find(|(r, k, _)| *k == key && same(r)).and_then(|(_, _, p)| held(p))
    });
    if let Some(p) = hit {
        return p;
    }
    let p = choose(roles, g, param, result, converts);
    SEEN.with(|s| {
        let mut s = s.borrow_mut();
        if s.len() >= 512 {
            s.clear();
        }
        let weak = match &p {
            Pick::One(c) => Pick::One((Arc::downgrade(&c.junction), c.convert.as_ref().map(Arc::downgrade))),
            Pick::Zero => Pick::Zero,
            Pick::Many(ns) => Pick::Many(ns.clone()),
        };
        s.push((roles.iter().map(Arc::downgrade).collect(), key, weak));
    });
    p
}

fn choose(roles: &[Arc<Def>], g: &Ty, param: &Ty, result: &Ty, converts: bool) -> Pick<Chosen> {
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
    let layers: &[bool] = if converts { &[false, true] } else { &[false] };
    for &converts in layers {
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
                found.push((chosen, pair((flow, step.clone())), d.name));
            }
        }
        match most_specific(found) {
            Pick::Zero => {}
            p => return p,
        }
    }
    many.map_or(Pick::Zero, Pick::Many)
}

/// Whether the body of the junction `d` is its step applied to the value that flows: a run
/// applies the step itself.
fn applies(d: &Def) -> bool {
    use super::ast::{Pipe, Slot};
    let (Some(step), Some(x)) = (d.params.first(), d.params.get(1)) else { return false };
    let named = |p: &Pipe, n: &str| matches!(p, Pipe::Var(Slot::Param(_, m, _) | Slot::Local(m, _)) if m == n);
    let body = match &*d.body {
        Pipe::Seq(ps) if ps.len() == 1 => &ps[0],
        body => body,
    };
    match body {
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

/// The built-in the body of `run`, a role definition's function, is one call of, its arguments
/// its parameters in order and none of them converted; a run calls it in place of the body.
fn direct(run: &Def) -> Option<crate::host::builtins::BuiltinRef> {
    use super::ast::{Fun, Pipe, Slot};
    let names: Vec<crate::sym::Sym> = run.params.iter().map(|p| p.name).chain(run.last).collect();
    let body = match &*run.body {
        Pipe::Seq(ps) if ps.len() == 1 => &ps[0],
        body => body,
    };
    let Pipe::App(Fun::Builtin(b), args) = body else { return None };
    let reads = args.len() == names.len()
        && args.iter().zip(&names).all(|(a, n)| matches!(a, Pipe::Var(Slot::Param(_, m, _) | Slot::Local(m, _)) if m == n));
    let plain = (0..args.len()).all(|i| args.cell.wrap(i).is_none()) && args.cell.joint().is_none_or(|j| j.plain) && !args.cell.unfilled();
    let shape = b.sig.last.is_some() && b.sig.params.len() + 1 == args.len();
    (reads && plain && shape && !b.constrained && args.cell.dicts().is_none()).then(|| b.clone())
}

/// How a run calls the role definition `d` where its constraints need no dictionaries: one
/// while any cell holds it.
pub(crate) fn shared(d: &Arc<Def>) -> Arc<RoleCall> {
    let r = d.role.as_ref().expect("a role definition");
    let mut held = r.shared.0.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(c) = held.upgrade() {
        return c;
    }
    let c = made(d, super::ast::Cell::new());
    *held = Arc::downgrade(&c);
    c
}

/// How a run calls the role definition `d`, the dictionaries of its constraints in `cell`.
pub(crate) fn made(d: &Arc<Def>, cell: super::ast::Cell) -> Arc<RoleCall> {
    use super::ast::{Args, Pipe, Slot};
    let r = d.role.as_ref().expect("a role definition");
    let list = match r.role {
        Role::Junction => vec![Pipe::Var(Slot::Given(0))],
        Role::Convert => Vec::new(),
    };
    let args = Args::with_cell(list, cell);
    let call = super::defs::Call::new(&r.run, &args).unwrap_or_else(|e| unreachable!("a call of a role definition's function puts no name in place: {e}"));
    crate::interp::live::made(crate::interp::live::Kind::RoleCall);
    Arc::new(super::ast::RoleCall { def: d.clone(), call: Arc::new(call), args, direct: direct(&r.run) })
}

/// The joint of the junction `j` and the `@convert` `c`; none where both are none.
pub(crate) fn joint(j: Option<Arc<RoleCall>>, c: Option<Arc<RoleCall>>) -> Option<Arc<Joint>> {
    if j.is_none() && c.is_none() {
        return None;
    }
    let at = |r: &Option<Arc<RoleCall>>| r.as_ref().map_or(std::ptr::null(), Arc::as_ptr);
    let (jp, cp) = (at(&j), at(&c));
    let held = |w: &Option<Weak<RoleCall>>| w.as_ref().map_or(std::ptr::null(), Weak::as_ptr);
    let hit = JOINTS.with(|s| s.borrow().iter().find_map(|(wj, wc, k)| (held(wj) == jp && held(wc) == cp).then(|| k.upgrade()).flatten()));
    if hit.is_some() {
        return hit;
    }
    let applies = j.as_ref().is_some_and(|r| applies(&r.def));
    let plain = (j.is_none() || applies) && c.is_none();
    crate::interp::live::made(crate::interp::live::Kind::Joint);
    let (wj, wc) = (j.as_ref().map(Arc::downgrade), c.as_ref().map(Arc::downgrade));
    let k = Arc::new(Joint { junction: j, applies, convert: c, plain });
    JOINTS.with(|s| {
        let mut s = s.borrow_mut();
        if s.len() >= 512 {
            s.retain(|(.., k)| k.strong_count() > 0);
        }
        if s.len() >= 512 {
            s.clear();
        }
        s.push((wj, wc, Arc::downgrade(&k)));
    });
    Some(k)
}
