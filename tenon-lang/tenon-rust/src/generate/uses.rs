use std::collections::{HashMap, HashSet};
use tenon_lang::ir::*;
use super::calls::declared;

// The structure of the IR.

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Use {
    /// A function argument of a built-in, which calls it.
    Builtin,
    /// The function of an application.
    Apply,
    /// A `@tail` argument of a built-in.
    Tail,
    Other,
}

/// How `b` uses each local; in a closure's body, a local bound outside it is a value read there,
/// but a by-reference closure's call of another stays a call, the closures it calls so recorded
/// in `inner`.
pub(super) fn collect_uses(b: &Block, out: &mut HashMap<LocalId, Vec<Use>>, inner: &mut HashMap<LocalId, Vec<LocalId>>) {
    let mut w = UseWalk { at: 0, bound: HashMap::new(), out, inner };
    let mut here = HashMap::new();
    w.block(b, &mut here);
    for (l, us) in here {
        w.out.entry(l).or_default().extend(us);
    }
}

/// `collect_uses`: each binding numbered in the order of the walk, so that a closure's body binds
/// a local where the local's last binding so far is numbered after the body's start; the uses of
/// a local a closure binds are final there, the others go on to the closure around it.
struct UseWalk<'a> {
    at: u32,
    bound: HashMap<LocalId, u32>,
    out: &'a mut HashMap<LocalId, Vec<Use>>,
    inner: &'a mut HashMap<LocalId, Vec<LocalId>>,
}

impl UseWalk<'_> {
    fn bind(&mut self, l: LocalId) {
        self.at += 1;
        self.bound.insert(l, self.at);
    }

    fn block(&mut self, b: &Block, here: &mut HashMap<LocalId, Vec<Use>>) {
        if tenon_lang::rt::stack_low() {
            return tenon_lang::rt::on_new_stack(|| self.block(b, here));
        }
        let add = |a: &Atom, u: Use, here: &mut HashMap<LocalId, Vec<Use>>| {
            if let Atom::Local(l) = a {
                here.entry(*l).or_default().push(u);
            }
        };
        for s in &b.stmts {
            let at = match &s.kind {
                StmtKind::Let(l, _) => Some(*l),
                _ => None,
            };
            match &s.kind {
                StmtKind::Let(_, r) | StmtKind::Do(r) => match r {
                    Rhs::Builtin(c) => {
                        let sig = declared(&c.callee);
                        for (k, a) in c.args.iter().enumerate() {
                            let u = match sig.and_then(|s| s.param(k)).is_some_and(|p| p.tail) {
                                true => Use::Tail,
                                false => Use::Builtin,
                            };
                            add(a, u, here);
                        }
                        if let Some(a) = &c.last {
                            add(a, Use::Other, here);
                        }
                    }
                    Rhs::Apply(a) => {
                        add(&a.f, Use::Apply, here);
                        for x in a.args.iter().chain(&a.last).chain(&a.handed) {
                            add(x, Use::Other, here);
                        }
                    }
                    Rhs::Closure(c) => {
                        for (o, _) in &c.captures {
                            add(&Atom::Local(*o), Use::Other, here);
                        }
                        let start = self.at;
                        let mut more = HashMap::new();
                        self.block(&c.body, &mut more);
                        for (l, us) in more {
                            if self.bound.get(&l).is_some_and(|b| *b > start) {
                                self.out.entry(l).or_default().extend(us);
                                continue;
                            }
                            let calls = c.kind == ClosureKind::ByRef && us.iter().all(|u| matches!(u, Use::Builtin | Use::Apply));
                            if calls && let Some(at) = at {
                                self.inner.entry(at).or_default().push(l);
                            }
                            here.entry(l).or_default().extend(us.into_iter().map(|u| if calls { u } else { Use::Other }));
                        }
                    }
                    r => {
                        rhs_atoms(r, &mut |a| add(a, Use::Other, here));
                        if let Rhs::Case(c) = r {
                            c.arms.iter().filter_map(|a| a.bind).for_each(|l| self.bind(l));
                        }
                        for blk in rhs_blocks(r) {
                            self.block(blk, here);
                        }
                    }
                },
                StmtKind::SetGlobal(_, a) => add(a, Use::Other, here),
                StmtKind::Unpack(ls, a) => {
                    add(a, Use::Other, here);
                    ls.iter().flatten().for_each(|l| self.bind(*l));
                }
            }
            if let Some(l) = at {
                self.bind(l);
            }
        }
        add(&b.ret, Use::Other, here);
    }
}

/// `b` and the blocks inside it.
pub(super) fn all_blocks<'f>(b: &'f Block, out: &mut Vec<&'f Block>) {
    if tenon_lang::rt::stack_low() {
        return tenon_lang::rt::on_new_stack(|| all_blocks(b, out));
    }
    out.push(b);
    for s in &b.stmts {
        if let StmtKind::Let(_, r) | StmtKind::Do(r) = &s.kind {
            for blk in rhs_blocks(r) {
                all_blocks(blk, out);
            }
        }
    }
}

/// The closures `b` binds, inside its blocks too.
pub(super) fn walk_closures<'f>(b: &'f Block, out: &mut Vec<(LocalId, &'f Closure)>) {
    if tenon_lang::rt::stack_low() {
        return tenon_lang::rt::on_new_stack(|| walk_closures(b, out));
    }
    for s in &b.stmts {
        if let StmtKind::Let(l, Rhs::Closure(c)) = &s.kind {
            out.push((*l, c));
        }
        if let StmtKind::Let(_, r) | StmtKind::Do(r) = &s.kind {
            for blk in rhs_blocks(r) {
                walk_closures(blk, out);
            }
        }
    }
}

/// The atoms `r` reads itself, not those of its blocks.
fn rhs_atoms(r: &Rhs, f: &mut dyn FnMut(&Atom)) {
    match r {
        Rhs::Atom(a) | Rhs::Freeze(a) | Rhs::Then(a, _) | Rhs::Convert(_, a) => f(a),
        Rhs::Global(_) | Rhs::Scope(_) | Rhs::Define(..) => {}
        Rhs::Call(c) => {
            c.args.iter().for_each(&mut *f);
            f(&c.input);
        }
        Rhs::Builtin(c) => c.args.iter().chain(&c.last).for_each(f),
        Rhs::Tuple(xs) => xs.iter().for_each(f),
        Rhs::Same(a, b) => {
            f(a);
            f(b);
        }
        Rhs::Method(m) => m.args.iter().chain(&m.last).for_each(f),
        Rhs::Case(c) => f(&c.on),
        Rhs::Tag(t) => t.value.iter().for_each(f),
        Rhs::Closure(c) => c.captures.iter().for_each(|(o, _)| f(&Atom::Local(*o))),
        Rhs::Apply(a) => {
            f(&a.f);
            a.args.iter().chain(&a.last).chain(&a.handed).for_each(f);
        }
    }
}

fn rhs_blocks(r: &Rhs) -> Vec<&Block> {
    match r {
        Rhs::Case(c) => c.arms.iter().map(|a| &a.body).collect(),
        Rhs::Closure(c) => vec![&c.body],
        Rhs::Scope(b) | Rhs::Define(_, b) => vec![b],
        _ => Vec::new(),
    }
}

/// How many times statement `s` reads each local itself.
pub(super) fn count_atoms(s: &Stmt, out: &mut HashMap<LocalId, u32>) {
    let mut add = |a: &Atom| {
        if let Atom::Local(l) = a {
            *out.entry(*l).or_default() += 1;
        }
    };
    match &s.kind {
        StmtKind::Let(_, r) | StmtKind::Do(r) => rhs_atoms(r, &mut add),
        StmtKind::SetGlobal(_, a) | StmtKind::Unpack(_, a) => add(a),
    }
}

/// `Gen::cycles` of the program `p`.
pub(super) fn cycles(p: &Program) -> Vec<HashSet<FnId>> {
    let generic = |f: &FnDef| f.params.iter().any(|q| q.kind == ParamKind::Fn);
    let calls: Vec<HashSet<FnId>> = p
        .fns
        .iter()
        .map(|f| {
            let mut out = HashSet::new();
            if generic(f) {
                calls_in(&f.body, &mut out);
                out.retain(|&h| generic(p.function(h)));
            }
            out
        })
        .collect();
    let reach: Vec<HashSet<FnId>> = (0..calls.len())
        .map(|i| {
            let mut seen = HashSet::new();
            let mut todo: Vec<FnId> = calls[i].iter().copied().collect();
            while let Some(h) = todo.pop() {
                if seen.insert(h) {
                    todo.extend(calls[h as usize].iter().copied());
                }
            }
            seen
        })
        .collect();
    (0..calls.len()).map(|i| calls[i].iter().copied().filter(|&h| reach[h as usize].contains(&(i as FnId))).collect()).collect()
}

/// The functions `b` calls, inside its blocks too, self tail calls left out.
fn calls_in(b: &Block, out: &mut HashSet<FnId>) {
    if tenon_lang::rt::stack_low() {
        return tenon_lang::rt::on_new_stack(|| calls_in(b, out));
    }
    for s in &b.stmts {
        if let StmtKind::Let(_, r) | StmtKind::Do(r) = &s.kind {
            if let Rhs::Call(c) = r
                && !matches!(c.tail, Tail::Loop { .. })
            {
                out.insert(c.f);
            }
            for blk in rhs_blocks(r) {
                calls_in(blk, out);
            }
        }
    }
}

/// Whether a call of the function `me` in `b` calls it in tail position giving its function
/// parameter `q`, its `k`-th, an argument other than `q`.
pub(super) fn gives_new(b: &Block, me: FnId, k: usize, q: LocalId) -> bool {
    if tenon_lang::rt::stack_low() {
        return tenon_lang::rt::on_new_stack(|| gives_new(b, me, k, q));
    }
    b.stmts.iter().any(|s| match &s.kind {
        StmtKind::Let(_, r) | StmtKind::Do(r) => {
            let here = matches!(r, Rhs::Call(c) if c.f == me && c.tail == Tail::Loop { through: false } && c.args.get(k) != Some(&Atom::Local(q)));
            here || rhs_blocks(r).into_iter().any(|b| gives_new(b, me, k, q))
        }
        _ => false,
    })
}

/// Whether the statement `s` binds the local `l`, inside its blocks too.
pub(super) fn stmt_binds(s: &Stmt, l: LocalId) -> bool {
    match &s.kind {
        StmtKind::Let(x, r) => *x == l || rhs_binds(r, l),
        StmtKind::Do(r) => rhs_binds(r, l),
        StmtKind::Unpack(ls, _) => ls.contains(&Some(l)),
        StmtKind::SetGlobal(..) => false,
    }
}

/// Whether `b` binds the local `l`, inside its blocks too.
pub(super) fn binds(b: &Block, l: LocalId) -> bool {
    if tenon_lang::rt::stack_low() {
        return tenon_lang::rt::on_new_stack(|| binds(b, l));
    }
    b.stmts.iter().any(|s| stmt_binds(s, l))
}

/// The locals `b` binds, inside its blocks too.
pub(super) fn bound_in(b: &Block, out: &mut Vec<LocalId>) {
    if tenon_lang::rt::stack_low() {
        return tenon_lang::rt::on_new_stack(|| bound_in(b, out));
    }
    for s in &b.stmts {
        match &s.kind {
            StmtKind::Let(x, r) => {
                out.push(*x);
                rhs_bound(r, out);
            }
            StmtKind::Do(r) => rhs_bound(r, out),
            StmtKind::Unpack(ls, _) => out.extend(ls.iter().flatten().copied()),
            StmtKind::SetGlobal(..) => {}
        }
    }
}

fn rhs_bound(r: &Rhs, out: &mut Vec<LocalId>) {
    if let Rhs::Case(c) = r {
        out.extend(c.arms.iter().filter_map(|a| a.bind));
    }
    for b in rhs_blocks(r) {
        bound_in(b, out);
    }
}

fn rhs_binds(r: &Rhs, l: LocalId) -> bool {
    let arms = match r {
        Rhs::Case(c) => c.arms.iter().any(|a| a.bind == Some(l)),
        _ => false,
    };
    arms || rhs_blocks(r).into_iter().any(|b| binds(b, l))
}

/// The locals `b` reads that it does not bind, `params` bound.
pub(super) fn free_locals(b: &Block, params: &[LocalId]) -> Vec<LocalId> {
    let mut bound: HashSet<LocalId> = params.iter().copied().collect();
    let mut used = Vec::new();
    free_in(b, &mut bound, &mut used);
    let mut seen = HashSet::new();
    used.retain(|l| seen.insert(*l));
    used
}

fn free_in(b: &Block, bound: &mut HashSet<LocalId>, used: &mut Vec<LocalId>) {
    if tenon_lang::rt::stack_low() {
        return tenon_lang::rt::on_new_stack(|| free_in(b, bound, used));
    }
    let read = |a: &Atom, bound: &HashSet<LocalId>, used: &mut Vec<LocalId>| {
        if let Atom::Local(l) = a
            && !bound.contains(l)
        {
            used.push(*l);
        }
    };
    for s in &b.stmts {
        match &s.kind {
            StmtKind::Let(_, r) | StmtKind::Do(r) => {
                rhs_atoms(r, &mut |a| read(a, bound, used));
                match r {
                    Rhs::Closure(c) => {
                        let mut inner = bound.clone();
                        inner.extend(c.params.iter().copied().chain(c.handed).chain(c.captures.iter().map(|(_, i)| *i)));
                        free_in(&c.body, &mut inner, used);
                    }
                    Rhs::Case(c) => {
                        for a in &c.arms {
                            let mut inner = bound.clone();
                            inner.extend(a.bind);
                            free_in(&a.body, &mut inner, used);
                        }
                    }
                    Rhs::Scope(blk) | Rhs::Define(_, blk) => free_in(blk, bound, used),
                    _ => {}
                }
                if let StmtKind::Let(l, _) = &s.kind {
                    bound.insert(*l);
                }
            }
            StmtKind::SetGlobal(_, a) => read(a, bound, used),
            StmtKind::Unpack(ls, a) => {
                read(a, bound, used);
                bound.extend(ls.iter().flatten().copied());
            }
        }
    }
    read(&b.ret, bound, used);
}
