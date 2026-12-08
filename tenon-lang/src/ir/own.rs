//! Ownership: which value parameters a function only reads (borrowed: the caller keeps them)
//! and which it keeps or passes on (taken), found together for all functions as Lean's borrow
//! inference does; and in each statement the locals read there for the last time, which it may
//! move instead of copying.

use super::*;
use std::collections::BTreeSet;

/// `p`, monomorphic, with the ownership of each parameter and the last use of each local marked.
pub fn ownership(p: &Program) -> Program {
    let mut p = p.clone();
    for f in &mut p.fns {
        for q in &mut f.params {
            q.own = match q.kind {
                ParamKind::Fn => Own::Borrow,
                ParamKind::Value => Own::Borrow,
            };
        }
    }
    loop {
        let takes: Vec<Vec<bool>> = p.fns.iter().map(|f| f.params.iter().map(|q| q.own == Own::Take).collect()).collect();
        let mut changed = false;
        for i in 0..p.fns.len() {
            let taken = taken(&p.fns[i], &takes);
            let f = &mut p.fns[i];
            for q in &mut f.params {
                if q.kind == ParamKind::Value && q.own == Own::Borrow && taken.contains(&q.local) && !is_word(&f.locals[q.local as usize].ty) {
                    q.own = Own::Take;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    let borrowed: Vec<BTreeSet<LocalId>> = p.fns.iter().map(|f| f.params.iter().filter(|q| q.own == Own::Borrow).map(|q| q.local).collect()).collect();
    let takes: Vec<Vec<bool>> = p.fns.iter().map(|f| f.params.iter().map(|q| q.own == Own::Take).collect()).collect();
    for (i, f) in p.fns.iter_mut().enumerate() {
        moves(f, &borrowed[i], &takes);
    }
    moves(&mut p.main, &BTreeSet::new(), &takes);
    p.stage = Stage::Owned;
    p
}

/// The locals `f` keeps or passes on where a parameter of a callee is taken (`takes`).
fn taken(f: &FnDef, takes: &[Vec<bool>]) -> BTreeSet<LocalId> {
    let mut out = BTreeSet::new();
    taken_in(&f.body, takes, &mut out, true);
    let mut alias = Vec::new();
    aliases(&f.body, &mut alias);
    loop {
        let more: Vec<LocalId> = alias.iter().filter(|(x, y)| out.contains(x) && !out.contains(y)).map(|(_, y)| *y).collect();
        if more.is_empty() {
            return out;
        }
        out.extend(more);
    }
}

/// Each temporary bound to a local as it is, and that local: taking the copy takes the local.
fn aliases(b: &Block, out: &mut Vec<(LocalId, LocalId)>) {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| aliases(b, out));
    }
    for s in &b.stmts {
        if let StmtKind::Let(x, Rhs::Atom(Atom::Local(y))) = &s.kind {
            out.push((*x, *y));
        }
        if let StmtKind::Let(_, r) | StmtKind::Do(r) = &s.kind {
            for inner in inner_blocks(r) {
                aliases(inner, out);
            }
        }
    }
}

fn taken_in(b: &Block, takes: &[Vec<bool>], out: &mut BTreeSet<LocalId>, top: bool) {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| taken_in(b, takes, out, top));
    }
    let take = |a: &Atom, out: &mut BTreeSet<LocalId>| {
        if let Atom::Local(l) = a {
            out.insert(*l);
        }
    };
    for s in &b.stmts {
        match &s.kind {
            StmtKind::SetGlobal(_, a) | StmtKind::Unpack(_, a) => take(a, out),
            StmtKind::Let(_, Rhs::Atom(Atom::Local(_))) => {}
            StmtKind::Let(_, r) | StmtKind::Do(r) => match r {
                Rhs::Closure(c) => {
                    c.captures.iter().for_each(|(o, _)| {
                        out.insert(*o);
                    });
                    taken_in(&c.body, takes, out, false);
                }
                Rhs::Case(c) => c.arms.iter().for_each(|a| taken_in(&a.body, takes, out, false)),
                Rhs::Scope(b) | Rhs::Define(_, b) => taken_in(b, takes, out, top),
                r => consumed(r, takes, &mut |a| take(a, out)),
            },
        }
    }
    let _ = top;
    take(&b.ret, out);
}

/// `f` on each atom `r` keeps or passes on: given to a parameter the callee takes (a host
/// function's as its `Typed` says, borrowed where it says nothing), put in a value, returned.
fn consumed(r: &Rhs, takes: &[Vec<bool>], f: &mut dyn FnMut(&Atom)) {
    let host = |c: &Callee, k: usize| c.host.as_ref().and_then(|h| h.sig.as_ref()?.args().get(k)).is_some_and(|p| !p.borrowed);
    let host_arg = |c: &BuiltinCall, k: usize| c.host_param(k).is_some_and(|p| !p.borrowed);
    match r {
        Rhs::Atom(a) | Rhs::Freeze(a) | Rhs::Then(a, _) => f(a),
        Rhs::Convert(c, a) => match c {
            Conv::Builtin { callee, .. } if !host(callee, 0) => {}
            _ => f(a),
        },
        Rhs::Call(c) => {
            for (k, a) in c.args.iter().enumerate() {
                if takes.get(c.f as usize).and_then(|t| t.get(k)).copied().unwrap_or(true) {
                    f(a);
                }
            }
            f(&c.input);
        }
        Rhs::Builtin(c) => c.args.iter().chain(&c.last).enumerate().filter(|(k, _)| host_arg(c, *k)).for_each(|(_, a)| f(a)),
        Rhs::Method(m) => m.args.iter().chain(&m.last).for_each(f),
        Rhs::Tuple(xs) => xs.iter().for_each(f),
        Rhs::Tag(t) => t.value.iter().for_each(f),
        Rhs::Apply(a) => a.args.iter().chain(&a.last).chain(&a.handed).for_each(f),
        Rhs::Global(_) | Rhs::Same(..) | Rhs::Case(_) | Rhs::Closure(_) | Rhs::Scope(_) | Rhs::Define(..) => {}
    }
}

/// Marks in `f` the last read of each local a statement may move: not one borrowed, shared with
/// a function argument, bound again, read inside a closure, or of a type copied as a word.
fn moves(f: &mut FnDef, borrowed: &BTreeSet<LocalId>, takes: &[Vec<bool>]) {
    let movable: Vec<bool> = f
        .locals
        .iter()
        .enumerate()
        .map(|(i, l)| {
            let kind = matches!(l.kind, LocalKind::Temp | LocalKind::Param | LocalKind::Input | LocalKind::ClosureParam);
            kind && !l.shared && !borrowed.contains(&(i as LocalId)) && !is_word(&l.ty) && !matches!(l.ty, Ty::Fn(..) | Ty::Nothing)
        })
        .collect();
    let mut body = std::mem::take(&mut f.body);
    let free = Free::of(&body);
    let refs = through_all(&free);
    block_moves(&mut body, &BTreeSet::new(), &movable, &refs, &free, takes);
    f.body = body;
}

fn is_word(t: &Ty) -> bool {
    matches!(t, Ty::Foreign(e, _) if e.ty().carrier == crate::host::rep::Carrier::Word)
}

/// For each closure of a body, by its place, the locals its body reads that the body does not
/// bind, its parameters and the value it is handed left out; and the by-reference closures by
/// the local each is bound to.
pub(super) struct Free {
    of: crate::hash::FastMap<usize, BTreeSet<LocalId>>,
    by_ref: Vec<(LocalId, usize)>,
}

impl Free {
    pub(super) fn of(b: &Block) -> Free {
        let mut w = FreeWalk { at: 0, bound: Default::default(), free: Free { of: Default::default(), by_ref: Vec::new() } };
        w.block(b, &mut Vec::new());
        w.free
    }

    pub(super) fn get(&self, c: &Closure) -> &BTreeSet<LocalId> {
        &self.of[&(std::ptr::from_ref(c) as usize)]
    }
}

/// `Free::of`: each binding numbered in the order of the walk, so that a closure's body binds a
/// local where the local's last binding so far is numbered after the body's start.
struct FreeWalk {
    at: u32,
    bound: crate::hash::FastMap<LocalId, u32>,
    free: Free,
}

impl FreeWalk {
    fn bind(&mut self, l: LocalId) {
        self.at += 1;
        self.bound.insert(l, self.at);
    }

    fn block(&mut self, b: &Block, reads: &mut Vec<LocalId>) {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.block(b, reads));
        }
        let read = |a: &Atom, reads: &mut Vec<LocalId>| {
            if let Atom::Local(l) = a {
                reads.push(*l);
            }
        };
        for s in &b.stmts {
            match &s.kind {
                StmtKind::SetGlobal(_, a) => read(a, reads),
                StmtKind::Unpack(ls, a) => {
                    read(a, reads);
                    ls.iter().flatten().for_each(|l| self.bind(*l));
                }
                StmtKind::Let(_, r) | StmtKind::Do(r) => {
                    rhs_atoms(r, &mut |a| read(a, reads));
                    match r {
                        Rhs::Case(c) => {
                            for a in &c.arms {
                                a.bind.iter().for_each(|l| self.bind(*l));
                                self.block(&a.body, reads);
                            }
                        }
                        Rhs::Scope(b) | Rhs::Define(_, b) => self.block(b, reads),
                        Rhs::Closure(c) => {
                            if let StmtKind::Let(l, _) = &s.kind
                                && c.kind == ClosureKind::ByRef
                            {
                                self.free.by_ref.push((*l, std::ptr::from_ref::<Closure>(c) as usize));
                            }
                            reads.extend(c.captures.iter().map(|(o, _)| *o));
                            self.closure(c, reads);
                        }
                        _ => {}
                    }
                    if let StmtKind::Let(l, _) = &s.kind {
                        self.bind(*l);
                    }
                }
            }
        }
        read(&b.ret, reads);
    }

    fn closure(&mut self, c: &Closure, reads: &mut Vec<LocalId>) {
        c.params.iter().chain(&c.handed).chain(c.captures.iter().map(|(_, i)| i)).for_each(|l| self.bind(*l));
        let start = self.at;
        let mut inner = Vec::new();
        self.block(&c.body, &mut inner);
        let free: BTreeSet<LocalId> = inner.into_iter().filter(|l| self.bound.get(l).is_none_or(|at| *at <= start) && !c.params.contains(l) && c.handed != Some(*l)).collect();
        reads.extend(free.iter().copied());
        self.free.of.insert(std::ptr::from_ref(c) as usize, free);
    }
}

pub(super) fn inner_blocks(r: &Rhs) -> Vec<&Block> {
    match r {
        Rhs::Case(c) => c.arms.iter().map(|a| &a.body).collect(),
        Rhs::Closure(c) => vec![&c.body],
        Rhs::Scope(b) | Rhs::Define(_, b) => vec![b],
        _ => Vec::new(),
    }
}

/// `f` on each atom `r` reads directly, not in its blocks.
pub(super) fn rhs_atoms(r: &Rhs, f: &mut dyn FnMut(&Atom)) {
    match r {
        Rhs::Atom(a) | Rhs::Freeze(a) | Rhs::Then(a, _) | Rhs::Convert(_, a) => f(a),
        Rhs::Call(c) => c.args.iter().chain(std::iter::once(&c.input)).for_each(f),
        Rhs::Builtin(c) => c.args.iter().chain(&c.last).for_each(f),
        Rhs::Method(m) => m.args.iter().chain(&m.last).for_each(f),
        Rhs::Tuple(xs) => xs.iter().for_each(f),
        Rhs::Same(a, b) => {
            f(a);
            f(b);
        }
        Rhs::Case(c) => f(&c.on),
        Rhs::Tag(t) => t.value.iter().for_each(f),
        Rhs::Apply(a) => std::iter::once(&a.f).chain(&a.args).chain(&a.last).chain(&a.handed).for_each(f),
        Rhs::Global(_) | Rhs::Closure(_) | Rhs::Scope(_) | Rhs::Define(..) => {}
    }
}

/// For each local a by-reference closure is bound to, the locals of the run it reads, also
/// through the closures it reads, and those they read, and so on.
type Refs = crate::hash::FastMap<LocalId, BTreeSet<LocalId>>;

/// `Refs` of the by-reference closures of `free`.
fn through_all(free: &Free) -> Refs {
    let reads: crate::hash::FastMap<LocalId, &BTreeSet<LocalId>> = free.by_ref.iter().map(|(l, c)| (*l, &free.of[c])).collect();
    let mut all = Refs::default();
    let mut order: Vec<LocalId> = reads.keys().copied().collect();
    order.sort_unstable();
    for l in order {
        through_one(l, &reads, &mut all, &mut Vec::new());
    }
    all
}

fn through_one(l: LocalId, reads: &crate::hash::FastMap<LocalId, &BTreeSet<LocalId>>, all: &mut Refs, on: &mut Vec<LocalId>) {
    if all.contains_key(&l) {
        return;
    }
    let Some(used) = reads.get(&l) else { return };
    let mut out = (*used).clone();
    on.push(l);
    for k in used.iter().filter(|k| reads.contains_key(k)) {
        if on.contains(k) {
            let mut todo: Vec<LocalId> = vec![*k];
            let mut seen = BTreeSet::new();
            while let Some(j) = todo.pop() {
                if seen.insert(j)
                    && let Some(js) = reads.get(&j)
                {
                    out.extend(js.iter().copied());
                    todo.extend(js.iter().copied());
                }
            }
            continue;
        }
        crate::interp::eval::deep(|| through_one(*k, reads, all, on));
        out.extend(all[k].iter().copied());
    }
    on.pop();
    all.insert(l, out);
}

/// Adds to `out` the locals the by-reference closures among `ls` read, and those the closures
/// they read read, and so on.
fn reads_through(ls: &BTreeSet<LocalId>, refs: &Refs, out: &mut BTreeSet<LocalId>) {
    for l in ls {
        if let Some(rs) = refs.get(l) {
            out.extend(rs.iter().copied());
        }
    }
}

/// Marks the moves of the statements of `b`, `after` the locals read after it; gives those read
/// in it or after.
fn block_moves(b: &mut Block, after: &BTreeSet<LocalId>, movable: &[bool], refs: &Refs, free: &Free, takes: &[Vec<bool>]) -> BTreeSet<LocalId> {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| block_moves(b, after, movable, refs, free, takes));
    }
    let mut live = after.clone();
    if let Atom::Local(l) = b.ret {
        live.insert(l);
    }
    for s in b.stmts.iter_mut().rev() {
        let mut direct = BTreeSet::new();
        if let StmtKind::Let(_, r) | StmtKind::Do(r) = &s.kind {
            rhs_atoms(r, &mut |a| {
                if let Atom::Local(l) = a {
                    direct.insert(*l);
                }
            });
        }
        if let StmtKind::SetGlobal(_, Atom::Local(l)) | StmtKind::Unpack(_, Atom::Local(l)) = &s.kind {
            direct.insert(*l);
        }
        let mut through = BTreeSet::new();
        reads_through(&direct, refs, &mut through);
        let mut inner = BTreeSet::new();
        if let StmtKind::Let(_, r) | StmtKind::Do(r) = &mut s.kind {
            match r {
                Rhs::Case(c) => {
                    for a in c.arms.iter_mut() {
                        inner.extend(block_moves(&mut a.body, &live, movable, refs, free, takes));
                    }
                }
                Rhs::Scope(b) | Rhs::Define(_, b) => inner.extend(block_moves(b, &live, movable, refs, free, takes)),
                Rhs::Closure(c) => {
                    let outer = free.get(c);
                    block_moves(&mut c.body, outer, movable, refs, free, takes);
                    // What a closure bound in the body reads through others, the body reads too.
                    reads_through(outer, refs, &mut through);
                    through.extend(outer.iter().copied());
                    through.extend(c.captures.iter().map(|(o, _)| *o));
                }
                _ => {}
            }
        }
        let mut kept = BTreeSet::new();
        match &s.kind {
            StmtKind::Let(_, r) | StmtKind::Do(r) => consumed(r, takes, &mut |a| {
                if let Atom::Local(l) = a {
                    kept.insert(*l);
                }
            }),
            StmtKind::SetGlobal(_, Atom::Local(l)) | StmtKind::Unpack(_, Atom::Local(l)) => {
                kept.insert(*l);
            }
            _ => {}
        }
        let mut moved: Vec<LocalId> = kept.iter().copied().filter(|l| !live.contains(l) && !through.contains(l) && !inner.contains(l) && movable.get(*l as usize).copied().unwrap_or(false)).collect();
        moved.sort_unstable();
        s.moves = moved;
        if let StmtKind::Let(l, _) = &s.kind {
            live.remove(l);
        }
        if let StmtKind::Unpack(ls, _) = &s.kind {
            for l in ls.iter().flatten() {
                live.remove(l);
            }
        }
        live.extend(direct);
        live.extend(through);
        live.extend(inner);
    }
    live
}
