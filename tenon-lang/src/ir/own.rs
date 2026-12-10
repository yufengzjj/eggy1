//! Ownership: which value parameters a function only reads (borrowed: the caller keeps them)
//! and which it keeps or passes on (taken), found together for all functions as Lean's borrow
//! inference does; and in each statement the locals read there for the last time, which it may
//! move instead of copying.

use super::walk::{Scoped, closure_binds};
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
            for inner in walk::blocks(r) {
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
/// function's as its `Typed` says; where it has none, taken where the declared type holds one
/// held in an `Rc` (`holds_rc`), so the last use can give it up to a function taking `T`, else
/// borrowed), put in a value, returned.
fn consumed(r: &Rhs, takes: &[Vec<bool>], f: &mut dyn FnMut(&Atom)) {
    let host = |c: &Callee, k: usize| c.host.as_ref().and_then(|h| h.sig.as_ref()?.args().get(k)).is_some_and(|p| !p.borrowed);
    let host_arg = |c: &BuiltinCall, k: usize| match c.callee.host.as_ref().and_then(|h| h.sig.as_ref()) {
        Some(_) => c.host_param(k).is_some_and(|p| !p.borrowed),
        None => declared_param(c, k).is_some_and(super::holds_rc),
    };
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

/// Marks in `f` the moves `last_reads` finds.
fn moves(f: &mut FnDef, borrowed: &BTreeSet<LocalId>, takes: &[Vec<bool>]) {
    let mut found = Vec::new();
    last_reads(f, borrowed, takes, &mut |_, m| found.push(m));
    put_moves(&mut f.body, &mut found.into_iter());
}

/// `put` on each statement of `f` and the locals read there for the last time that it may move:
/// not one borrowed, shared with a function argument, read inside a closure, of a type copied as
/// a word, or a variable bound more than once; the statements of a block last first, each after the blocks inside it.
pub(crate) fn last_reads(f: &FnDef, borrowed: &BTreeSet<LocalId>, takes: &[Vec<bool>], put: &mut dyn FnMut(&Stmt, Vec<LocalId>)) {
    let n = f.locals.len();
    let mut bound = vec![0u32; n];
    count_binds(&f.body, &mut bound);
    let movable: Vec<bool> = f
        .locals
        .iter()
        .enumerate()
        .map(|(i, l)| {
            let kind = match l.kind {
                LocalKind::Temp | LocalKind::Param | LocalKind::Input | LocalKind::ClosureParam => true,
                LocalKind::Var => bound[i] == 1,
                LocalKind::Capture => false,
            };
            kind && !l.shared && !borrowed.contains(&(i as LocalId)) && !is_word(&l.ty) && !matches!(l.ty, Ty::Fn(..) | Ty::Nothing)
        })
        .collect();
    let free = Free::of(&f.body, n);
    let refs = Refs::of(&free, &movable);
    let live = Live { on: vec![0; n], epoch: 1, log: Vec::new() };
    let mut w = Moves { movable, refs, free, takes, live, epochs: 1, mark: vec![0; n], stamp: 0, held: Vec::new(), direct: Vec::new(), put };
    w.block(&f.body);
}

/// Adds to `bound` the bindings of each local in `b`, inside its blocks and closures too.
fn count_binds(b: &Block, bound: &mut [u32]) {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| count_binds(b, bound));
    }
    for s in &b.stmts {
        walk::defines(s).for_each(|l| bound[l as usize] += 1);
        if let StmtKind::Let(_, r) | StmtKind::Do(r) = &s.kind {
            match r {
                Rhs::Case(c) => c.arms.iter().filter_map(|a| a.bind).for_each(|l| bound[l as usize] += 1),
                Rhs::Closure(c) => walk::closure_binds(c).for_each(|l| bound[l as usize] += 1),
                _ => {}
            }
            walk::blocks(r).for_each(|b| count_binds(b, bound));
        }
    }
}

/// The moves `last_reads` found, put on the statements of `b` in the order it gives them.
fn put_moves(b: &mut Block, found: &mut impl Iterator<Item = Vec<LocalId>>) {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| put_moves(b, found));
    }
    for s in b.stmts.iter_mut().rev() {
        if let StmtKind::Let(_, r) | StmtKind::Do(r) = &mut s.kind {
            walk::blocks_mut(r).for_each(|b| put_moves(b, found));
        }
        s.moves = found.next().unwrap_or_default();
    }
}

fn is_word(t: &Ty) -> bool {
    matches!(t, Ty::Foreign(e, _) if e.ty().carrier == crate::host::rep::Carrier::Word)
}

/// For each closure of a body, by its place, the locals its body reads that the body does not
/// bind, its parameters and the value it is handed left out, in order; and the by-reference
/// closures by the local each is bound to.
pub(super) struct Free {
    of: crate::hash::FastMap<usize, Vec<LocalId>>,
    by_ref: Vec<(LocalId, usize)>,
}

impl Free {
    /// The closures of `b`, a body of a function of `n` locals.
    pub(super) fn of(b: &Block, n: usize) -> Free {
        let mut w = FreeWalk { at: 0, bound: vec![0; n], inside: 0, reads: Vec::new(), free: Free { of: Default::default(), by_ref: Vec::new() } };
        w.block(b);
        w.free
    }

    pub(super) fn get(&self, c: &Closure) -> &[LocalId] {
        &self.of[&(std::ptr::from_ref(c) as usize)]
    }
}

/// `Free::of`: each binding numbered in the order of the walk (0 for none), so that a closure's
/// body binds a local where the local's last binding so far is numbered after the body's start;
/// `reads` what the closures being walked, `inside` deep, read.
struct FreeWalk {
    at: u32,
    bound: Vec<u32>,
    inside: u32,
    reads: Vec<LocalId>,
    free: Free,
}

impl Scoped for FreeWalk {
    fn read(&mut self, a: &Atom) {
        if let Atom::Local(l) = a
            && self.inside > 0
        {
            self.reads.push(*l);
        }
    }

    fn bind(&mut self, l: LocalId) {
        self.at += 1;
        if l as usize >= self.bound.len() {
            self.bound.resize(l as usize + 1, 0);
        }
        self.bound[l as usize] = self.at;
    }

    fn closure(&mut self, at: Option<LocalId>, c: &Closure) {
        if let Some(l) = at
            && c.kind == ClosureKind::ByRef
        {
            self.free.by_ref.push((l, std::ptr::from_ref::<Closure>(c) as usize));
        }
        closure_binds(c).for_each(|l| self.bind(l));
        let start = self.at;
        let mark = self.reads.len();
        self.inside += 1;
        self.block(&c.body);
        self.inside -= 1;
        let mut free: Vec<LocalId> = self.reads.drain(mark..).filter(|l| self.bound.get(*l as usize).is_none_or(|at| *at <= start) && !c.params.contains(l) && c.handed != Some(*l)).collect();
        free.sort_unstable();
        free.dedup();
        if self.inside > 0 {
            self.reads.extend_from_slice(&free);
        }
        self.free.of.insert(std::ptr::from_ref(c) as usize, free);
    }

    fn arm(&mut self, a: &Arm) {
        a.bind.iter().for_each(|l| self.bind(*l));
        self.block(&a.body);
    }
}

/// For each local a by-reference closure is bound to, the movable locals of the run it reads,
/// also through the closures it reads, and those they read, and so on.
struct Refs {
    /// The place in `sets` of each local's, `u32::MAX` for none.
    at: Vec<u32>,
    sets: Vec<Vec<LocalId>>,
}

impl Refs {
    fn of(free: &Free, movable: &[bool]) -> Refs {
        if free.by_ref.is_empty() {
            return Refs { at: Vec::new(), sets: Vec::new() };
        }
        let mut reads: Vec<Option<&[LocalId]>> = vec![None; movable.len()];
        for (l, c) in &free.by_ref {
            if *l as usize >= reads.len() {
                reads.resize(*l as usize + 1, None);
            }
            reads[*l as usize] = Some(&free.of[c]);
        }
        let mut w = Through { reads, movable, all: Vec::new(), done: Vec::new(), on: Vec::new() };
        w.done = vec![u32::MAX; w.reads.len()];
        for l in 0..w.reads.len() as LocalId {
            w.one(l);
        }
        Refs { at: w.done, sets: w.all }
    }

    fn get(&self, l: LocalId) -> &[LocalId] {
        match self.at.get(l as usize) {
            Some(i) if *i != u32::MAX => &self.sets[*i as usize],
            _ => &[],
        }
    }
}

/// `Refs::of`: `reads` the free locals of the closure each local is bound to, `done` the place
/// in `all` of those found, `on` those being found.
struct Through<'a> {
    reads: Vec<Option<&'a [LocalId]>>,
    movable: &'a [bool],
    all: Vec<Vec<LocalId>>,
    done: Vec<u32>,
    on: Vec<LocalId>,
}

impl<'a> Through<'a> {
    fn reads(&self, l: LocalId) -> Option<&'a [LocalId]> {
        self.reads.get(l as usize).copied().flatten()
    }

    fn movable(&self, l: LocalId) -> bool {
        self.movable.get(l as usize).copied().unwrap_or(false)
    }

    fn one(&mut self, l: LocalId) {
        if self.done[l as usize] != u32::MAX {
            return;
        }
        let Some(used) = self.reads(l) else { return };
        let mut out: Vec<LocalId> = used.iter().copied().filter(|x| self.movable(*x)).collect();
        self.on.push(l);
        for k in used.iter().copied() {
            if self.reads(k).is_none() {
                continue;
            }
            if self.on.contains(&k) {
                let mut todo: Vec<LocalId> = vec![k];
                let mut seen = BTreeSet::new();
                while let Some(j) = todo.pop() {
                    if seen.insert(j)
                        && let Some(js) = self.reads(j)
                    {
                        out.extend(js.iter().copied().filter(|x| self.movable(*x)));
                        todo.extend_from_slice(js);
                    }
                }
                continue;
            }
            crate::interp::eval::deep(|| self.one(k));
            out.extend_from_slice(&self.all[self.done[k as usize] as usize]);
        }
        out.sort_unstable();
        out.dedup();
        self.on.pop();
        self.done[l as usize] = self.all.len() as u32;
        self.all.push(out);
    }
}

/// The movable locals read after the statement being walked: those whose entry is `epoch`, each
/// change logged so that `undo` puts back what was before.
struct Live {
    on: Vec<u32>,
    epoch: u32,
    log: Vec<(LocalId, u32)>,
}

impl Live {
    fn has(&self, l: LocalId) -> bool {
        self.on[l as usize] == self.epoch
    }

    fn add(&mut self, l: LocalId) {
        let x = &mut self.on[l as usize];
        if *x != self.epoch {
            self.log.push((l, *x));
            *x = self.epoch;
        }
    }

    fn remove(&mut self, l: LocalId) {
        let x = &mut self.on[l as usize];
        if *x == self.epoch {
            self.log.push((l, *x));
            *x = 0;
        }
    }

    fn undo(&mut self, to: usize) {
        while self.log.len() > to {
            let (l, v) = self.log.pop().expect("a change");
            self.on[l as usize] = v;
        }
    }
}

/// `last_reads` of a function, its movable locals alone tracked. A statement's blocks are walked
/// in `live` as it is after the statement, then put back: a case's arms and a scope (adding to
/// `held` what they read), a closure's body (under an `epoch` of its own, its free locals read
/// after it); `mark` numbers by `stamp` what is already in `held`.
struct Moves<'a> {
    movable: Vec<bool>,
    refs: Refs,
    free: Free,
    takes: &'a [Vec<bool>],
    live: Live,
    epochs: u32,
    mark: Vec<u32>,
    stamp: u32,
    held: Vec<LocalId>,
    direct: Vec<LocalId>,
    put: &'a mut dyn FnMut(&Stmt, Vec<LocalId>),
}

impl Moves<'_> {
    fn movable(&self, l: LocalId) -> bool {
        self.movable.get(l as usize).copied().unwrap_or(false)
    }

    fn block(&mut self, b: &Block) {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.block(b));
        }
        if let Atom::Local(l) = b.ret
            && self.movable(l)
        {
            self.live.add(l);
        }
        for s in b.stmts.iter().rev() {
            self.stmt(s);
        }
    }

    fn stmt(&mut self, s: &Stmt) {
        let def = match &s.kind {
            StmtKind::Let(d, _) => Some(*d),
            _ => None,
        };
        let from = self.held.len();
        let (mut arms, mut def_kills) = (0, 0);
        let mut closure = None;
        if let StmtKind::Let(_, r) | StmtKind::Do(r) = &s.kind {
            match r {
                Rhs::Case(c) => {
                    for a in &c.arms {
                        def_kills += self.arm(&a.body, def);
                        arms += 1;
                    }
                }
                Rhs::Scope(b) | Rhs::Define(_, b) => {
                    def_kills += self.arm(b, def);
                    arms = 1;
                }
                Rhs::Closure(c) => {
                    self.body(c);
                    closure = Some(c);
                }
                _ => {}
            }
        }
        self.stamp += 1;
        let st = self.stamp;
        for l in &self.held[from..] {
            self.mark[*l as usize] = st;
        }
        let mut direct = std::mem::take(&mut self.direct);
        direct.clear();
        match &s.kind {
            StmtKind::Let(_, r) | StmtKind::Do(r) => walk::operands(r, &mut |a| {
                if let Atom::Local(l) = a {
                    direct.push(*l);
                }
            }),
            StmtKind::SetGlobal(_, Atom::Local(l)) | StmtKind::Unpack(_, Atom::Local(l)) => direct.push(*l),
            _ => {}
        }
        let (mark, held, movable) = (&mut self.mark, &mut self.held, &self.movable);
        let mut hold = |l: LocalId| {
            if movable.get(l as usize).copied().unwrap_or(false) && mark[l as usize] != st {
                mark[l as usize] = st;
                held.push(l);
            }
        };
        for l in &direct {
            self.refs.get(*l).iter().for_each(|x| hold(*x));
        }
        if let Some(c) = closure {
            // What a closure bound in the body reads through others, the body reads too.
            for k in self.free.get(c) {
                self.refs.get(*k).iter().for_each(|x| hold(*x));
                hold(*k);
            }
            c.captures.iter().for_each(|(o, _)| hold(*o));
        }
        let mut moved = Vec::new();
        let mut keep = |a: &Atom| {
            if let Atom::Local(l) = a
                && self.movable(*l)
                && !self.live.has(*l)
                && self.mark[*l as usize] != st
            {
                moved.push(*l);
            }
        };
        match &s.kind {
            StmtKind::Let(_, r) | StmtKind::Do(r) => consumed(r, self.takes, &mut keep),
            StmtKind::SetGlobal(_, a) | StmtKind::Unpack(_, a) => keep(a),
        }
        moved.sort_unstable();
        moved.dedup();
        (self.put)(s, moved);
        for l in walk::defines(s) {
            if self.movable(l) && !(arms > 0 && self.live.has(l) && def_kills < arms) {
                self.live.remove(l);
            }
        }
        for l in &direct {
            if self.movable(*l) {
                self.live.add(*l);
            }
        }
        for l in self.held.drain(from..) {
            self.live.add(l);
        }
        self.direct = direct;
    }

    /// Walks `b`, an arm of a case or a scope, adds to `held` what it reads that is not read
    /// after it and puts back `live`; gives 1 where it binds `def` read after it, else 0.
    fn arm(&mut self, b: &Block, def: Option<LocalId>) -> u32 {
        let to = self.live.log.len();
        self.block(b);
        self.stamp += 1;
        let seen = self.stamp;
        let mut kills = 0;
        for i in to..self.live.log.len() {
            let (l, old) = self.live.log[i];
            if self.mark[l as usize] == seen {
                continue;
            }
            self.mark[l as usize] = seen;
            let (was, now) = (old == self.live.epoch, self.live.has(l));
            if !was && now {
                self.held.push(l);
            }
            if was && !now && def == Some(l) {
                kills = 1;
            }
        }
        self.live.undo(to);
        kills
    }

    /// Walks the body of `c` with its free locals read after it, then puts back `live`.
    fn body(&mut self, c: &Closure) {
        let (to, outer) = (self.live.log.len(), self.live.epoch);
        self.epochs += 1;
        self.live.epoch = self.epochs;
        for l in self.free.get(c) {
            if self.movable.get(*l as usize).copied().unwrap_or(false) {
                self.live.add(*l);
            }
        }
        self.block(&c.body);
        self.live.undo(to);
        self.live.epoch = outer;
    }
}

/// The declared type of argument `k` of the built-in call `c`, the last one's where `k` is past
/// the others.
fn declared_param(c: &BuiltinCall, k: usize) -> Option<&'static Ty> {
    let sig = &crate::host::registry::installed().builtins().get(c.callee.id?)?.sig;
    let p = match (k >= c.args.len(), &sig.last) {
        (true, Some(l)) => l,
        _ => sig.param(k)?,
    };
    Some(&p.ty)
}
