//! The walks over a function's IR that the passes and both backends share: what a right side
//! reads, the blocks inside it, what a statement binds, and the locals a block reads that it does
//! not bind. Each enumerates the variants of `Rhs` here alone.

use super::*;

/// `f` on each atom written in `r`, not in its blocks, in the order it reads them; a closure's
/// copies are not among them (`atoms`).
#[inline]
pub fn operands(r: &Rhs, f: &mut dyn FnMut(&Atom)) {
    match r {
        Rhs::Atom(a) | Rhs::Freeze(a) | Rhs::Then(a, _) | Rhs::Convert(_, a) => f(a),
        Rhs::Global(_) | Rhs::Closure(_) | Rhs::Scope(_) | Rhs::Define(..) => {}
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
        Rhs::Apply(a) => {
            f(&a.f);
            a.args.iter().chain(&a.last).chain(&a.handed).for_each(f);
        }
    }
}

/// `f` on each atom `r` reads itself, not in its blocks: its operands, and the locals a closure
/// copies.
pub fn atoms(r: &Rhs, f: &mut dyn FnMut(&Atom)) {
    match r {
        Rhs::Closure(c) => c.captures.iter().for_each(|(o, _)| f(&Atom::Local(*o))),
        r => operands(r, f),
    }
}

/// The blocks right inside `r`.
pub fn blocks(r: &Rhs) -> impl Iterator<Item = &Block> {
    let (one, arms): (Option<&Block>, &[Arm]) = match r {
        Rhs::Case(c) => (None, &c.arms),
        Rhs::Closure(c) => (Some(&c.body), &[]),
        Rhs::Scope(b) | Rhs::Define(_, b) => (Some(b), &[]),
        _ => (None, &[]),
    };
    one.into_iter().chain(arms.iter().map(|a| &a.body))
}

/// `blocks`, to change.
pub fn blocks_mut(r: &mut Rhs) -> impl Iterator<Item = &mut Block> {
    let (one, arms): (Option<&mut Block>, &mut [Arm]) = match r {
        Rhs::Case(c) => (None, &mut c.arms),
        Rhs::Closure(c) => (Some(&mut c.body), &mut []),
        Rhs::Scope(b) | Rhs::Define(_, b) => (Some(b), &mut []),
        _ => (None, &mut []),
    };
    one.into_iter().chain(arms.iter_mut().map(|a| &mut a.body))
}

/// `f` on each right side in `b`, then on those in the blocks inside it.
pub fn each_rhs_mut(b: &mut Block, f: &mut dyn FnMut(&mut Rhs)) {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| each_rhs_mut(b, f));
    }
    for s in &mut b.stmts {
        if let StmtKind::Let(_, r) | StmtKind::Do(r) = &mut s.kind {
            f(r);
            blocks_mut(r).for_each(|b| each_rhs_mut(b, f));
        }
    }
}

/// The locals the statement `s` binds for the statements after it.
pub fn defines(s: &Stmt) -> impl Iterator<Item = LocalId> + '_ {
    let (one, many): (Option<LocalId>, &[Option<LocalId>]) = match &s.kind {
        StmtKind::Let(l, _) => (Some(*l), &[]),
        StmtKind::Unpack(ls, _) => (None, ls),
        StmtKind::Do(_) | StmtKind::SetGlobal(..) => (None, &[]),
    };
    one.into_iter().chain(many.iter().flatten().copied())
}

/// The locals a closure's body has bound when it starts: its parameters, the value it is handed
/// and its copies.
pub fn closure_binds(c: &Closure) -> impl Iterator<Item = LocalId> + '_ {
    c.params.iter().copied().chain(c.handed).chain(c.captures.iter().map(|(_, i)| *i))
}

/// Whether `f` holds for a local the statement `s` binds, inside its blocks too (a case's arms,
/// not a closure's parameters), asked in the order they are bound.
pub fn any_bound<F: FnMut(LocalId) -> bool>(s: &Stmt, f: &mut F) -> bool {
    match &s.kind {
        StmtKind::Let(x, r) => f(*x) || rhs_any_bound(r, f),
        StmtKind::Do(r) => rhs_any_bound(r, f),
        StmtKind::Unpack(ls, _) => ls.iter().flatten().any(|l| f(*l)),
        StmtKind::SetGlobal(..) => false,
    }
}

fn rhs_any_bound<F: FnMut(LocalId) -> bool>(r: &Rhs, f: &mut F) -> bool {
    let arms = match r {
        Rhs::Case(c) => c.arms.iter().filter_map(|a| a.bind).any(&mut *f),
        _ => false,
    };
    arms || blocks(r).any(|b| block_any_bound(b, f))
}

/// `any_bound` of the statements of `b`.
pub fn block_any_bound<F: FnMut(LocalId) -> bool>(b: &Block, f: &mut F) -> bool {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| block_any_bound(b, f));
    }
    b.stmts.iter().any(|s| any_bound(s, f))
}

/// A walk that follows the scopes of a block: what each statement reads, then the blocks inside
/// it, then what it binds for the statements after it.
pub trait Scoped {
    fn read(&mut self, a: &Atom);
    fn bind(&mut self, l: LocalId);
    /// The closure `c`, bound to `at` where a `Let` binds it, after its copies are read.
    fn closure(&mut self, at: Option<LocalId>, c: &Closure);
    /// An arm of a case, after the case's value is read.
    fn arm(&mut self, a: &Arm);

    fn block(&mut self, b: &Block) {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.block(b));
        }
        for s in &b.stmts {
            self.stmt(s);
        }
        self.read(&b.ret);
    }

    fn stmt(&mut self, s: &Stmt) {
        let at = match &s.kind {
            StmtKind::Let(l, _) => Some(*l),
            _ => None,
        };
        match &s.kind {
            StmtKind::Let(_, r) | StmtKind::Do(r) => {
                atoms(r, &mut |a| self.read(a));
                match r {
                    Rhs::Closure(c) => self.closure(at, c),
                    Rhs::Case(c) => c.arms.iter().for_each(|a| self.arm(a)),
                    Rhs::Scope(b) | Rhs::Define(_, b) => self.block(b),
                    _ => {}
                }
                at.into_iter().for_each(|l| self.bind(l));
            }
            StmtKind::SetGlobal(_, a) => self.read(a),
            StmtKind::Unpack(ls, a) => {
                self.read(a);
                ls.iter().flatten().for_each(|l| self.bind(*l));
            }
        }
    }
}

/// The locals a block or statement reads that it does not bind, each found once, in the order
/// first read: what is bound counted per local, undone by a log as scopes close.
pub struct Unbound {
    bound: Vec<u32>,
    log: Vec<LocalId>,
    seen: Vec<bool>,
    used: Vec<LocalId>,
}

impl Unbound {
    /// For a function of `n` locals.
    pub fn new(n: usize) -> Unbound {
        Unbound { bound: vec![0; n], log: Vec::new(), seen: vec![false; n], used: Vec::new() }
    }

    /// The locals `b` reads that it does not bind, `params` bound, in a function of `n` locals.
    pub fn of(b: &Block, params: &[LocalId], n: usize) -> Vec<LocalId> {
        let mut u = Unbound::new(n);
        params.iter().for_each(|p| u.bind(*p));
        u.block(b);
        u.take()
    }

    /// What was read since the last `take`, every local unbound again.
    pub fn take(&mut self) -> Vec<LocalId> {
        self.back(0);
        for &l in &self.used {
            self.seen[l as usize] = false;
        }
        std::mem::take(&mut self.used)
    }

    fn back(&mut self, mark: usize) {
        while self.log.len() > mark {
            let l = self.log.pop().expect("a bound local");
            self.bound[l as usize] -= 1;
        }
    }
}

impl Scoped for Unbound {
    fn read(&mut self, a: &Atom) {
        if let Atom::Local(l) = a
            && self.bound[*l as usize] == 0
            && !self.seen[*l as usize]
        {
            self.seen[*l as usize] = true;
            self.used.push(*l);
        }
    }

    fn bind(&mut self, l: LocalId) {
        self.bound[l as usize] += 1;
        self.log.push(l);
    }

    fn closure(&mut self, _: Option<LocalId>, c: &Closure) {
        let mark = self.log.len();
        closure_binds(c).for_each(|l| self.bind(l));
        self.block(&c.body);
        self.back(mark);
    }

    fn arm(&mut self, a: &Arm) {
        let mark = self.log.len();
        a.bind.into_iter().for_each(|l| self.bind(l));
        self.block(&a.body);
        self.back(mark);
    }
}
