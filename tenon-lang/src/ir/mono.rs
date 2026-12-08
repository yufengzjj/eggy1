//! One function per instance: from the top level and each function without type variables,
//! every call's types and dictionaries put in place in a copy of the function it calls.

use super::*;
use crate::error::Error;
use crate::hash::FastMap;

/// The instances a function may have before its calls are taken as polymorphic recursion.
const MAX_INSTANCES: usize = 256;
/// The nesting of a type past which a function's instances are taken as polymorphic recursion.
const MAX_DEPTH: usize = 24;

/// `p` made monomorphic: each function that is reached, of the top level or of a function
/// without type variables, once for each list of types it is called with, those put in place
/// of its variables and its dictionaries in place of its constraints; a type no code tells
/// made `Nothing`.
pub fn mono(p: &Program) -> Result<Program, Error> {
    let mut m = Mono { p, out: Vec::new(), keys: FastMap::default(), count: vec![0; p.fns.len()], queue: Vec::new() };
    let mut main = p.main.clone();
    m.instantiate(&mut main, &[], &[]).map_err(Error::new)?;
    for (i, f) in p.fns.iter().enumerate() {
        if f.vars == 0 && f.dicts.is_empty() {
            m.instance(i as FnId, Vec::new(), Vec::new()).map_err(Error::new)?;
        }
    }
    while let Some((id, f, types, dicts)) = m.queue.pop() {
        let mut g = p.fns[f as usize].clone();
        m.instantiate(&mut g, &types, &dicts).map_err(Error::new)?;
        g.inst = types;
        m.out[id as usize] = Some(g);
    }
    let mut impls = p.impls.clone();
    for x in impls.iter_mut().flat_map(|i| i.methods.iter_mut()) {
        if let MethodImpl::Def { f, .. } = x {
            let mut fs: Vec<FnId> = m.keys.iter().filter(|((g, _), _)| g == f).map(|(_, id)| *id).collect();
            fs.sort_unstable();
            *x = MethodImpl::Instances(fs);
        }
    }
    Ok(Program {
        stage: Stage::Mono,
        globals: p.globals.clone(),
        impls,
        fns: m.out.into_iter().map(|f| f.expect("each instance made")).collect(),
        main,
        value: p.value.clone(),
        literals: p.literals.clone(),
        names: p.names.clone(),
    })
}

struct Mono<'p> {
    p: &'p Program,
    out: Vec<Option<FnDef>>,
    keys: FastMap<(FnId, Vec<Ty>), FnId>,
    count: Vec<usize>,
    queue: Vec<(FnId, FnId, Vec<Ty>, Vec<DictExpr>)>,
}

impl Mono<'_> {
    /// The instance of `f` of `types` with `dicts`, made later where it is new.
    fn instance(&mut self, f: FnId, types: Vec<Ty>, dicts: Vec<DictExpr>) -> Result<FnId, String> {
        let key = (f, types);
        if let Some(id) = self.keys.get(&key) {
            return Ok(*id);
        }
        let (f, types) = key;
        let g = self.p.function(f);
        self.count[f as usize] += 1;
        if self.count[f as usize] > MAX_INSTANCES || types.iter().any(|t| depth(t) > MAX_DEPTH) {
            let shown = types.iter().map(super::dump::ty_text).collect::<Vec<_>>().join(",");
            return Err(format!("{} is called with ever larger types ({shown}): a function that calls itself with other types is not made monomorphic", g.name));
        }
        let id = self.out.len() as FnId;
        self.out.push(None);
        self.keys.insert((f, types.clone()), id);
        self.queue.insert(0, (id, f, types, dicts));
        Ok(id)
    }

    /// `f`, a function of `types` given `dicts` for its constraints, with its types and
    /// dictionaries put in place and its calls made calls of instances.
    fn instantiate(&mut self, f: &mut FnDef, types: &[Ty], dicts: &[DictExpr]) -> Result<(), String> {
        let vars = f.vars;
        let ty = |t: &Ty| t.map_vars(&mut |k| if k < vars { types.get(k as usize).cloned().unwrap_or(Ty::Nothing) } else { Ty::Nothing });
        let dict = |d: &DictExpr| put_dicts(d, dicts);
        for l in &mut f.locals {
            l.ty = ty(&l.ty);
        }
        f.result = ty(&f.result);
        f.vars = 0;
        f.dicts.clear();
        let mut err = None;
        let mut body = std::mem::take(&mut f.body);
        let locals = &f.locals;
        each_rhs_mut(&mut body, &mut |r| {
            if err.is_some() {
                return;
            }
            if let Rhs::Method(m) = r {
                m.dict = dict(&m.dict);
                m.types = m.types.iter().map(ty).collect();
                match self.method_call(m, locals) {
                    Ok(Some(c)) => *r = Rhs::Call(c),
                    Ok(None) => {}
                    Err(e) => err = Some(e),
                }
                return;
            }
            match r {
                Rhs::Call(c) => {
                    let ts: Vec<Ty> = c.types.iter().map(ty).collect();
                    let ds: Vec<DictExpr> = c.dicts.iter().map(dict).collect();
                    match self.instance(c.f, ts, ds) {
                        Ok(id) => {
                            c.f = id;
                            c.types.clear();
                            c.dicts.clear();
                        }
                        Err(e) => err = Some(e),
                    }
                }
                Rhs::Builtin(b) => {
                    b.types = b.types.iter().map(ty).collect();
                    b.dicts = b.dicts.iter().map(dict).collect();
                }
                Rhs::Convert(c, _) | Rhs::Then(_, c) => conv(self, c, &ty, &dict, &mut err),
                Rhs::Closure(c) => {
                    if let Some(o) = &mut c.out {
                        conv(self, o, &ty, &dict, &mut err);
                    }
                }
                _ => {}
            }
        });
        f.body = body;
        err.map_or(Ok(()), Err)
    }

    /// The call of the instance of the `def` the method `m` runs, by its concrete dictionary,
    /// on the arguments of `m`, whose locals are `locals`; none for a method of another kind.
    fn atom_ty(&self, a: &Atom, locals: &[Local]) -> Ty {
        match a {
            Atom::Word(_, t) | Atom::Float(_, t) => t.clone(),
            Atom::Lit(i) => self.p.literals[*i as usize].ty.clone(),
            Atom::Local(l) => locals[*l as usize].ty.clone(),
            Atom::Nothing => Ty::Nothing,
        }
    }

    fn method_call(&mut self, m: &MethodCall, locals: &[Local]) -> Result<Option<Call>, String> {
        let DictExpr::Impl { imp, subs, .. } = &m.dict else { return Ok(None) };
        let info = self.p.impls.get(*imp as usize).ok_or("a dictionary of an unknown implementation")?;
        let Some(MethodImpl::Def { f, dicts }) = info.methods.get(m.index) else { return Ok(None) };
        let g = self.p.function(*f);
        let mut args: Vec<Atom> = m.args.clone();
        let input = match (g.params.len() == args.len() + 1, &m.last) {
            (true, Some(l)) => {
                args.push(l.clone());
                Atom::Nothing
            }
            (false, Some(l)) if g.input.is_some() => l.clone(),
            _ => Atom::Nothing,
        };
        if args.len() != g.params.len() {
            return Err(format!("{} takes {} arguments; the call of method {} gives {}", g.name, g.params.len(), m.method, args.len()));
        }
        let atom_ty = |a: &Atom| self.atom_ty(a, locals);
        let mut s = vec![None; g.vars as usize];
        for (q, a) in g.params.iter().zip(&args) {
            super::lower::match_ty(&g.local(q.local).ty, &atom_ty(a), &mut s);
        }
        if let Some(l) = g.input {
            super::lower::match_ty(&g.local(l).ty, &atom_ty(&input), &mut s);
        }
        let types = s.into_iter().map(|t| t.unwrap_or(Ty::Nothing)).collect();
        let ds = dicts.iter().map(|d| put_dicts(d, subs)).collect();
        let id = self.instance(*f, types, ds)?;
        Ok(Some(Call { f: id, types: Vec::new(), dicts: Vec::new(), args, input, depth: 1, tail: Tail::No }))
    }
}

fn conv(m: &mut Mono, c: &mut Conv, ty: &dyn Fn(&Ty) -> Ty, dict: &dyn Fn(&DictExpr) -> DictExpr, err: &mut Option<String>) {
    match c {
        Conv::Fn { f, types, dicts } => {
            let ts: Vec<Ty> = types.iter().map(ty).collect();
            let ds: Vec<DictExpr> = dicts.iter().map(dict).collect();
            match m.instance(*f, ts, ds) {
                Ok(id) => {
                    *f = id;
                    types.clear();
                    dicts.clear();
                }
                Err(e) => *err = Some(e),
            }
        }
        Conv::Builtin { types, dicts, .. } => {
            *types = types.iter().map(ty).collect();
            *dicts = dicts.iter().map(dict).collect();
        }
    }
}

/// `d` with the dictionaries of the constraints of the function it is in put in place.
fn put_dicts(d: &DictExpr, given: &[DictExpr]) -> DictExpr {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| put_dicts(d, given));
    }
    match d {
        DictExpr::Param(k) => given.get(*k as usize).cloned().unwrap_or(DictExpr::Param(*k)),
        DictExpr::Impl { tr, imp, subs } => DictExpr::Impl { tr: *tr, imp: *imp, subs: subs.iter().map(|s| put_dicts(s, given)).collect() },
        DictExpr::Tuple { tr, subs } => DictExpr::Tuple { tr: *tr, subs: subs.iter().map(|s| put_dicts(s, given)).collect() },
    }
}

fn depth(t: &Ty) -> usize {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| depth(t));
    }
    match t {
        Ty::Fn(a, b) => 1 + depth(a).max(depth(b)),
        Ty::Returned(t) => depth(t),
        Ty::Tuple(ts) | Ty::Foreign(_, ts) => 1 + ts.iter().map(depth).max().unwrap_or(0),
        Ty::Sum(s) | Ty::Rec(s) => 1 + s.hint.0.as_ref().map_or(0, |h| h.1.iter().map(depth).max().unwrap_or(0)),
        _ => 0,
    }
}

/// `f` on each right side in `b`, in the blocks inside them too.
pub(super) fn each_rhs_mut(b: &mut Block, f: &mut dyn FnMut(&mut Rhs)) {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| each_rhs_mut(b, f));
    }
    for s in &mut b.stmts {
        if let StmtKind::Let(_, r) | StmtKind::Do(r) = &mut s.kind {
            f(r);
            match r {
                Rhs::Case(c) => c.arms.iter_mut().for_each(|a| each_rhs_mut(&mut a.body, f)),
                Rhs::Closure(c) => each_rhs_mut(&mut c.body, f),
                Rhs::Scope(b) | Rhs::Define(_, b) => each_rhs_mut(b, f),
                _ => {}
            }
        }
    }
}
