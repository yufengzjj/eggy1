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
    let mut src = Whole(p);
    let mut m = Insts::default();
    let main = m.make_main(&mut src, &p.main).map_err(Error::new)?;
    for (i, f) in p.fns.iter().enumerate() {
        if f.vars == 0 && f.dicts.is_empty() {
            m.reserve(&mut src, i as FnId, Vec::new(), Vec::new()).map_err(Error::new)?;
        }
    }
    m.drain(&mut src).map_err(Error::new)?;
    let mut impls = p.impls.clone();
    m.put_instances(&mut impls);
    Ok(Program {
        stage: Stage::Mono,
        globals: p.globals.clone(),
        impls,
        fns: m.made(),
        main,
        value: p.value.clone(),
        literals: p.literals.clone(),
        names: p.names.clone(),
    })
}

/// `mono` of the program `c` lowered, each function it may call lowered first, as `lower` does,
/// then each instance made on its own as it is asked for, in the order `mono` makes them; what
/// lowering has made of `c` is kept.
pub fn mono_lazily(c: &crate::Compiled) -> Result<Program, Error> {
    c.mono_lazily()
}

/// The number of an instance: a function of a monomorphic program.
pub(crate) type InstId = FnId;

/// The polymorphic functions instances are made of.
pub(crate) trait Polys {
    /// Makes the function `f` ready to read, lowering it where it is not yet.
    fn ready(&mut self, f: FnId) -> Result<(), String>;
    /// The function `f`, ready.
    fn poly(&self, f: FnId) -> &FnDef;
    fn name(&self, f: FnId) -> Sym;
    fn impls(&self) -> &[ImplInfo];
    fn literal_ty(&self, i: LitId) -> Ty;
    /// The function `f`, ready, its body moved out where its only instance may take it, else
    /// none.
    fn take(&mut self, f: FnId) -> Option<FnDef>;
}

/// The functions of a program lowered whole.
struct Whole<'p>(&'p Program);

impl Polys for Whole<'_> {
    fn ready(&mut self, _: FnId) -> Result<(), String> {
        Ok(())
    }

    fn poly(&self, f: FnId) -> &FnDef {
        self.0.function(f)
    }

    fn name(&self, f: FnId) -> Sym {
        self.0.function(f).name
    }

    fn impls(&self) -> &[ImplInfo] {
        &self.0.impls
    }

    fn literal_ty(&self, i: LitId) -> Ty {
        self.0.literals[i as usize].ty.clone()
    }

    fn take(&mut self, _: FnId) -> Option<FnDef> {
        None
    }
}

/// An instance: the function it is made of, the types and dictionaries it is made for, and its
/// body once made.
#[derive(Clone)]
struct Inst {
    poly: FnId,
    key: Arc<InstKey>,
    body: Option<FnDef>,
}

/// The types and dictionaries an instance is made for.
pub(crate) type InstKey = (Vec<Ty>, Vec<DictExpr>);

/// The instances reserved so far, by the function and types each is made of, and those not
/// made yet in the order reserved.
#[derive(Clone, Default)]
pub(crate) struct Insts {
    keys: FastMap<(FnId, Vec<Ty>), InstId>,
    insts: Vec<Inst>,
    /// The instances reserved of each function, by `FnId`.
    count: Vec<usize>,
    queue: std::collections::VecDeque<InstId>,
}

impl Insts {
    /// The instance of `f` of `types` with `dicts`, reserved where it is new.
    pub(crate) fn reserve(&mut self, src: &mut dyn Polys, f: FnId, types: Vec<Ty>, dicts: Vec<DictExpr>) -> Result<InstId, String> {
        let key = (f, types);
        if let Some(id) = self.keys.get(&key) {
            return Ok(*id);
        }
        let (f, types) = key;
        if self.count.len() <= f as usize {
            self.count.resize(f as usize + 1, 0);
        }
        self.count[f as usize] += 1;
        if self.count[f as usize] > MAX_INSTANCES || types.iter().any(|t| depth(t) > MAX_DEPTH) {
            let shown = types.iter().map(super::dump::ty_text).collect::<Vec<_>>().join(",");
            return Err(format!("{} is called with ever larger types ({shown}): a function that calls itself with other types is not made monomorphic", src.name(f)));
        }
        let id = self.insts.len() as InstId;
        self.insts.push(Inst { poly: f, key: Arc::new((types.clone(), dicts)), body: None });
        self.keys.insert((f, types), id);
        self.queue.push_back(id);
        Ok(id)
    }

    /// Makes the instance `id` where it is not made yet, the functions it calls only reserved.
    pub(crate) fn make(&mut self, src: &mut dyn Polys, id: InstId) -> Result<(), String> {
        let inst = &self.insts[id as usize];
        if inst.body.is_some() {
            return Ok(());
        }
        let (f, key) = (inst.poly, inst.key.clone());
        let (types, dicts) = &*key;
        src.ready(f)?;
        let mut g = src.take(f).unwrap_or_else(|| src.poly(f).clone());
        self.instantiate(src, &mut g, types, dicts)?;
        g.inst = types.clone();
        self.insts[id as usize].body = Some(g);
        Ok(())
    }

    /// The top level `main` made monomorphic, the functions it calls reserved.
    pub(crate) fn make_main(&mut self, src: &mut dyn Polys, main: &FnDef) -> Result<FnDef, String> {
        let mut main = main.clone();
        self.instantiate(src, &mut main, &[], &[])?;
        Ok(main)
    }

    /// Makes every instance reserved and not made, in the order reserved.
    pub(crate) fn drain(&mut self, src: &mut dyn Polys) -> Result<(), String> {
        while let Some(id) = self.next() {
            self.make(src, id)?;
        }
        Ok(())
    }

    /// The instance reserved first among those not made yet.
    pub(crate) fn next(&mut self) -> Option<InstId> {
        self.queue.pop_front()
    }

    /// The function the instance `id` is made of, and the types and dictionaries it is made for.
    pub(crate) fn key(&self, id: InstId) -> Option<(FnId, &Arc<InstKey>)> {
        self.insts.get(id as usize).map(|i| (i.poly, &i.key))
    }

    /// The instance `id`, made.
    pub(crate) fn get(&self, id: InstId) -> Option<&FnDef> {
        self.insts.get(id as usize)?.body.as_ref()
    }

    /// Every instance, each made.
    pub(crate) fn made(self) -> Vec<FnDef> {
        self.insts.into_iter().map(|i| i.body.expect("each instance made")).collect()
    }

    /// Each `def` method of `impls` made the list of its instances.
    pub(crate) fn put_instances(&self, impls: &mut [ImplInfo]) {
        for x in impls.iter_mut().flat_map(|i| i.methods.iter_mut()) {
            if let MethodImpl::Def { f, .. } = x {
                let mut fs: Vec<InstId> = self.keys.iter().filter(|((g, _), _)| g == f).map(|(_, id)| *id).collect();
                fs.sort_unstable();
                *x = MethodImpl::Instances(fs);
            }
        }
    }

    /// `f`, a function of `types` given `dicts` for its constraints, with its types and
    /// dictionaries put in place and its calls made calls of instances.
    fn instantiate(&mut self, src: &mut dyn Polys, f: &mut FnDef, types: &[Ty], dicts: &[DictExpr]) -> Result<(), String> {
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
        walk::each_rhs_mut(&mut body, &mut |r| {
            if err.is_some() {
                return;
            }
            if let Rhs::Method(m) = r {
                m.dict = dict(&m.dict);
                m.types = m.types.iter().map(ty).collect();
                match self.method_call(src, m, locals) {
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
                    match self.reserve(src, c.f, ts, ds) {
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
                Rhs::Convert(c, _) | Rhs::Then(_, c) => conv(self, src, c, &ty, &dict, &mut err),
                Rhs::Closure(c) => {
                    if let Some(o) = &mut c.out {
                        conv(self, src, o, &ty, &dict, &mut err);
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
    fn method_call(&mut self, src: &mut dyn Polys, m: &MethodCall, locals: &[Local]) -> Result<Option<Call>, String> {
        let DictExpr::Impl { imp, subs, .. } = &m.dict else { return Ok(None) };
        let info = src.impls().get(*imp as usize).ok_or("a dictionary of an unknown implementation")?;
        let Some(MethodImpl::Def { f, dicts }) = info.methods.get(m.index) else { return Ok(None) };
        let (f, dicts) = (*f, dicts.clone());
        src.ready(f)?;
        let g = src.poly(f);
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
        let atom_ty = |a: &Atom| match a {
            Atom::Word(_, t) | Atom::Float(_, t) => t.clone(),
            Atom::Lit(i) => src.literal_ty(*i),
            Atom::Local(l) => locals[*l as usize].ty.clone(),
            Atom::Nothing => Ty::Nothing,
        };
        let mut s = vec![None; g.vars as usize];
        for (q, a) in g.params.iter().zip(&args) {
            super::lower::match_ty(&g.local(q.local).ty, &atom_ty(a), &mut s);
        }
        if let Some(l) = g.input {
            super::lower::match_ty(&g.local(l).ty, &atom_ty(&input), &mut s);
        }
        let types = s.into_iter().map(|t| t.unwrap_or(Ty::Nothing)).collect();
        let ds = dicts.iter().map(|d| put_dicts(d, subs)).collect();
        let id = self.reserve(src, f, types, ds)?;
        Ok(Some(Call { f: id, types: Vec::new(), dicts: Vec::new(), args, input, depth: 1, tail: Tail::No }))
    }
}

fn conv(m: &mut Insts, src: &mut dyn Polys, c: &mut Conv, ty: &dyn Fn(&Ty) -> Ty, dict: &dyn Fn(&DictExpr) -> DictExpr, err: &mut Option<String>) {
    match c {
        Conv::Fn { f, types, dicts } => {
            let ts: Vec<Ty> = types.iter().map(ty).collect();
            let ds: Vec<DictExpr> = dicts.iter().map(dict).collect();
            match m.reserve(src, *f, ts, ds) {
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
pub(super) fn put_dicts(d: &DictExpr, given: &[DictExpr]) -> DictExpr {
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
