//! A checked program made into the IR: every rule of how a step, an expression, a call, a
//! junction, a conversion and a function value run decided here once, as statements on atoms.

use super::*;
use crate::sema::ast::{self, Cell, Fun, Head, Holds, Pipe, RoleCall, Slot};
use crate::host::builtins::{BuiltinRef, Impl};
use crate::types::traits::{Core, Method};
use super::rules::{self, ArgKind};
use crate::sema::defs::Def;
use crate::error::Error;
use crate::hash::FastMap;
use crate::sema::program::Compiled;
use crate::interp::run::Gives;
use crate::types::Rep;
use std::sync::Arc;
use crate::sym::Name;
use super::mono::{InstId, InstKey, Insts, Polys};

type R<T> = Result<T, String>;

/// The variables past this one are free: a type nothing tells, which `mono` makes `Nothing`.
pub(super) const FREE: u32 = 1 << 20;

/// Lowers the checked program `c`: its top level and every function it may call.
pub fn lower(c: &Compiled) -> Result<Program, Error> {
    lower_with(c, &[])
}

/// `lower`, with the functions of the full names `exports` and what they call too.
pub fn lower_with(c: &Compiled, exports: &[&str]) -> Result<Program, Error> {
    let mut st = State::new(c);
    st.all_globals(c);
    let (st, r) = lower_main(c, st);
    r.map_err(Error::new)?;
    let names = st.names.clone();
    names.enter(|| Lowering { c, st }.all(exports)).map_err(Error::new)
}

/// What lowering a program has made so far: the functions lowered, those named and not lowered
/// yet, and the numbers given to implementations, globals and function arguments, which later
/// lowering of the program keeps (`Compiled::lower_def`).
pub(crate) struct State {
    fns: Vec<Option<FnDef>>,
    /// The definition and name of each function, by `FnId`.
    named: Vec<(Arc<Def>, Sym)>,
    ids: FastMap<usize, FnId>,
    pending: Vec<FnId>,
    impls: Vec<ImplInfo>,
    impl_ids: FastMap<usize, ImplId>,
    globals: Vec<Global>,
    global_ids: FastMap<usize, GlobalId>,
    keys: FastMap<u64, u32>,
    /// The number `Fun::id` takes for each key, by key.
    serials: Vec<u64>,
    callees: FastMap<usize, Callee>,
    /// Whether each call, by its serial and its arguments, reads no variable of its run.
    closed: FastMap<(u64, usize), bool>,
    /// The same for each argument of a call, by the call's serial and the argument's place.
    closed_args: FastMap<(u64, usize, usize), bool>,
    /// The nodes `fun::closed` found to read no variable of their run.
    alone: crate::sema::ast::Facts<()>,
    names: Arc<text::Names>,
    main: Option<FnDef>,
    /// The position in `vars` of each global, by `GlobalId`.
    global_vars: Vec<usize>,
    /// The implementation of each `ImplId`, and the traits dictionaries name, by full name.
    impl_defs: Vec<Arc<crate::types::traits::ImplDef>>,
    traits: FastMap<Full, Arc<crate::types::traits::Trait>>,
    /// The instances reserved and made so far, and the top level made monomorphic.
    insts: super::mono::Insts,
    main_inst: Option<FnDef>,
}

impl State {
    pub(crate) fn new(c: &Compiled) -> State {
        State {
            fns: Vec::new(),
            named: Vec::new(),
            ids: FastMap::default(),
            pending: Vec::new(),
            impls: Vec::new(),
            impl_ids: FastMap::default(),
            globals: Vec::new(),
            global_ids: FastMap::default(),
            keys: FastMap::default(),
            serials: Vec::new(),
            callees: FastMap::default(),
            closed: FastMap::default(),
            closed_args: FastMap::default(),
            alone: Default::default(),
            names: text::Names::new(c.globals.clone()),
            main: None,
            global_vars: Vec::new(),
            impl_defs: Vec::new(),
            traits: FastMap::default(),
            insts: Default::default(),
            main_inst: None,
        }
    }

    /// Numbers every global variable of `c` in order, as a program lowered whole has them.
    fn all_globals(&mut self, c: &Compiled) {
        let names = self.names.clone();
        names.enter(|| c.globals.vars.iter().for_each(|&i| {
            self.global(i);
        }));
    }

    fn global(&mut self, i: usize) -> GlobalId {
        if let Some(g) = self.global_ids.get(&i) {
            return *g;
        }
        let id = self.globals.len() as GlobalId;
        let ty = crate::interp::vars::type_of(i).unwrap_or(Ty::Nothing);
        let v = crate::interp::vars::var(i);
        self.globals.push(Global { name: v.full(), ty });
        self.global_ids.insert(i, id);
        self.global_vars.push(i);
        id
    }

    /// The position in `vars` of the global `g`.
    pub(crate) fn global_var(&self, g: GlobalId) -> usize {
        self.global_vars[g as usize]
    }

    /// The implementation `i` stands for.
    pub(crate) fn impl_def(&self, i: ImplId) -> &Arc<crate::types::traits::ImplDef> {
        &self.impl_defs[i as usize]
    }

    /// The number `Fun::id` gives for the key `k` of an `IdRule`, before `fun::Ids::of`.
    pub(crate) fn serial(&self, k: u32) -> u64 {
        self.serials[k as usize]
    }

    /// The trait of the full name `tr` a dictionary names.
    pub(crate) fn trait_named(&self, tr: Full) -> Option<&Arc<crate::types::traits::Trait>> {
        self.traits.get(&tr)
    }
}

/// Lowers the top level of `c` into `st` where it is not lowered yet.
fn lower_main(c: &Compiled, st: State) -> (State, R<()>) {
    let names = st.names.clone();
    let mut lw = Lowering { c, st };
    let r = names.enter(|| match lw.st.main {
        Some(_) => Ok(()),
        None => lw.main().map(|m| lw.st.main = Some(m)),
    });
    (lw.st, r)
}

/// Lowers into `st` the function a call of `d` runs where it is not lowered yet, and gives its
/// number.
fn lower_def(c: &Compiled, st: State, d: &Arc<Def>) -> (State, R<FnId>) {
    if let Some(&f) = st.ids.get(&(Arc::as_ptr(d) as usize))
        && st.fns[f as usize].is_some()
    {
        return (st, Ok(f));
    }
    let names = st.names.clone();
    let mut lw = Lowering { c, st };
    let r = names.enter(|| {
        let f = lw.fn_of(d);
        lw.function(f).map(|()| f)
    });
    (lw.st, r)
}

struct Lowering<'c> {
    c: &'c Compiled,
    st: State,
}

/// What lowering a program has made so far, kept with it; a copy of the program starts afresh.
#[derive(Default)]
pub(crate) struct Lowered(std::sync::Mutex<Option<State>>);

impl Clone for Lowered {
    fn clone(&self) -> Lowered {
        Lowered::default()
    }
}

impl PartialEq for Lowered {
    fn eq(&self, _: &Lowered) -> bool {
        true
    }
}

impl std::fmt::Debug for Lowered {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str("Lowered")
    }
}

impl Compiled {
    /// Lowers its top level where it is not lowered yet.
    pub(crate) fn lower_main(&self) -> Result<(), Error> {
        self.lowering(lower_main)
    }

    /// Lowers the function a call of `d` runs where it is not lowered yet, and gives its number.
    pub(crate) fn lower_def(&self, d: &Arc<Def>) -> Result<FnId, Error> {
        self.lowering(|c, st| lower_def(c, st, d))
    }

    /// What lowering has made so far, kept, writes the names of the program as they are now.
    pub(crate) fn lowered_names_now(&self) {
        if let Some(st) = self.lowered.0.lock().unwrap_or_else(|e| e.into_inner()).as_mut() {
            st.names = text::Names::new(self.globals.clone());
        }
    }

    fn lowering<T>(&self, f: impl FnOnce(&Compiled, State) -> (State, R<T>)) -> Result<T, Error> {
        let mut held = self.lowered.0.lock().unwrap_or_else(|e| e.into_inner());
        let st = held.take().unwrap_or_else(|| State::new(self));
        let (st, r) = f(self, st);
        *held = Some(st);
        r.map_err(Error::new)
    }

    /// The program lowered one function at a time, each in a lowering of its own, in the order
    /// `lower` takes them.
    #[cfg(test)]
    pub(crate) fn lowered_lazily(&self) -> Result<Program, Error> {
        self.lowering(|c, mut st| {
            st.all_globals(c);
            (st, Ok(()))
        })?;
        self.lower_main()?;
        while let Some(d) = self.lowering(|_, mut st| {
            let d = st.pending.pop().map(|f| st.named[f as usize].0.clone());
            (st, Ok(d))
        })? {
            self.lower_def(&d)?;
        }
        let st = self.lowered.0.lock().unwrap_or_else(|e| e.into_inner()).take().ok_or_else(|| Error::new("nothing lowered"))?;
        let names = st.names.clone();
        names.enter(|| Lowering { c: self, st }.program()).map_err(Error::new)
    }
}

impl Compiled {
    /// `k` on the function `f` (the top level for `None`), lowered where it is not yet, and what
    /// lowering has made so far; `k` lowers nothing itself.
    pub(crate) fn with_lowered<T>(&self, f: Option<FnId>, k: impl FnOnce(&FnDef, &State) -> T) -> Result<T, Error> {
        let mut held = self.lowered.0.lock().unwrap_or_else(|e| e.into_inner());
        let st = held.take().unwrap_or_else(|| State::new(self));
        let names = st.names.clone();
        let mut lw = Lowering { c: self, st };
        let r = names.enter(|| match f {
            None if lw.st.main.is_none() => lw.main().map(|m| lw.st.main = Some(m)),
            None => Ok(()),
            Some(f) => lw.function(f),
        });
        let out = r.map(|()| {
            let fd = match f {
                None => lw.st.main.as_ref(),
                Some(f) => lw.st.fns[f as usize].as_ref(),
            };
            k(fd.expect("a function lowered"), &lw.st)
        });
        *held = Some(lw.st);
        out.map_err(Error::new)
    }

    /// `f` on the lowering of the program as far as it has gone.
    fn with_lowering<T>(&self, f: impl FnOnce(&mut Lowering) -> R<T>) -> Result<T, Error> {
        let mut held = self.lowered.0.lock().unwrap_or_else(|e| e.into_inner());
        let st = held.take().unwrap_or_else(|| State::new(self));
        let names = st.names.clone();
        let mut lw = Lowering { c: self, st };
        let r = names.enter(|| f(&mut lw));
        *held = Some(lw.st);
        r.map_err(Error::new)
    }

    /// `k` on the function of the top-level steps from `from` on, after steps that left
    /// `before` (`Lowering::items`), made monomorphic, then on it as lowered, and what lowering
    /// has made so far; with what those steps leave.
    pub(crate) fn with_items<T>(&self, from: usize, before: &[Left], k: impl FnOnce(&FnDef, &FnDef, &State) -> T) -> Result<(T, Vec<Left>), Error> {
        self.with_lowering(|lw| {
            let (fd, after) = lw.items(from, before)?;
            Ok((lw.with_made(&fd, k)?, after))
        })
    }

    /// `k` on a function without parameters whose value is the function value of the function
    /// `d` without parameters, as an argument naming it is, made monomorphic, then on it as
    /// lowered, and what lowering has made so far.
    pub(crate) fn with_value_of<T>(&self, d: &Arc<Def>, k: impl FnOnce(&FnDef, &FnDef, &State) -> T) -> Result<T, Error> {
        self.with_lowering(|lw| {
            let fd = lw.value_of(d)?;
            lw.with_made(&fd, k)
        })
    }

    /// `k` on the instance, reserved where it is new, of the method `m`, a `def`, of the
    /// implementation of the dictionary `d`, for the types and dictionaries `d` gives, and what
    /// lowering has made so far.
    pub(crate) fn with_method_instance<T>(&self, d: &crate::types::traits::Dict, m: usize, k: impl FnOnce(InstId, &State) -> T) -> Result<T, Error> {
        self.with_lowering(|lw| {
            let DictExpr::Impl { imp, subs, .. } = lw.dict(d) else { return Err(format!("the method {m} of a tuple's dictionary is no def")) };
            let MethodImpl::Def { f, dicts } = &lw.st.impls[imp as usize].methods[m] else { return Err(format!("the method {m} of implementation {imp} is no def")) };
            let (f, ds) = (*f, dicts.iter().map(|x| super::mono::put_dicts(x, &subs)).collect());
            let id = lw.with_insts(|ms, lw| ms.reserve(lw, f, d.method_types(m), ds))?;
            Ok(k(id, &lw.st))
        })
    }
}

impl State {
    /// The definition the function `f` is made of.
    pub(crate) fn def_of(&self, f: FnId) -> &Arc<Def> {
        &self.named[f as usize].0
    }

    /// The function the instance `id` is made of, and the types and dictionaries it is made for.
    pub(crate) fn inst_key(&self, id: InstId) -> Option<(FnId, &Arc<InstKey>)> {
        self.insts.key(id)
    }
}

impl Polys for Lowering<'_> {
    fn ready(&mut self, f: FnId) -> R<()> {
        self.function(f)
    }

    fn poly(&self, f: FnId) -> &FnDef {
        self.st.fns[f as usize].as_ref().expect("a function lowered")
    }

    fn name(&self, f: FnId) -> Sym {
        self.st.named[f as usize].1
    }

    fn impls(&self) -> &[ImplInfo] {
        &self.st.impls
    }

    fn literal_ty(&self, i: LitId) -> Ty {
        self.c.globals.literals[i as usize].ty.clone()
    }

    /// A function without type variables or constraints has one instance; its body moves there,
    /// the rest kept for what reads its signature and locals.
    fn take(&mut self, f: FnId) -> Option<FnDef> {
        let fd = self.st.fns[f as usize].as_mut().filter(|fd| fd.vars == 0 && fd.dicts.is_empty())?;
        let body = std::mem::take(&mut fd.body);
        Some(FnDef { body, ..fd.clone() })
    }
}

impl Compiled {
    /// `k` on the top level made monomorphic, lowered and made where it is not yet (the
    /// functions it calls reserved), then on it as lowered, and what lowering has made so far.
    pub(crate) fn with_main_instance<T>(&self, k: impl FnOnce(&FnDef, &FnDef, &State) -> T) -> Result<T, Error> {
        self.with_lowering(|lw| {
            if lw.st.main.is_none() {
                lw.st.main = Some(lw.main()?);
            }
            if lw.st.main_inst.is_none() {
                let main = lw.st.main.take().expect("the top level lowered");
                let made = lw.with_insts(|m, lw| m.make_main(lw, &main));
                lw.st.main = Some(main);
                lw.st.main_inst = Some(made?);
                #[cfg(debug_assertions)]
                lw.lint_made(lw.st.main_inst.as_ref().expect("the top level made"), None, true);
            }
            Ok(k(lw.st.main_inst.as_ref().expect("the top level made"), lw.st.main.as_ref().expect("the top level lowered"), &lw.st))
        })
    }

    /// The instance of the function `f` of `types` with `dicts`, reserved where it is new.
    pub(crate) fn reserve_instance(&self, f: FnId, types: Vec<Ty>, dicts: Vec<DictExpr>) -> Result<InstId, Error> {
        self.with_lowering(|lw| lw.with_insts(|m, lw| m.reserve(lw, f, types, dicts)))
    }

    /// `k` on the instance `id`, made where it is not yet (its function lowered where it is
    /// not, the functions it calls reserved), then on its function, and what lowering has made
    /// so far.
    pub(crate) fn with_instance<T>(&self, id: InstId, k: impl FnOnce(&FnDef, &FnDef, &State) -> T) -> Result<T, Error> {
        self.with_lowering(|lw| {
            #[cfg(debug_assertions)]
            let new = lw.st.insts.get(id).is_none();
            lw.with_insts(|m, lw| m.make(lw, id))?;
            #[cfg(debug_assertions)]
            if new {
                lw.lint_made(lw.st.insts.get(id).expect("an instance made"), Some(id), false);
            }
            let (f, _) = lw.st.insts.key(id).expect("an instance reserved");
            Ok(k(lw.st.insts.get(id).expect("an instance made"), lw.poly(f), &lw.st))
        })
    }

    /// The instance reserved first among those not made yet.
    pub(crate) fn next_instance(&self) -> Result<Option<InstId>, Error> {
        self.with_lowering(|lw| Ok(lw.st.insts.next()))
    }

    /// The program made monomorphic one instance at a time, each in a lowering of its own, from
    /// the top level and the functions without type variables, as `mono` takes them.
    pub(crate) fn mono_lazily(&self) -> Result<Program, Error> {
        self.lowering(|c, mut st| {
            st.all_globals(c);
            (st, Ok(()))
        })?;
        self.lower_main()?;
        while let Some(d) = self.lowering(|_, mut st| {
            let d = st.pending.pop().map(|f| st.named[f as usize].0.clone());
            (st, Ok(d))
        })? {
            self.lower_def(&d)?;
        }
        let value = self.with_lowering(|lw| lw.value())?;
        self.with_main_instance(|_, _, _| ())?;
        let roots: Vec<FnId> = self.with_lowered(None, |_, st| st.fns.iter().enumerate().filter(|(_, f)| f.as_ref().is_some_and(|f| f.vars == 0 && f.dicts.is_empty())).map(|(i, _)| i as FnId).collect())?;
        for f in roots {
            self.reserve_instance(f, Vec::new(), Vec::new())?;
        }
        while let Some(id) = self.next_instance()? {
            self.with_instance(id, |_, _, _| ())?;
        }
        let held = self.lowered.0.lock().unwrap_or_else(|e| e.into_inner());
        let st = held.as_ref().ok_or_else(|| Error::new("nothing lowered"))?;
        let mut impls = st.impls.clone();
        st.insts.put_instances(&mut impls);
        Ok(Program {
            stage: Stage::Mono,
            globals: st.globals.clone(),
            impls,
            fns: st.insts.clone().made(),
            main: st.main_inst.clone().ok_or_else(|| Error::new("the top level not made"))?,
            value,
            literals: literals(self),
            names: st.names.clone(),
        })
    }
}

#[cfg(debug_assertions)]
impl Lowering<'_> {
    /// Checks `f`, an instance (`me`) or a top level just made, panicking on what `lint` finds.
    fn lint_made(&self, f: &FnDef, me: Option<InstId>, top: bool) {
        if let Err(e) = super::lint::function(self, f, me, top) {
            panic!("ir lint: {} {}: {e}", me.map_or("main".to_string(), |i| format!("f{i}")), f.name);
        }
    }
}

#[cfg(debug_assertions)]
impl super::lint::Env for Lowering<'_> {
    fn stage(&self) -> Stage {
        Stage::Mono
    }

    fn global(&self, g: GlobalId) -> Option<&Global> {
        self.st.globals.get(g as usize)
    }

    fn literal_ty(&self, i: LitId) -> Option<Ty> {
        self.c.globals.literals.get(i as usize).map(|l| l.ty.clone())
    }

    fn implementation(&self, i: ImplId) -> Option<&ImplInfo> {
        self.st.impls.get(i as usize)
    }

    /// The signature of the instance `f`: its function's as lowered, else as its definition
    /// declares, its types put in place.
    fn callee(&self, f: FnId) -> Option<super::lint::FnSig> {
        let (g, key) = self.st.insts.key(f)?;
        let d = &self.st.named[g as usize].0;
        let poly = match &self.st.fns[g as usize] {
            Some(fd) => super::lint::FnSig::of(fd),
            None => super::lint::FnSig {
                name: self.st.named[g as usize].1,
                params: d.params.iter().map(|p| p.ty.clone()).collect(),
                input: Some(d.in_ty().clone()).filter(|t| *t != Ty::Nothing),
                result: if d.sig.gives_nothing() { Ty::Nothing } else { d.sig.result.clone() },
                vars: d.sig.vars(),
                dicts: d.wheres.get().len(),
            },
        };
        let vars = poly.vars;
        let ty = |t: &Ty| t.map_vars(&mut |k| if k < vars { key.0.get(k as usize).cloned().unwrap_or(Ty::Nothing) } else { Ty::Nothing });
        Some(super::lint::FnSig { name: poly.name, params: poly.params.iter().map(ty).collect(), input: poly.input.as_ref().map(ty), result: ty(&poly.result), vars: 0, dicts: 0 })
    }

    fn same_function(&self, a: FnId, b: FnId) -> bool {
        self.st.insts.key(a).map(|k| k.0) == self.st.insts.key(b).map(|k| k.0)
    }
}

impl<'c> Lowering<'c> {
    /// The program of the top level, the functions of `exports` and every function they may
    /// call.
    fn all(mut self, exports: &[&str]) -> R<Program> {
        let c = self.c;
        for e in exports {
            let full = Full::find(e);
            let d = full.and_then(|f| c.defs.iter().find(|d| !d.inline && !d.method && d.is_full(f))).ok_or_else(|| format!("the program defines no function {e}"))?;
            self.fn_of(d);
        }
        while let Some(id) = self.st.pending.pop() {
            self.function(id)?;
        }
        self.program()
    }

    /// The program of what is lowered, each function it names lowered.
    fn program(mut self) -> R<Program> {
        let main = self.st.main.take().ok_or("the top level is not lowered")?;
        let value = self.value()?;
        Ok(Program {
            stage: Stage::Poly,
            globals: self.st.globals,
            impls: self.st.impls,
            fns: self.st.fns.into_iter().map(|f| f.expect("every function lowered")).collect(),
            main,
            value,
            literals: literals(self.c),
            names: self.st.names,
        })
    }

    /// The dictionary that writes the program's value (`Program::value`), each function named
    /// so far lowered.
    fn value(&mut self) -> R<Option<Option<DictExpr>>> {
        let value = self.c.value_ty.get().filter(|t| *t != Ty::Nothing).map(|_| self.c.shows.dicts().map(|ds| self.dict_src(&ds.srcs[0])));
        while let Some(id) = self.st.pending.pop() {
            self.function(id)?;
        }
        Ok(value)
    }

    /// `k` on `fd`, a top level, made monomorphic, then on `fd`, and the state.
    fn with_made<T>(&mut self, fd: &FnDef, k: impl FnOnce(&FnDef, &FnDef, &State) -> T) -> R<T> {
        let made = self.with_insts(|m, lw| m.make_main(lw, fd))?;
        #[cfg(debug_assertions)]
        self.lint_made(&made, None, true);
        Ok(k(&made, fd, &self.st))
    }

    /// `f` on the instances so far, with this lowering as what they are made of.
    fn with_insts<T>(&mut self, f: impl FnOnce(&mut Insts, &mut Lowering) -> R<T>) -> R<T> {
        let mut m = std::mem::take(&mut self.st.insts);
        let r = f(&mut m, self);
        self.st.insts = m;
        r
    }

    /// Lowers the function `f` where it is not lowered yet.
    fn function(&mut self, f: FnId) -> R<()> {
        if self.st.fns[f as usize].is_some() {
            return Ok(());
        }
        let (d, name) = self.st.named[f as usize].clone();
        let made = Fb::def(self, &d, name)?;
        self.st.fns[f as usize] = Some(made);
        Ok(())
    }

    fn main(&mut self) -> R<FnDef> {
        let mut fb = Fb::new(self, Sym::MAIN, 0, Span::default());
        let seqs = fb.lw.c.seqs.len() + 1;
        fb.frames.extend((1..seqs).map(|_| Level::default()));
        let mut values: Vec<Option<Atom>> = vec![None; seqs];
        let tops: Vec<_> = fb.lw.c.program.iter().filter(|t| t.run).cloned().collect();
        fb.tops(&tops, &mut values)?;
        let ret = values.swap_remove(0).unwrap_or(Atom::Nothing);
        let result = fb.ty(&ret);
        let body = fb.finish_block(ret);
        Ok(fb.finish(Vec::new(), None, result, true, body))
    }

    /// The top-level steps from `from` on, after steps that left `before` in their sequences: a
    /// function whose parameters are, sequence by sequence, the value the steps before gave and
    /// their local variables, as `before` lists them, and whose value is the tuple of the same
    /// after its steps, as the `Left` it gives lists them.
    fn items(&mut self, from: usize, before: &[Left]) -> R<(FnDef, Vec<Left>)> {
        let mut fb = Fb::new(self, Sym::MAIN, 0, Span::default());
        let seqs = fb.lw.c.seqs.len() + 1;
        fb.frames.extend((1..seqs).map(|_| Level::default()));
        let mut values: Vec<Option<Atom>> = vec![None; seqs];
        let mut params = Vec::new();
        for (k, left) in before.iter().enumerate().take(seqs) {
            if let Some(t) = &left.value {
                let l = fb.local(Sym::VALUE_LOCAL, t.clone(), LocalKind::Var);
                params.push(Param { local: l, kind: ParamKind::Value, own: Own::Unknown });
                values[k] = Some(Atom::Local(l));
            }
            for (n, t) in &left.vars {
                let l = fb.local(n.written_sym(), t.clone(), LocalKind::Var);
                fb.frames[k].names.insert(*n, l);
                params.push(Param { local: l, kind: ParamKind::Value, own: Own::Unknown });
            }
        }
        fb.framed = before.iter().any(|l| !l.vars.is_empty());
        let tops: Vec<_> = fb.lw.c.program[from..].to_vec();
        fb.tops(&tops, &mut values)?;
        let mut out = Vec::new();
        let mut after = Vec::with_capacity(seqs);
        for (k, v) in values.iter().enumerate() {
            let value = v.as_ref().map(|v| fb.ty(v));
            out.extend(v.clone());
            let mut vars: Vec<(&Name, &LocalId)> = fb.frames[k].names.iter().collect();
            vars.sort_by_key(|(_, l)| **l);
            out.extend(vars.iter().map(|(_, l)| Atom::Local(**l)));
            let vars = vars.iter().map(|(n, l)| (**n, fb.locals[**l as usize].ty.clone())).collect();
            after.push(Left { vars, value });
        }
        let ty = Ty::Tuple(out.iter().map(|a| fb.ty(a)).collect());
        let ret = fb.let_(ty.clone(), Rhs::Tuple(out), None);
        let body = fb.finish_block(ret);
        Ok((fb.finish(params, None, ty, false, body), after))
    }

    /// The function value of the function `d` without parameters, as an argument naming it is.
    fn value_of(&mut self, d: &Arc<Def>) -> R<FnDef> {
        let mut fb = Fb::new(self, Sym::MAIN, 0, Span::default());
        let p = crate::sema::defs::Call::bare(d);
        let ty = Ty::function(&[d.in_ty().clone()], d.sig.result.clone());
        let v = fb.captured(&p, Some(ty.clone()), None)?;
        let id = fb.id_rule(&p, 0, 0);
        if let Some(Stmt { kind: StmtKind::Let(_, Rhs::Closure(c)), .. }) = fb.blocks.last_mut().and_then(|b| b.last_mut()) {
            c.id = id;
        }
        let ty = fb.ty(&v);
        let body = fb.finish_block(v);
        Ok(fb.finish(Vec::new(), None, ty, false, body))
    }
}

/// What the top-level steps of a session left in one sequence (`Lowering::items`): its local
/// variables, by name, and their types, and the type of the value its steps gave last, none
/// before one gave one.
#[derive(Clone, Debug, Default)]
pub(crate) struct Left {
    pub(crate) vars: Vec<(Name, Ty)>,
    pub(crate) value: Option<Ty>,
}

impl<'a, 'c> Fb<'a, 'c> {
    /// The top-level steps `tops`, each fed the value its sequence's steps before gave
    /// (`values`), which it updates.
    fn tops(&mut self, tops: &[crate::interp::run::Top], values: &mut [Option<Atom>]) -> R<()> {
        let fb = self;
        for t in tops {
            fb.top_seq = t.seq;
            fb.module = fb.module_of_seq(t.seq);
            let x = values[t.seq].clone().unwrap_or(Atom::Nothing);
            let had = values[t.seq].is_some();
            let v = match t.gives {
                Gives::Fn => {
                    let Pipe::Var(Slot::Local(n, Holds::Fn(..))) = &*t.pipe else { unreachable!("a function value is a function variable") };
                    Some(fb.read_var(*n)?)
                }
                _ => {
                    let v = match &*t.pipe {
                        Pipe::Bind(Slot::Global(i), e, cell) => {
                            let b = fb.block(|fb| fb.global_value(e, cell, x.clone()))?;
                            let g = fb.lw.global(*i);
                            let span = fb.span(&t.pipe);
                            fb.emit(StmtKind::Do(Rhs::Define(g, b)), span);
                            x
                        }
                        p => fb.step(p, x, false)?,
                    };
                    (had || crate::interp::eval::step_kind(&t.pipe) != crate::interp::eval::StepKind::Nothing).then_some(v)
                }
            };
            values[t.seq] = v;
        }
        fb.top_seq = 0;
        Ok(())
    }
}

impl<'c> Lowering<'c> {
    fn global(&mut self, i: usize) -> GlobalId {
        self.st.global(i)
    }

    /// The definition a call of `d` runs: the one at its place where it is late bound.
    fn target(&self, d: &Arc<Def>) -> Arc<Def> {
        match d.slot.filter(|_| d.late()).and_then(|i| self.c.defs.get(i)) {
            Some(l) if l.name == d.name && l.module == d.module => l.clone(),
            _ => d.clone(),
        }
    }

    fn fn_of(&mut self, d: &Arc<Def>) -> FnId {
        let key = Arc::as_ptr(d) as usize;
        if let Some(f) = self.st.ids.get(&key) {
            return *f;
        }
        let name = match d.slot {
            Some(_) => Sym::of_fmt(format_args!("{}.{}", d.module, d.name)),
            None => Sym::of_fmt(format_args!("{}.{} (role)", d.module, d.name)),
        };
        self.fn_named(d, name)
    }

    /// `fn_of`, the function named `name` where it is new.
    fn fn_named(&mut self, d: &Arc<Def>, name: Sym) -> FnId {
        let key = Arc::as_ptr(d) as usize;
        if let Some(f) = self.st.ids.get(&key) {
            return *f;
        }
        let id = self.st.fns.len() as FnId;
        self.st.fns.push(None);
        self.st.named.push((d.clone(), name));
        self.st.ids.insert(key, id);
        self.st.pending.push(id);
        id
    }

    /// `fun::closed`, found once for each call.
    fn closed(&mut self, q: &Pipe) -> bool {
        match q {
            Pipe::App(_, args) => match self.st.closed.get(&(args.cell.serial(), args.as_ptr() as usize)) {
                Some(b) => *b,
                None => {
                    let b = crate::host::fun::closed(q, &mut self.st.alone);
                    self.st.closed.insert((args.cell.serial(), args.as_ptr() as usize), b);
                    b
                }
            },
            q => crate::host::fun::closed(q, &mut self.st.alone),
        }
    }

    /// `closed` for the argument `q` at place `i` of the call numbered `serial`.
    fn closed_arg(&mut self, q: &Pipe, serial: u64, i: usize) -> bool {
        match q {
            Pipe::App(..) => self.closed(q),
            q => match self.st.closed_args.get(&(serial, i, std::ptr::from_ref(q) as usize)) {
                Some(b) => *b,
                None => {
                    let b = crate::host::fun::closed(q, &mut self.st.alone);
                    self.st.closed_args.insert((serial, i, std::ptr::from_ref(q) as usize), b);
                    b
                }
            },
        }
    }

    /// What a call of the built-in `b` runs, made once per built-in.
    fn callee(&mut self, b: &crate::host::builtins::Builtin) -> Callee {
        self.st.callees.entry(std::ptr::from_ref(b) as usize).or_insert_with(|| callee(b)).clone()
    }

    fn key(&mut self, serial: u64) -> u32 {
        let n = self.st.keys.len() as u32;
        let k = *self.st.keys.entry(serial).or_insert(n);
        if k == n {
            self.st.serials.push(serial);
        }
        k
    }

    fn impl_id(&mut self, imp: &Arc<crate::types::traits::ImplDef>) -> ImplId {
        let k = Arc::as_ptr(imp) as usize;
        if let Some(i) = self.st.impl_ids.get(&k) {
            return *i;
        }
        let id = self.st.impls.len() as ImplId;
        let tr = imp.tr.full_name();
        self.st.impls.push(ImplInfo { tr, head: imp.head.clone(), module: imp.module, methods: Vec::new() });
        self.st.impl_defs.push(imp.clone());
        self.st.traits.entry(tr).or_insert_with(|| imp.tr.clone());
        self.st.impl_ids.insert(k, id);
        let mut methods = Vec::with_capacity(imp.methods().len());
        for m in imp.methods() {
            methods.push(match m {
                Method::Def { def, call, .. } => {
                    let Pipe::App(_, args) = call else { unreachable!("a method's call") };
                    let name = Sym::of_fmt(format_args!("({tr} {}).{}", super::dump::ty_text(&imp.head), def.name));
                    let f = self.fn_named(def, name);
                    MethodImpl::Def { f, dicts: self.dicts(&args.cell) }
                }
                Method::Extern { sig, .. } => MethodImpl::Extern(sig.full_name()),
                Method::Derived { recipes, .. } => {
                    for r in recipes.get().into_iter().flatten().flatten() {
                        self.dict_src(r);
                    }
                    MethodImpl::Derived
                }
            });
        }
        self.st.impls[id as usize].methods = methods;
        id
    }

    fn dict(&mut self, d: &crate::types::traits::Dict) -> DictExpr {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.dict(d));
        }
        let (t, imp, subs) = d.parts();
        let tr = t.full_name();
        self.st.traits.entry(tr).or_insert_with(|| t.clone());
        let subs = subs.iter().map(|s| self.dict(s)).collect();
        match imp {
            Some(i) => DictExpr::Impl { tr, imp: self.impl_id(&i), subs },
            None => DictExpr::Tuple { tr, subs },
        }
    }

    fn dict_src(&mut self, s: &crate::types::traits::DictSrc) -> DictExpr {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.dict_src(s));
        }
        use crate::types::traits::DictSrc;
        match s {
            DictSrc::Built(d) => self.dict(d),
            DictSrc::Slot(k) => DictExpr::Param(*k),
            DictSrc::Impl(t, imp, subs) => {
                let tr = t.full_name();
                self.st.traits.entry(tr).or_insert_with(|| t.clone());
                let subs = subs.iter().map(|s| self.dict_src(s)).collect();
                match imp.imp() {
                    Some(i) => DictExpr::Impl { tr, imp: self.impl_id(&i), subs },
                    None => DictExpr::Tuple { tr, subs },
                }
            }
        }
    }

    fn dicts(&mut self, cell: &Cell) -> Vec<DictExpr> {
        match cell.dicts() {
            Some(ds) => ds.srcs.iter().map(|s| self.dict_src(s)).collect(),
            None => Vec::new(),
        }
    }
}


/// The variables of one function value's run: a level of copies, the names bound there and,
/// past the top level, the variables of the levels out it copies.
#[derive(Default)]
struct Level {
    names: FastMap<Name, LocalId>,
    captures: Vec<(LocalId, LocalId)>,
}

/// What `Slot::Param(i)` reads in the code being lowered.
#[derive(Clone)]
enum PFrame {
    None,
    /// The body of a function: its parameters' locals.
    Def(Vec<LocalId>),
    /// The body of an `@inline` call run in a frame: its arguments, written in the caller's run
    /// with the parameter frame `caller` active, the closures made of its function arguments, the
    /// values of its value arguments where evaluated first, the value given for the parameter
    /// after its arguments, and the value its arguments read.
    Inline {
        def: Arc<Def>,
        args: crate::sema::ast::Args,
        caller: usize,
        closures: Vec<Option<LocalId>>,
        vals: Option<Vec<Atom>>,
        extra: Option<Atom>,
        read: Option<Atom>,
        /// In tail position of the body of the function being lowered (`Tail::inline`).
        tail: bool,
    },
}

/// The function whose body is lowered in tail position.
struct TailCx {
    def: Arc<Def>,
    made: bool,
}

/// The arguments of the function value whose body is lowered (`Slot::Given`).
struct GFrame {
    params: Vec<LocalId>,
}

/// One function being lowered.
struct Fb<'a, 'c> {
    lw: &'a mut Lowering<'c>,
    name: Sym,
    span: Span,
    module: Sym,
    vars: u32,
    free: u32,
    locals: Vec<Local>,
    /// The level each local is of, and how many by-reference closures deep it was defined.
    level: Vec<usize>,
    byref: Vec<u32>,
    byref_depth: u32,
    blocks: Vec<Vec<Stmt>>,
    frames: Vec<Level>,
    /// The sequence of top-level statements being lowered, whose names `frames[top_seq]` holds.
    top_seq: usize,
    /// The levels of copies, innermost last; `frames[0..]` are the sequences' at the top.
    copies: Vec<Level>,
    params: Vec<PFrame>,
    active: usize,
    givens: Vec<GFrame>,
    tail: Option<TailCx>,
    /// The type a function argument's call is to give, where its cell does not tell it.
    want: Option<(Cell, Ty)>,
    /// The run of the code has a frame or bound variables when it starts (`Run::bind_own`), so a
    /// function argument written there is never bare (`IdRule::IfBare`).
    framed: bool,
    /// `rules::may_bind` of the nodes asked so far.
    binds: crate::sema::ast::Facts<bool>,
    reuse: crate::sema::check::Reuse,
}

impl<'a, 'c> Fb<'a, 'c> {
    fn new(lw: &'a mut Lowering<'c>, name: Sym, vars: u32, span: Span) -> Fb<'a, 'c> {
        let module = span.module;
        Fb {
            lw,
            name,
            span,
            module,
            vars,
            free: FREE,
            locals: Vec::new(),
            level: Vec::new(),
            byref: Vec::new(),
            byref_depth: 0,
            blocks: vec![Vec::new()],
            frames: vec![Level::default()],
            top_seq: 0,
            copies: Vec::new(),
            params: vec![PFrame::None],
            active: 0,
            givens: Vec::new(),
            tail: None,
            want: None,
            framed: false,
            binds: Default::default(),
            reuse: Default::default(),
        }
    }

    fn module_of_seq(&self, seq: usize) -> Sym {
        match seq {
            0 => self.lw.c.globals.space.own,
            k => self.lw.c.seqs[k - 1],
        }
    }

    /// The function `name` of the definition `d`.
    fn def(lw: &'a mut Lowering<'c>, d: &Arc<Def>, name: Sym) -> R<FnDef> {
        let span = Span { module: d.module, text: Text::new(text::Src::Def(d.clone()), &lw.st.names) };
        let mut fb = Fb::new(lw, name, d.sig.vars(), span);
        let frame = d.frame();
        let mut params = Vec::new();
        let mut plocals = Vec::new();
        for p in &d.params {
            let kind = if matches!(p.ty, Ty::Fn(..)) { ParamKind::Fn } else { ParamKind::Value };
            let l = fb.local(p.name, p.ty.clone(), LocalKind::Param);
            fb.bind_name(p.name.into(), l);
            params.push(Param { local: l, kind, own: Own::Unknown });
            plocals.push(l);
        }
        let input = match d.in_ty() {
            Ty::Nothing => None,
            t => {
                let l = fb.local(d.last.unwrap_or(Sym::INPUT_LOCAL), t.clone(), LocalKind::Input);
                if let Some(n) = &d.last {
                    fb.bind_name((*n).into(), l);
                }
                Some(l)
            }
        };
        fb.framed = frame.fns || !d.params.is_empty() || d.last.is_some();
        fb.params.push(PFrame::Def(plocals));
        fb.active = 1;
        let x = input.map_or(Atom::Nothing, Atom::Local);
        let tail = !d.inline && rules::calls_itself(&d.body, d);
        if tail {
            fb.tail = Some(TailCx { def: d.clone(), made: false });
        }
        let ret = match d.gives().is_some() {
            true => fb.tuple(&d.body, x, tail)?,
            false => {
                let r = fb.step(&d.body, x, tail)?;
                match &d.out {
                    Some(o) => fb.convert(o, r)?,
                    None => r,
                }
            }
        };
        let loops = fb.tail.as_ref().is_some_and(|t| t.made);
        let result = match d.sig.gives_nothing() {
            true => Ty::Nothing,
            false => fb.ty(&ret),
        };
        let ret = if d.sig.gives_nothing() { Atom::Nothing } else { ret };
        let body = fb.finish_block(ret);
        let dicts = d.wheres.get().iter().map(|(v, t)| DictParam { tr: t.full_name(), var: *v }).collect();
        let scope = frame.binds() || loops;
        let mut f = fb.finish(params, input, result, scope, body);
        f.dicts = dicts;
        f.loops = loops;
        Ok(f)
    }

    fn finish(self, params: Vec<Param>, input: Option<LocalId>, result: Ty, scope: bool, body: Block) -> FnDef {
        FnDef { name: self.name, span: self.span, vars: self.vars, inst: Vec::new(), dicts: Vec::new(), params, input, result, scope, loops: false, locals: self.locals, body }
    }

    fn finish_block(&mut self, ret: Atom) -> Block {
        let stmts = std::mem::take(self.blocks.last_mut().expect("a block"));
        Block { stmts, ret }
    }

    fn local(&mut self, name: Sym, ty: Ty, kind: LocalKind) -> LocalId {
        let id = self.locals.len() as LocalId;
        self.locals.push(Local { name, ty, kind, shared: false });
        self.level.push(self.copies.len());
        self.byref.push(self.byref_depth);
        id
    }

    fn temp(&mut self, ty: Ty) -> LocalId {
        self.local(Sym::EMPTY, ty, LocalKind::Temp)
    }

    fn fresh_var(&mut self) -> Ty {
        self.free += 1;
        Ty::Var(self.free)
    }

    fn emit(&mut self, kind: StmtKind, span: Option<Span>) {
        self.blocks.last_mut().expect("a block").push(Stmt { kind, span, moves: Vec::new(), keep: None });
    }

    /// Marks the statements of the block under way from `start` on as the evaluation of the pure
    /// argument `v` (`Stmt::keep`), where the last of them binds it.
    fn keep_from(&mut self, start: usize, v: &Atom) {
        let b = self.blocks.last_mut().expect("a block");
        let binds = matches!(b.last(), Some(Stmt { kind: StmtKind::Let(l, _), .. }) if *v == Atom::Local(*l));
        if binds && b.len() > start {
            b[start].keep = Some((b.len() - start) as u32);
        }
    }

    /// `rhs` in a new temporary of type `ty`.
    fn let_(&mut self, ty: Ty, rhs: Rhs, span: Option<Span>) -> Atom {
        let t = self.temp(ty);
        self.emit(StmtKind::Let(t, rhs), span);
        Atom::Local(t)
    }

    /// The text of the node `p` (`Text::of`).
    fn written(&self, p: &Pipe) -> Text {
        Text::of(p, &self.lw.st.names)
    }

    fn text(&self, src: text::Src) -> Text {
        Text::new(src, &self.lw.st.names)
    }

    fn span(&self, p: &Pipe) -> Option<Span> {
        Some(Span { module: self.module, text: self.written(p) })
    }

    fn ty(&self, a: &Atom) -> Ty {
        atom_ty(a, &self.locals, &self.lw.c.globals.literals)
    }

    /// The block `f` lowers, its statements apart.
    fn block(&mut self, f: impl FnOnce(&mut Self) -> R<Atom>) -> R<Block> {
        self.blocks.push(Vec::new());
        let r = f(self);
        let stmts = self.blocks.pop().expect("a block");
        Ok(Block { stmts, ret: r? })
    }

    // Names.

    fn level_names(&mut self) -> &mut Level {
        match self.copies.last_mut() {
            Some(l) => l,
            None => &mut self.frames[self.top_seq],
        }
    }

    fn bind_name(&mut self, n: Name, l: LocalId) {
        self.level_names().names.insert(n, l);
    }

    /// The local `id` as the code at the current level reads it: a copy where it is of a level
    /// out.
    fn access(&mut self, id: LocalId) -> LocalId {
        let have = self.level[id as usize];
        let now = self.copies.len();
        if have >= now {
            return id;
        }
        let mut id = id;
        for k in have..now {
            let lv = &self.copies[k];
            if let Some((_, inner)) = lv.captures.iter().find(|(o, _)| *o == id) {
                id = *inner;
                continue;
            }
            let (name, ty) = (self.locals[id as usize].name, self.locals[id as usize].ty.clone());
            let inner = self.locals.len() as LocalId;
            self.locals.push(Local { name, ty, kind: LocalKind::Capture, shared: false });
            self.level.push(k + 1);
            self.byref.push(self.byref_depth);
            self.copies[k].captures.push((id, inner));
            id = inner;
        }
        id
    }

    /// The local the name `n` is, at the current level.
    fn name(&mut self, n: Name) -> Option<LocalId> {
        for k in (0..self.copies.len()).rev() {
            if let Some(l) = self.copies[k].names.get(&n) {
                let l = *l;
                return Some(self.access(l));
            }
        }
        let l = *self.frames[self.top_seq].names.get(&n)?;
        Some(self.access(l))
    }

    /// The local a binding of `n` binds: the one of this level, else a new one.
    fn assign(&mut self, n: Name, ty: Ty) -> LocalId {
        let found = self.level_names().names.get(&n).copied();
        let l = match found {
            Some(l) => l,
            None => {
                let l = self.local(n.written_sym(), ty.clone(), LocalKind::Var);
                self.bind_name(n, l);
                l
            }
        };
        if self.byref[l as usize] < self.byref_depth {
            self.locals[l as usize].shared = true;
        }
        if matches!(self.locals[l as usize].ty, Ty::Nothing) {
            self.locals[l as usize].ty = ty;
        }
        l
    }

    /// The value of the local variable `n` read now.
    fn read_var(&mut self, n: Name) -> R<Atom> {
        let l = self.name(n).ok_or_else(|| format!("{n} is read before it is bound"))?;
        let ty = self.locals[l as usize].ty.clone();
        Ok(self.let_(ty, Rhs::Atom(Atom::Local(l)), None))
    }

    fn global_read(&mut self, i: usize) -> Atom {
        let g = self.lw.global(i);
        let ty = self.lw.st.globals[g as usize].ty.clone();
        self.let_(ty, Rhs::Global(g), None)
    }

    // Steps.

    fn step(&mut self, p: &Pipe, x: Atom, tail: bool) -> R<Atom> {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.step(p, x, tail));
        }
        let tail = tail && self.tail.is_some();
        if crate::interp::eval::flows_not(p) {
            return self.unfilled(p);
        }
        match p {
            Pipe::Lit(l) => Ok(lit(l)),
            Pipe::Var(Slot::Global(i)) => Ok(self.global_read(*i)),
            Pipe::Var(Slot::Local(n, Holds::Value)) => self.read_var(*n),
            Pipe::Var(Slot::Local(n, Holds::Fn(t, cell))) if t.reads_given() => {
                let n = *n;
                self.feed(cell, x, None, &mut |fb, _, x| {
                    let f = fb.read_var(n)?;
                    fb.call_value(f, x, None, None)
                })
            }
            Pipe::Var(Slot::Local(n, Holds::Fn(..))) => self.read_var(*n),
            Pipe::Var(Slot::Param(i, _, cell)) => self.param_step(*i, cell, x, tail),
            Pipe::Var(Slot::Given(k)) => {
                let g = self.given(*k)?;
                match self.ty(&g) {
                    Ty::Fn(..) => self.call_value(g, x, None, None),
                    _ => Ok(g),
                }
            }
            Pipe::App(Fun::Builtin(b), args) if crate::interp::eval::same_call(b, args) => self.same(b, args, &x),
            Pipe::App(Fun::Builtin(b), args) => {
                let r = self.builtin(b, args, x.clone(), None, tail)?;
                Ok(if b.sig.gives_nothing() { x } else { r })
            }
            Pipe::App(Fun::Def(c), args) if c.def.inline => self.inline(c, args, x, None, tail, true),
            Pipe::App(Fun::Def(c), args) => {
                let r = self.def_call(c, args, x.clone(), None, tail)?;
                Ok(if c.def.sig.gives_nothing() { x } else { r })
            }
            Pipe::Seq(ps) => self.seq(ps, x, tail),
            Pipe::Choice(c) => match c.pick().map(|k| c.reading(k)) {
                Some(Ok(q)) => self.step(q, x, tail),
                _ => Err("a reading the check did not pick".into()),
            },
            Pipe::Apply(a) => self.apply(a, x),
            Pipe::Tuple(..) => self.tuple(p, x, false),
            Pipe::Unpack(slots, e) => {
                let t = self.tuple(e, x.clone(), false)?;
                let ts = match &self.ty(&t) {
                    Ty::Tuple(ts) => ts.clone(),
                    t => return Err(format!("{} gives {t}, no tuple", ast::show(e))),
                };
                let mut at = Vec::new();
                for (s, ty) in slots.iter().zip(ts.iter()) {
                    at.push(match s {
                        Slot::Local(n, _) => Some(self.assign(*n, ty.clone())),
                        _ => None,
                    });
                }
                self.emit(StmtKind::Unpack(at, t), self.span(p));
                Ok(x)
            }
            Pipe::Bind(Slot::Global(i), e, cell) => {
                let v = self.global_value(e, cell, x.clone())?;
                let g = self.lw.global(*i);
                self.emit(StmtKind::SetGlobal(g, v), self.span(p));
                Ok(x)
            }
            Pipe::Bind(Slot::Local(n, held), e, cell) => {
                let v = match held {
                    Holds::Fn(..) if matches!(&**e, Pipe::Var(Slot::Param(..))) => {
                        let v = self.closure(e, None)?;
                        match cell.joint().and_then(|j| j.convert.clone()) {
                            None => v,
                            Some(w) => {
                                let ft = self.ty(&v);
                                let (ps, r) = ft.params_of();
                                let (ps, r): (Vec<Ty>, Ty) = (ps.into_iter().cloned().collect(), r.clone());
                                let (c, r) = self.conv(&w, &r)?;
                                self.let_(Ty::function(&ps, r), Rhs::Then(v, c), None)
                            }
                        }
                    }
                    Holds::Fn(t, _) if t.reads_given() && !ast::is_given(e) => {
                        let out = cell.joint().and_then(|j| j.convert.clone());
                        self.captured(e, Some(t.clone()), out.as_deref())?
                    }
                    _ => self.scoped_if(e, |fb| fb.step(e, x.clone(), false))?,
                };
                let ty = match held {
                    Holds::Fn(t, _) => t.clone(),
                    Holds::Value => self.ty(&v),
                };
                let l = self.assign(*n, ty);
                self.emit(StmtKind::Let(l, Rhs::Atom(v)), self.span(p));
                Ok(x)
            }
            Pipe::Bind(..) => Err("a parameter is not assigned".into()),
            Pipe::Name(_) => Ok(x),
            Pipe::FnValue(_) => self.closure(p, None),
        }
    }

    /// The steps of a sequence on `x`, the last in tail position where the sequence is, as a
    /// scope where a step may bind a global variable.
    fn seq(&mut self, ps: &[Pipe], x: Atom, tail: bool) -> R<Atom> {
        let run = |fb: &mut Self| -> R<Atom> {
            let mut v = x;
            for (i, q) in ps.iter().enumerate() {
                v = fb.step(q, v, tail && i + 1 == ps.len())?;
            }
            Ok(v)
        };
        match ps.iter().any(|p| rules::may_bind(p, &mut self.binds)) {
            true => {
                let b = self.block(run)?;
                let ty = self.ty(&b.ret);
                Ok(self.let_(ty, Rhs::Scope(b), None))
            }
            false => run(self),
        }
    }

    /// `f`, in a scope of its own where `p` may bind a global variable.
    /// The value the right side `e` of an assignment to a global variable gives, `cell` its site.
    fn global_value(&mut self, e: &Pipe, cell: &ast::Cell, x: Atom) -> R<Atom> {
        let v = self.scoped_if(e, |fb| fb.step(e, x, false))?;
        match cell.joint().and_then(|j| j.convert.as_deref()) {
            Some(c) => self.convert(c, v),
            None => Ok(v),
        }
    }

    fn scoped_if(&mut self, p: &Pipe, f: impl FnOnce(&mut Self) -> R<Atom>) -> R<Atom> {
        let binds = match self.params.get(self.active) {
            Some(PFrame::Inline { args, .. }) => rules::may_bind_inside(p, args, &mut self.binds),
            _ => rules::may_bind(p, &mut self.binds),
        };
        match binds {
            true => {
                let b = self.block(f)?;
                let ty = self.ty(&b.ret);
                Ok(self.let_(ty, Rhs::Scope(b), None))
            }
            false => f(self),
        }
    }

    // Expressions.

    fn expr(&mut self, e: &Pipe, x: Atom, tail: bool) -> R<Atom> {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.expr(e, x, tail));
        }
        let tail = tail && self.tail.is_some();
        if crate::interp::eval::flows_not(e) {
            return self.unfilled(e);
        }
        match e {
            Pipe::Lit(_) | Pipe::Var(Slot::Global(_) | Slot::Local(..) | Slot::Given(_)) | Pipe::Name(_) | Pipe::Apply(_) => self.step(e, x, false),
            Pipe::Tuple(..) => self.tuple(e, x, false),
            Pipe::FnValue(_) => self.closure(e, None),
            Pipe::App(Fun::Builtin(b), args) if crate::interp::eval::same_call(b, args) => self.step(e, x, false),
            Pipe::App(Fun::Builtin(b), args) if !b.sig.gives_nothing() => self.builtin(b, args, x, None, tail),
            Pipe::App(Fun::Def(c), args) if c.def.inline && !c.def.sig.gives_nothing() => self.inline(c, args, x, None, tail, false),
            Pipe::App(Fun::Def(c), args) if !c.def.inline && !c.def.sig.gives_nothing() => self.def_call(c, args, x, None, tail),
            Pipe::Seq(ps) => self.seq(ps, x, tail),
            Pipe::Choice(_) | Pipe::Var(Slot::Param(..)) if tail => self.scoped_if(e, |fb| fb.step(e, x, true)),
            e => self.scoped_if(e, |fb| fb.step(e, x, false)),
        }
    }

    // Tuples and function values given as values.

    fn tuple(&mut self, p: &Pipe, x: Atom, tail: bool) -> R<Atom> {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.tuple(p, x, tail));
        }
        let tail = tail && self.tail.is_some();
        if crate::interp::eval::flows_not(p) {
            return self.unfilled(p);
        }
        match p {
            Pipe::Tuple(ps, cell) => {
                let mut vs = Vec::new();
                let mut ts = Vec::new();
                for (i, (q, t)) in ps.iter().enumerate() {
                    let v = match t {
                        Ty::Fn(..) => {
                            let out = cell.wrap_arc(i);
                            self.captured(q, Some(t.clone()), out.as_deref())?
                        }
                        _ => self.tuple(q, x.clone(), false)?,
                    };
                    ts.push(self.ty(&v));
                    vs.push(v);
                }
                let ty = Ty::Tuple(ts.into());
                Ok(self.let_(ty, Rhs::Tuple(vs), self.span(p)))
            }
            Pipe::Var(Slot::Local(n, _)) => self.read_var(*n),
            Pipe::Var(Slot::Given(k)) => self.given(*k),
            Pipe::Apply(a) => self.apply(a, x),
            Pipe::App(Fun::Def(c), args) if c.def.inline => self.inline(c, args, x, None, tail, false),
            Pipe::App(Fun::Def(c), args) if crate::interp::eval::written_at(&c.def, args).is_some() => self.def_call(c, args, x, None, tail),
            Pipe::App(Fun::Def(c), args) => self.tuple_def(c, args, x, None, tail),
            Pipe::Seq(_) => self.step(p, x, tail),
            p => self.expr(p, x, tail),
        }
    }

    /// The function value the term `p` stands for.
    fn closure(&mut self, p: &Pipe, ty: Option<&Ty>) -> R<Atom> {
        match p {
            Pipe::Var(Slot::Local(n, Holds::Fn(..))) => self.read_var(*n),
            Pipe::Var(Slot::Given(k)) => self.given(*k),
            Pipe::Var(Slot::Param(i, ..)) => self.param_value(*i),
            Pipe::Apply(a) if matches!(a.head, Head::Call { .. }) && !a.takes_previous => self.lambda(a, ty, None),
            p if crate::sema::elab::gives_fn(p).is_some() => self.tuple(p, Atom::Nothing, false),
            Pipe::FnValue(q) => {
                let t = ty.cloned().or_else(|| q.cell().and_then(|c| c.ty()));
                self.captured(q, t, None)
            }
            p => self.captured(p, ty.cloned().or_else(|| p.cell().and_then(|c| c.ty())), None),
        }
    }

    /// The function value of the step `p` no junction fills.
    fn unfilled(&mut self, p: &Pipe) -> R<Atom> {
        match p {
            Pipe::App(..) => {
                let ty = p.cell().and_then(|c| c.ty());
                self.captured(&p.fed_whole(), ty, None)
            }
            Pipe::Apply(a) => self.lambda(a, None, None),
            p => self.closure(p, None),
        }
    }

    /// The argument `q` as the value of a parameter of type `t`.
    fn arg(&mut self, q: &Pipe, t: &Ty, x: Atom) -> R<Atom> {
        match (ArgKind::of(t), q) {
            (_, Pipe::Var(Slot::Global(_))) => self.expr(q, x, false),
            (ArgKind::Plain, Pipe::Var(Slot::Given(k))) => self.given(*k),
            (ArgKind::Plain, q) => self.expr(q, x, false),
            (ArgKind::Tuple, q) => self.tuple(q, x, false),
            (ArgKind::Function, q) => self.closure(q, Some(t)),
        }
    }

    fn given(&mut self, k: usize) -> R<Atom> {
        let l = *self.givens.last().and_then(|g| g.params.get(k)).ok_or_else(|| format!("argument {k} given outside a function value"))?;
        let l = self.access(l);
        let ty = self.locals[l as usize].ty.clone();
        Ok(self.let_(ty, Rhs::Atom(Atom::Local(l)), None))
    }

    // Junctions and conversions.

    /// `f` on `x` as the cell `cell` feeds it: through its junction, each value it fills made by
    /// its conversion, `f` given the value before that, which the site's arguments read.
    fn feed(&mut self, cell: &Cell, x: Atom, _read: Option<Atom>, f: &mut Fill<'_, Self>) -> R<Atom> {
        let j = match cell.joint() {
            Some(j) if !j.plain => j,
            _ => return f(self, None, x),
        };
        let convert = j.convert.clone();
        let mut fill = |fb: &mut Self, v: Atom| -> R<Atom> {
            match &convert {
                None => f(fb, None, v),
                Some(c) => {
                    let made = fb.convert(c, v.clone())?;
                    f(fb, Some(v), made)
                }
            }
        };
        match &j.junction {
            Some(r) if !j.applies => {
                let r = r.clone();
                self.junction(&r, x, &mut fill)
            }
            _ => fill(self, x),
        }
    }

    /// The `@junction` `r` on `x`, its step `fill`.
    fn junction(&mut self, r: &RoleCall, x: Atom, fill: &mut dyn FnMut(&mut Self, Atom) -> R<Atom>) -> R<Atom> {
        let (sig, direct) = match &r.direct {
            Some(b) if b.values_end(r.args.len()) == 0 && matches!(b.imp, Impl::Native(_) | Impl::Declared) => (b.sig.clone(), Some(b.clone())),
            _ => (r.call.def.sig.clone(), None),
        };
        let mut s = vec![None; sig.vars() as usize];
        let xt = self.ty(&x);
        if let Some(l) = &sig.last {
            match_ty(&l.ty, &xt, &mut s);
        }
        let step_ty = sig.params.first().map(|p| p.ty.clone()).ok_or("a junction takes its step first")?;
        let (ins, _) = step_ty.params_of();
        let yt = match ins.first() {
            Some(t) => self.peek(t, &s),
            None => Ty::Nothing,
        };
        let span = Some(Span { module: self.module, text: self.text(text::Src::Role("@junction", r.def.clone())) });
        let y = self.local(Sym::Y_LOCAL, yt.clone(), LocalKind::ClosureParam);
        self.byref_depth += 1;
        let body = self.block(|fb| fill(fb, Atom::Local(y)));
        self.byref_depth -= 1;
        let body = body?;
        let out = self.ty(&body.ret);
        match_ty(&step_ty, &Ty::func(yt.clone(), out.clone()), &mut s);
        let c = Closure { kind: ClosureKind::ByRef, params: vec![y], handed: None, captures: Vec::new(), id: IdRule::None, name: Text::plain("step"), body, out: None, native: None };
        let step = self.let_(Ty::func(yt, out), Rhs::Closure(Box::new(c)), span.clone());
        let types = self.types(&mut s);
        let result = self.subst(&sig.result, &mut s);
        let dicts = self.lw.dicts(&r.args.cell);
        match direct {
            Some(b) => {
                let call = BuiltinCall { callee: self.lw.callee(&b), types, dicts, args: vec![step], last: Some(x), tail: false };
                Ok(self.let_(result, Rhs::Builtin(call), span))
            }
            None => {
                let d = r.call.def.clone();
                let f = self.lw.fn_of(&d);
                let (args, input) = match d.params.len() {
                    1 => (vec![step], x),
                    _ => (vec![step, x], Atom::Nothing),
                };
                let input = if matches!(d.in_ty(), Ty::Nothing) { Atom::Nothing } else { input };
                let call = Call { f, types, dicts, args, input, depth: 2, tail: Tail::No };
                Ok(self.let_(result, Rhs::Call(call), span))
            }
        }
    }

    /// The `@convert` `r` applied to `v` (`Run::convert`).
    fn convert(&mut self, r: &RoleCall, v: Atom) -> R<Atom> {
        let (conv, result) = self.conv(r, &self.ty(&v))?;
        let span = Some(Span { module: self.module, text: self.text(text::Src::Role("@convert", r.def.clone())) });
        Ok(self.let_(result, Rhs::Convert(conv, v), span))
    }

    /// The conversion `r` of a value of type `t`, and the type it gives.
    fn conv(&mut self, r: &RoleCall, t: &Ty) -> R<(Conv, Ty)> {
        let dicts = self.lw.dicts(&r.args.cell);
        let (sig, direct) = match &r.direct {
            Some(b) => (b.sig.clone(), Some(b.clone())),
            None => (r.call.def.sig.clone(), None),
        };
        let mut s = vec![None; sig.vars() as usize];
        if let Some(l) = &sig.last {
            match_ty(&l.ty, t, &mut s);
        }
        let result = self.subst(&sig.result, &mut s);
        let types = self.types(&mut s);
        let conv = match direct {
            Some(b) => Conv::Builtin { callee: self.lw.callee(&b), types, dicts },
            None => Conv::Fn { f: self.lw.fn_of(&r.call.def), types, dicts },
        };
        Ok((conv, result))
    }

    // Built-ins.

    /// A comparison `==` the check made structural.
    fn same(&mut self, b: &BuiltinRef, args: &crate::sema::ast::Args, x: &Atom) -> R<Atom> {
        let span = self.span(&Pipe::App(Fun::Builtin(b.clone()), args.clone()));
        let a = self.expr(&args[0], x.clone(), false)?;
        let c = self.expr(&args[1], x.clone(), false)?;
        Ok(self.let_(b.sig.result.clone(), Rhs::Same(a, c), span))
    }

    /// A call of a built-in fed `x`, its arguments reading `handed` where given (`Built::fed`);
    /// in tail position, as `Built::tail` makes it.
    fn builtin(&mut self, b: &BuiltinRef, args: &crate::sema::ast::Args, x: Atom, handed: Option<Atom>, tail: bool) -> R<Atom> {
        let tail = tail && rules::tail_builtin(b, args);
        let span = self.span(&Pipe::App(Fun::Builtin(b.clone()), args.clone()));
        let written = crate::sema::flow::written_last_at(b, args).filter(|_| !b.sig.gives_nothing());
        let same = written.is_none() && crate::interp::eval::compares_structurally(b, args);
        let cell = args.cell.clone();
        let Some(k) = written else {
            let b = b.clone();
            return self.feed(&cell, x, None, &mut |fb, read, y| {
                let read = read.or(handed.clone());
                match same {
                    true => fb.same(&b, args, &y),
                    false => fb.builtin_on(&b, args, args.len(), read.unwrap_or(y.clone()), y, tail, span.clone()),
                }
            });
        };
        let l = self.expr(&args[k], x.clone(), false)?;
        let b = b.clone();
        self.feed(&cell, l, None, &mut |fb, _, y| fb.builtin_on(&b, args, k, x.clone(), y, tail, span.clone()))
    }

    /// The built-in `b` run on `y`, the value of its last parameter, its first `n` arguments
    /// evaluated on `read` (`Built::on`).
    #[allow(clippy::too_many_arguments)]
    fn builtin_on(&mut self, b: &BuiltinRef, args: &crate::sema::ast::Args, n: usize, read: Atom, y: Atom, tail: bool, span: Option<Span>) -> R<Atom> {
        let dicts = self.lw.dicts(&args.cell);
        if let Impl::Case(c) = &b.imp {
            return self.case(b, c, args, y, tail, span);
        }
        let sig = &b.sig;
        let each = sig.each();
        let mut s = vec![None; sig.vars() as usize];
        let mut vals: Vec<Option<Atom>> = Vec::new();
        let kept = crate::interp::eval::kept_args(b, args, b.values_end(n), &self.lw.c.defs, &mut self.reuse);
        for i in 0..n {
            let a = &args[i];
            let p = sig.param(i).ok_or_else(|| format!("{} takes no argument {i}", b.name))?;
            let v = if b.is_value(i) {
                let start = self.blocks.last().map_or(0, Vec::len);
                let v = self.arg(a, &p.ty, read.clone())?;
                let v = match args.cell.wrap(i) {
                    Some(w) => self.convert(w, v)?,
                    None => v,
                };
                if i < 32 && kept >> i & 1 != 0 {
                    self.keep_from(start, &v);
                }
                Some(v)
            } else if p.ty.is_step() {
                None
            } else if ast::gives_tuple(a) {
                Some(self.tuple(a, read.clone(), false)?)
            } else if let Pipe::Lit(l) = a {
                Some(lit(l))
            } else {
                Some(self.step(a, read.clone(), false)?)
            };
            if let Some(v) = &v
                && !(p.rep == Rep::Many && matches!(p.ty, Ty::Var(k) if Some(k) == each))
            {
                match_ty(&p.ty, &self.ty(v), &mut s);
            }
            vals.push(v);
        }
        let (args_of, last) = match (&sig.last, &b.imp) {
            (Some(_), _) => (vals.len(), Some(y.clone())),
            (None, Impl::Method(_)) if !vals.is_empty() => (vals.len() - 1, vals.last().cloned().flatten()),
            (None, _) if sig.gives_nothing() && vals.len() < sig.params.len() => (vals.len(), Some(y.clone())),
            (None, _) if args.is_empty() && sig.gives_nothing() => (0, Some(y.clone())),
            (None, _) if sig.gives_nothing() && each.is_none() && !vals.is_empty() => (vals.len() - 1, vals.last().cloned().flatten()),
            (None, _) => (vals.len(), None),
        };
        if let (Some(p), Some(l)) = (&sig.last, &last) {
            match_ty(&p.ty, &self.ty(l), &mut s);
        }
        if let Some(t) = self.wanted(&args.cell).filter(|_| !sig.gives_nothing()) {
            match_ty(&sig.result, &t, &mut s);
        }
        for (i, val) in vals.iter_mut().enumerate().take(n) {
            if val.is_some() {
                continue;
            }
            let p = sig.param(i).expect("a parameter");
            let t = self.peek(&p.ty, &s);
            let in_tail = tail && p.tail && args.cell.wrap(i).is_none();
            let v = self.fn_arg(args, i, &t, in_tail)?;
            match_ty(&p.ty, &self.ty(&v), &mut s);
            *val = Some(v);
        }
        let mut vals: Vec<Atom> = vals.into_iter().map(|v| v.expect("each argument")).collect();
        vals.truncate(args_of);
        let result = match sig.gives_nothing() {
            true => Ty::Nothing,
            false => self.subst(&sig.result, &mut s),
        };
        let types = self.types(&mut s);
        if let Impl::Method(m) = &b.imp {
            let dict = dicts.first().cloned().ok_or("a method's call passes its dictionary")?;
            let tr = sig.wheres.first().map_or_else(|| Full::new(Sym::EMPTY, Sym::EMPTY), |(_, t)| t.full_name());
            let k = vals.len() + usize::from(last.is_some());
            let params = (0..k).map(|i| sig.param(i).map(|p| p.ty.clone()).ok_or_else(|| format!("{} takes no argument {i}", b.name))).collect::<R<Vec<_>>>()?;
            let call = MethodCall { tr, method: b.name, index: *m, dict, types, params, result: sig.result.clone(), args: vals, last };
            return Ok(self.let_(result, Rhs::Method(call), span));
        }
        if let Some(name) = tag_of_ctor(b) {
            let result = plain_ty(&args.cell).unwrap_or(result);
            return Ok(self.let_(result, Rhs::Tag(TagMake { name, value: last }), span));
        }
        let call = BuiltinCall { callee: self.lw.callee(b), types, dicts, args: vals, last, tail };
        match sig.gives_nothing() {
            true => {
                self.emit(StmtKind::Do(Rhs::Builtin(call)), span);
                Ok(y)
            }
            false => Ok(self.let_(result, Rhs::Builtin(call), span)),
        }
    }

    /// The closure argument `i` of the call `args` is, for a function parameter of type `t`
    /// (`fun::Fun::new`, `Call::run`).
    fn fn_arg(&mut self, args: &crate::sema::ast::Args, i: usize, t: &Ty, tail: bool) -> R<Atom> {
        let q = &args[i];
        // A function parameter of an `@inline` call passed on is its argument's closure, as the
        // body with the argument put in place passes it; in a tail position the call is the
        // closure's own, which loops.
        if let Pipe::Var(Slot::Param(k, ..)) = q
            && !tail
            && args.cell.wrap(i).is_none()
            && let Some(PFrame::Inline { closures, .. }) = self.params.get(self.active)
            && let Some(l) = closures.get(*k).copied().flatten()
        {
            return Ok(Atom::Local(self.access(l)));
        }
        if let Pipe::Var(Slot::Param(k, _, cell)) = q
            && !tail
            && args.cell.wrap(i).is_none()
            && cell.joint().is_none_or(|j| j.plain)
            && let Some(PFrame::Def(ls)) = self.params.get(self.active)
            && let Some(l) = ls.get(*k).copied()
        {
            return Ok(Atom::Local(self.access(l)));
        }
        let id = self.id_rule(q, args.cell.serial(), i);
        let out = args.cell.wrap_arc(i);
        self.by_ref(q, t, id, out.as_deref(), tail, None)
    }

    /// The closure argument `i` of the call `args` of a function named by an operator, for a
    /// function parameter: it reads the step's value `on` itself, whatever it is given
    /// (`tenon-lang/docs/evaluation.md` 5).
    fn reading(&mut self, args: &crate::sema::ast::Args, i: usize, t: &Ty, on: Atom) -> R<Atom> {
        let q = &args[i];
        let id = self.id_rule(q, args.cell.serial(), i);
        let out = args.cell.wrap_arc(i);
        self.by_ref(q, t, id, out.as_deref(), false, Some(on))
    }

    /// A closure of the step `q` run in the run it is written in, of type `t`; given `on`, `q` is
    /// an expression on it, which the closure's parameter does not give.
    fn by_ref(&mut self, q: &Pipe, t: &Ty, id: IdRule, out: Option<&RoleCall>, tail: bool, on: Option<Atom>) -> R<Atom> {
        let (ins, _) = t.params_of();
        let ins: Vec<Ty> = ins.into_iter().cloned().collect();
        let params: Vec<LocalId> = ins.iter().map(|t| self.local(Sym::X_LOCAL, t.clone(), LocalKind::ClosureParam)).collect();
        let x = params.last().map_or(Atom::Nothing, |p| Atom::Local(*p));
        self.byref_depth += 1;
        let body = self.block(|fb| {
            if let Some(on) = &on {
                return fb.expr(q, on.clone(), false);
            }
            if ins.len() == 1 && !crate::interp::eval::flows_not(q) && !matches!(q, Pipe::Apply(a) if !a.takes_previous && matches!(a.gives(), Ty::Fn(..))) {
                let r = t.params_of().1.clone();
                let cell = match q {
                    Pipe::App(_, args) => Some(&args.cell),
                    Pipe::Apply(a) => match &a.head {
                        Head::Call { call: Pipe::App(_, args), .. } => Some(&args.cell),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(c) = cell
                    && !free(&r)
                {
                    fb.want = Some((c.clone(), r));
                }
                return fb.step(q, x, tail);
            }
            let f = fb.closure(q, Some(t))?;
            let mut given: Vec<Atom> = params.iter().map(|p| Atom::Local(*p)).collect();
            let last = given.pop().unwrap_or(Atom::Nothing);
            fb.call_value(f, last, Some(given), None)
        });
        self.byref_depth -= 1;
        let body = body?;
        let (out, ty) = self.closure_out(out, &body.ret)?;
        let native = match on {
            Some(_) => None,
            None => self.native(q),
        };
        let name = self.written(q);
        let span = Span { module: self.module, text: name.clone() };
        let c = Closure { kind: ClosureKind::ByRef, params, handed: None, captures: Vec::new(), id, name, body, out, native };
        let fty = Ty::function(&ins, ty);
        Ok(self.let_(fty, Rhs::Closure(Box::new(c)), Some(span)))
    }

    fn closure_out(&mut self, out: Option<&RoleCall>, ret: &Atom) -> R<(Option<Conv>, Ty)> {
        let t = self.ty(ret);
        match out {
            None => Ok((None, t)),
            Some(r) => {
                let (c, t) = self.conv(r, &t)?;
                Ok((Some(c), t))
            }
        }
    }

    /// The number the function argument `q`, argument `i` of the call numbered `serial`, tells
    /// itself apart by (`fun::Fun::new`).
    fn id_rule(&mut self, q: &Pipe, serial: u64, i: usize) -> IdRule {
        let held = match q {
            Pipe::Var(Slot::Param(i, ..)) => match self.params.get(self.active) {
                Some(PFrame::Def(ls)) => ls.get(*i).copied(),
                Some(PFrame::Inline { extra: Some(Atom::Local(l)), args, .. }) if *i == args.len() => Some(*l),
                Some(PFrame::Inline { closures, .. }) => closures.get(*i).copied().flatten(),
                _ => None,
            },
            Pipe::Var(Slot::Local(n, Holds::Fn(..))) => self.name(*n),
            Pipe::Var(Slot::Given(k)) => self.givens.last().and_then(|g| g.params.get(*k).copied()),
            _ => None,
        };
        if let Some(l) = held {
            return IdRule::Same(self.access(l));
        }
        match q {
            Pipe::Apply(_) => IdRule::None,
            Pipe::App(Fun::Def(c), args) if c.def.late() => {
                let d = self.lw.target(&c.def);
                if d.bare() {
                    let plain = args.cell.joint().is_none_or(|j| j.plain);
                    let n = if plain { d.serial.0 } else { args.cell.serial() };
                    return IdRule::Fixed(self.lw.key(n));
                }
                self.node_rule(q, serial, i)
            }
            _ => self.node_rule(q, serial, i),
        }
    }

    /// The call of a built-in the function of the step `q` is, where a host may make it itself
    /// (`fun::Fun::native`): `q` such a call, or a call of a late bound function without
    /// parameters whose body after its last parameter is.
    fn native(&mut self, q: &Pipe) -> Option<Native> {
        let def = match q {
            Pipe::App(Fun::Def(c), _) if c.def.late() => Some(self.lw.target(&c.def)),
            _ => None,
        };
        let p = match &def {
            Some(d) if !d.bare() => return None,
            Some(d) => &*d.pipeline,
            None => q,
        };
        let Pipe::App(Fun::Builtin(b), args) = p else { return None };
        let fits = crate::sema::flow::written_last_at(b, args).is_none() && !self.reuse.previous.beside(args, &b.sig.params) && b.as_static().is_some();
        fits.then(|| Native { callee: self.lw.callee(b), junction: args.cell.joint().and_then(|j| j.junction.as_ref()).map(|r| r.def.clone()) })
    }

    fn node_rule(&mut self, q: &Pipe, serial: u64, i: usize) -> IdRule {
        match crate::host::fun::node(q, Some((serial, i))) {
            None => IdRule::None,
            Some(n) if self.lw.closed_arg(q, serial, i) => IdRule::Fixed(self.lw.key(n)),
            Some(_) if self.framed => IdRule::None,
            Some(n) => IdRule::IfBare(self.lw.key(n)),
        }
    }

    /// The `case` `c` on `y` (`How::Case`).
    fn case(&mut self, b: &BuiltinRef, c: &crate::types::sums::Cases, args: &crate::sema::ast::Args, y: Atom, tail: bool, span: Option<Span>) -> R<Atom> {
        let n = c.branches.len();
        let on = match c.nothing && args.len() > n {
            true => {
                let v = self.expr(&args[n], y.clone(), false)?;
                match args.cell.wrap(n) {
                    Some(w) => self.convert(w, v)?,
                    None => v,
                }
            }
            false => y.clone(),
        };
        let st = self.ty(&on);
        let sum = st.sum().cloned().ok_or_else(|| format!("case takes apart {st}, no sum"))?;
        let mut arms = Vec::new();
        let mut result: Option<Ty> = None;
        for (i, br) in c.branches.iter().enumerate() {
            let tag = br.tag;
            let (bind, x) = match br.form {
                crate::types::sums::Form::Carried => {
                    let name = tag.unwrap_or_default();
                    let ct = sum.tag(name).flatten().map(|t| unfold(t, &st)).ok_or_else(|| format!("tag {name} carries no value"))?;
                    let l = self.local(Sym::of_fmt(format_args!("#{name}")), ct, LocalKind::Temp);
                    (Some(l), Atom::Local(l))
                }
                crate::types::sums::Form::Bare => (None, Atom::Nothing),
                crate::types::sums::Form::Whole => {
                    let l = self.local(Sym::WHOLE_LOCAL, st.clone(), LocalKind::Temp);
                    (Some(l), Atom::Local(l))
                }
            };
            let body = self.block(|fb| fb.step(&args[i], x, tail))?;
            if !c.nothing {
                result.get_or_insert_with(|| self.ty(&body.ret));
            }
            let form = match br.form {
                crate::types::sums::Form::Carried => Form::Carried,
                crate::types::sums::Form::Bare => Form::Bare,
                crate::types::sums::Form::Whole => Form::Whole,
            };
            arms.push(Arm { tag, bind, form, body });
        }
        let _ = b;
        match c.nothing {
            true => {
                for a in &mut arms {
                    a.body.ret = Atom::Nothing;
                }
                self.emit(StmtKind::Do(Rhs::Case(Case { on, arms })), span);
                Ok(y)
            }
            false => {
                let r = plain_ty(&args.cell).unwrap_or_else(|| result.unwrap_or(Ty::Nothing));
                Ok(self.let_(r, Rhs::Case(Case { on, arms }), span))
            }
        }
    }

    /// `t` with the variables `s` binds put in place, each it does not bound to a free one.
    fn subst(&mut self, t: &Ty, s: &mut [Option<Ty>]) -> Ty {
        for (k, v) in s.iter_mut().enumerate() {
            if v.is_none() && t.holds_var(k as u32) {
                *v = Some(self.fresh_var());
            }
        }
        t.map_vars(&mut |k| s.get(k as usize).cloned().flatten().unwrap_or(Ty::Var(k)))
    }

    /// `subst` leaving `s` as it is: the variables it does not bind free ones here.
    fn peek(&mut self, t: &Ty, s: &[Option<Ty>]) -> Ty {
        let mut s = s.to_vec();
        self.subst(t, &mut s)
    }

    fn types(&mut self, s: &mut [Option<Ty>]) -> Vec<Ty> {
        (0..s.len()).map(|k| match &s[k] {
            Some(t) => t.clone(),
            None => {
                let t = self.fresh_var();
                s[k] = Some(t.clone());
                t
            }
        }).collect()
    }

    // Calls of functions that are not `@inline`.

    /// A call of `c.def` fed `x`, its arguments reading `handed` where given; in tail position,
    /// a call of the function being lowered is made in place of its body's run.
    fn def_call(&mut self, c: &Arc<crate::sema::defs::Call>, args: &crate::sema::ast::Args, x: Atom, handed: Option<Atom>, tail: bool) -> R<Atom> {
        let d = self.lw.target(&c.def);
        let me = tail && args.cell.joint().is_none_or(|j| j.plain) && self.is_self(&c.def);
        let span = self.span(&Pipe::App(Fun::Def(c.clone()), args.clone()));
        let cell = args.cell.clone();
        let Some(k) = crate::interp::eval::written_at(&c.def, args) else {
            return self.feed(&cell, x, None, &mut |fb, read, y| fb.run_def(&d, args, args.len(), None, y, read.or(handed.clone()), me, span.clone()));
        };
        let l = self.expr(&args[k], x.clone(), false)?;
        let vals = self.arg_values(&d.sig.params, args, k, handed.clone().unwrap_or(x))?;
        let plain = cell.joint().is_none_or(|j| j.plain);
        match plain {
            true => self.run_def(&d, args, k, Some(vals), l, handed, me, span),
            false => self.feed(&cell, l, None, &mut |fb, read, y| fb.run_def(&d, args, k, Some(vals.clone()), y, read.or(handed.clone()), me, span.clone())),
        }
    }

    /// The type the call of `cell` gives: the one the check gives, else the one its function
    /// argument is to give (`want`).
    fn wanted(&mut self, cell: &Cell) -> Option<Ty> {
        let want = match &self.want {
            Some((c, t)) if c.same(cell) => Some(t.clone()),
            _ => None,
        };
        match plain_ty(cell) {
            Some(t) if !free(&t) => Some(t),
            t => want.or(t),
        }
    }

    /// Whether `d` is the function being lowered, which a late call of its name runs.
    fn is_me(&self, d: &Arc<Def>) -> bool {
        self.tail.as_ref().is_some_and(|t| Arc::ptr_eq(&t.def, d))
    }

    /// Whether a call of `d` is one of the function being lowered by name (`Tail::is_self`).
    fn is_self(&mut self, d: &Def) -> bool {
        let Some(t) = &mut self.tail else { return false };
        let is = rules::is_self_call(d, &t.def);
        if is {
            t.made = true;
        }
        is
    }

    /// The values of the first `k` arguments of `args` for the value parameters of `params`,
    /// evaluated on `v` and made by their conversions; nothing in the places of the others
    /// (`eval::arg_values`).
    fn arg_values(&mut self, params: &[crate::types::Param], args: &crate::sema::ast::Args, k: usize, v: Atom) -> R<Vec<Atom>> {
        let mut out = Vec::new();
        for i in 0..k {
            out.push(match crate::interp::eval::value_param(params, i) {
                Some(t) => {
                    let a = self.arg(&args[i], t, v.clone())?;
                    match args.cell.wrap(i) {
                        Some(w) => self.convert(w, a)?,
                        None => a,
                    }
                }
                None => Atom::Nothing,
            });
        }
        Ok(out)
    }

    /// The call of `d` with the first `n` arguments of `args` on `x`.
    #[allow(clippy::too_many_arguments)]
    fn run_def(&mut self, d: &Arc<Def>, args: &crate::sema::ast::Args, n: usize, vals: Option<Vec<Atom>>, x: Atom, read: Option<Atom>, me: bool, span: Option<Span>) -> R<Atom> {
        let frame = d.frame();
        let fills = n + 1 == d.params.len() && frame.fills;
        let (x, fed, read) = match fills {
            true if frame.fns_last => (Atom::Nothing, Some(x), None),
            true => {
                let v = match args.cell.wrap(n) {
                    Some(w) => self.convert(w, x)?,
                    None => x,
                };
                (Atom::Nothing, Some(v), None)
            }
            false => (x, None, read),
        };
        let through = me && self.through(d, args, n);
        let given = read.unwrap_or(x.clone());
        let mut out: Vec<Option<Atom>> = Vec::new();
        for (i, p) in d.params.iter().enumerate() {
            let v = if i < n {
                match (&p.ty, &vals) {
                    (Ty::Fn(..), _) if through => Some(self.param_value_plain(i)?),
                    (Ty::Fn(..), _) => None,
                    (_, Some(vs)) => Some(vs[i].clone()),
                    (t, None) => {
                        let a = self.arg(&args[i], t, given.clone())?;
                        Some(match args.cell.wrap(i) {
                            Some(w) => self.convert(w, a)?,
                            None => a,
                        })
                    }
                }
            } else if i == n && let Some(v) = &fed {
                Some(v.clone())
            } else if i == n && !d.step() && !matches!(p.ty, Ty::Fn(..)) {
                Some(x.clone())
            } else {
                return Err(format!("{} is called without its parameter {}", d.full(), p.name));
            };
            out.push(v);
        }
        let input = match d.in_ty() {
            Ty::Nothing => Atom::Nothing,
            _ => x.clone(),
        };
        let args_out = self.call_args(d, args, out, &input, None)?;
        let (out, types, result) = args_out;
        let f = self.lw.fn_of(d);
        let dicts = self.lw.dicts(&args.cell);
        let tail = match me && d.out.is_none() && self.is_me(d) {
            true => Tail::Loop { through },
            false => Tail::No,
        };
        let depth = if tail == Tail::No { 1 } else { 0 };
        let call = Call { f, types, dicts, args: out, input, depth, tail };
        match d.sig.gives_nothing() {
            true => {
                self.emit(StmtKind::Do(Rhs::Call(call)), span);
                Ok(x)
            }
            false => Ok(self.let_(result, Rhs::Call(call), span)),
        }
    }

    /// The arguments of a call of `d` with `args`: those given, the closures of the function
    /// arguments made with the types the others tell; the types its variables stand for, and
    /// what it gives.
    fn call_args(&mut self, d: &Def, args: &crate::sema::ast::Args, out: Vec<Option<Atom>>, input: &Atom, _hint: Option<Ty>) -> R<(Vec<Atom>, Vec<Ty>, Ty)> {
        let mut s = vec![None; d.sig.vars() as usize];
        for (p, v) in d.params.iter().zip(&out) {
            if let Some(v) = v {
                match_ty(&p.ty, &self.ty(v), &mut s);
            }
        }
        match_ty(d.in_ty(), &self.ty(input), &mut s);
        if let Some(t) = self.wanted(&args.cell).filter(|_| !d.sig.gives_nothing()) {
            match_ty(&d.sig.result, &t, &mut s);
        }
        let mut done = Vec::with_capacity(out.len());
        for (i, (p, v)) in d.params.iter().zip(out).enumerate() {
            let v = match v {
                Some(v) => v,
                None => {
                    let t = self.peek(&p.ty, &s);
                    let v = self.fn_arg(args, i, &t, false)?;
                    match_ty(&p.ty, &self.ty(&v), &mut s);
                    v
                }
            };
            done.push(v);
        }
        let result = if d.sig.gives_nothing() { Ty::Nothing } else { self.subst(&d.sig.result, &mut s) };
        Ok((done, self.types(&mut s), result))
    }

    /// Whether a call of `d` with `args` passes each function parameter on as it is (`Tail::through`).
    fn through(&self, d: &Def, args: &crate::sema::ast::Args, n: usize) -> bool {
        let in_inline = matches!(self.params.get(self.active), Some(PFrame::Inline { .. }));
        !in_inline && rules::passes_through(d, args, n)
    }

    /// A call of a function that gives a tuple or a function value read as a value
    ///.
    fn tuple_def(&mut self, c: &Arc<crate::sema::defs::Call>, args: &crate::sema::ast::Args, x: Atom, handed: Option<Atom>, tail: bool) -> R<Atom> {
        let d = self.lw.target(&c.def);
        let me = tail && self.is_self(&c.def);
        let span = self.span(&Pipe::App(Fun::Def(c.clone()), args.clone()));
        let read = handed.unwrap_or(x.clone());
        let mut out: Vec<Option<Atom>> = Vec::new();
        for (i, p) in d.params.iter().enumerate().take(args.len() + 1) {
            if i == args.len() {
                if !d.step() && !matches!(p.ty, Ty::Fn(..)) {
                    out.push(Some(x.clone()));
                }
                break;
            }
            out.push(match &p.ty {
                Ty::Fn(..) => None,
                t => {
                    let a = self.arg(&args[i], t, read.clone())?;
                    Some(match args.cell.wrap(i) {
                        Some(w) => self.convert(w, a)?,
                        None => a,
                    })
                }
            });
        }
        if out.len() != d.params.len() {
            return Err(format!("{} is read as a value without all its parameters", d.full()));
        }
        let input = match d.in_ty() {
            Ty::Nothing => Atom::Nothing,
            _ => x,
        };
        let (out, types, result) = self.call_args(&d, args, out, &input, None)?;
        let dicts = self.lw.dicts(&args.cell);
        let f = self.lw.fn_of(&d);
        let tail = match me && self.is_me(&d) {
            true => Tail::Loop { through: false },
            false => Tail::No,
        };
        let depth = if tail == Tail::No { 1 } else { 0 };
        let call = Call { f, types, dicts, args: out, input, depth, tail };
        Ok(self.let_(result, Rhs::Call(call), span))
    }

    // Parameters.

    /// `Slot::Param(i)` as a step on `x`: a value parameter's value, else its argument run on
    /// `x`, one call deeper, or in tail position its argument itself (`Tail::param_arg`).
    fn param_step(&mut self, i: usize, cell: &Cell, x: Atom, tail: bool) -> R<Atom> {
        let frame = self.params.get(self.active).cloned().unwrap_or(PFrame::None);
        match frame {
            PFrame::None => Err(format!("parameter {i} read outside the body of its function")),
            PFrame::Def(ls) => {
                let l = *ls.get(i).ok_or_else(|| format!("parameter {i} of no function"))?;
                let l = self.access(l);
                match self.locals[l as usize].ty.clone() {
                    Ty::Fn(..) => {
                        let f = Atom::Local(l);
                        self.feed(cell, x, None, &mut |fb, _, y| fb.call_value(f.clone(), y, None, None))
                    }
                    t => Ok(self.let_(t, Rhs::Atom(Atom::Local(l)), None)),
                }
            }
            PFrame::Inline { def, args, caller, closures, vals, extra, read, tail: frame_tail } => {
                let fun = def.params.get(i).is_some_and(|p| matches!(p.ty, Ty::Fn(..)));
                if !fun {
                    return self.inline_value(i, &def, &args, caller, vals.as_deref(), extra.as_ref(), read.or(Some(x)).expect("a value"));
                }
                if let Some(e) = extra.filter(|_| i == args.len()) {
                    return self.feed(cell, x, None, &mut |fb, _, y| fb.call_value(e.clone(), y, None, None));
                }
                let plain = cell.joint().is_none_or(|j| j.plain);
                let in_tail = tail && frame_tail && plain && i < args.len() && args.cell.wrap(i).is_none() && self.tail.as_ref().is_some_and(|t| rules::calls_itself(&args[i], &t.def));
                if in_tail {
                    let active = self.active;
                    self.active = caller;
                    let r = self.step(&args[i], x, true);
                    self.active = active;
                    return r;
                }
                let l = closures.get(i).copied().flatten().ok_or_else(|| format!("function parameter {i} has no argument"))?;
                let l = self.access(l);
                self.feed(cell, x, None, &mut |fb, _, y| fb.call_value(Atom::Local(l), y, None, None))
            }
        }
    }

    /// The function parameter `i` of the function under way, as the closure its argument is.
    fn param_fn(&mut self, i: usize) -> Option<Atom> {
        match self.params.get(self.active).cloned()? {
            PFrame::Def(ls) => {
                let l = *ls.get(i)?;
                Some(Atom::Local(self.access(l)))
            }
            PFrame::Inline { args, closures, extra, .. } => {
                if let Some(e) = extra.filter(|_| i == args.len()) {
                    return Some(e);
                }
                let l = closures.get(i).copied().flatten()?;
                Some(Atom::Local(self.access(l)))
            }
            PFrame::None => None,
        }
    }

    /// The value of the value parameter `i` of an `@inline` call run in a frame (`Run::value_param`).
    #[allow(clippy::too_many_arguments)]
    fn inline_value(&mut self, i: usize, def: &Def, args: &crate::sema::ast::Args, caller: usize, vals: Option<&[Atom]>, extra: Option<&Atom>, read: Atom) -> R<Atom> {
        if let Some(v) = vals.and_then(|vs| vs.get(i)) {
            return Ok(v.clone());
        }
        if let Some(v) = extra.filter(|_| i == args.len()) {
            let v = v.clone();
            return match args.cell.wrap(i) {
                Some(w) => self.convert(w, v),
                None => Ok(v),
            };
        }
        if i >= args.len() {
            return Err(format!("value parameter {i} of {} without an argument", def.full()));
        }
        let active = self.active;
        self.active = caller;
        let v = self.arg(&args[i], &def.params[i].ty, read);
        self.active = active;
        let v = v?;
        match args.cell.wrap(i) {
            Some(w) => self.convert(w, v),
            None => Ok(v),
        }
    }

    /// The function value of the function parameter `i` (`Run::param_closure`).
    fn param_value(&mut self, i: usize) -> R<Atom> {
        let frame = self.params.get(self.active).cloned().unwrap_or(PFrame::None);
        let f = match &frame {
            PFrame::Inline { extra: Some(e), args, .. } if i == args.len() => return Ok(e.clone()),
            PFrame::Inline { closures, .. } => closures.get(i).copied().flatten(),
            PFrame::Def(ls) => ls.get(i).copied(),
            PFrame::None => None,
        };
        let l = f.ok_or_else(|| format!("function parameter {i} has no argument"))?;
        let l = self.access(l);
        let ty = self.locals[l as usize].ty.clone();
        Ok(self.let_(ty, Rhs::Freeze(Atom::Local(l)), None))
    }

    /// The function parameter `i` as it is, passed on by a tail call.
    fn param_value_plain(&mut self, i: usize) -> R<Atom> {
        match self.params.get(self.active) {
            Some(PFrame::Def(ls)) => Ok(Atom::Local(ls[i])),
            _ => Err("a tail call passes on the parameters of a function".into()),
        }
    }

    /// The function value `f` applied to `x`, one call deeper.
    fn call_value(&mut self, f: Atom, x: Atom, more: Option<Vec<Atom>>, handed: Option<Atom>) -> R<Atom> {
        let ft = self.ty(&f);
        let (ps, r) = ft.params_of();
        let (ps, r): (Vec<Ty>, Ty) = (ps.into_iter().cloned().collect(), r.clone());
        let args = more.unwrap_or_default();
        let given = args.len() + 1;
        let result = match given >= ps.len() {
            true => r,
            false => Ty::function(&ps[args.len()..ps.len() - 1], r),
        };
        Ok(self.let_(result, Rhs::Apply(Apply { f, args, last: Some(x), handed, written: None }), None))
    }

    // `@inline` calls.

    /// A call of the `@inline` function `c.def` fed `x`, its arguments reading `handed`; `step`:
    /// a step of it passes on `x` where it gives nothing.
    fn inline(&mut self, c: &Arc<crate::sema::defs::Call>, args: &crate::sema::ast::Args, x: Atom, handed: Option<Atom>, tail: bool, step: bool) -> R<Atom> {
        let d = c.def.clone();
        let nothing = d.sig.gives_nothing();
        let plain = args.cell.joint().is_none_or(|j| j.plain);
        let tail = tail && plain;
        let cell = args.cell.clone();
        let written = crate::interp::eval::written_at(&d, args);
        let r = match written {
            None => self.feed(&cell, x.clone(), None, &mut |fb, read, y| fb.whole(c, args, args.len(), Some(&args[..]), y, read.or(handed.clone()), None, tail)),
            Some(k) => {
                let infix = crate::interp::eval::infix(&d);
                let done = crate::interp::eval::values_done(&d.sig.params, &args[..k]);
                let written = |fb: &mut Self, v: Atom, read: Atom, fed: bool| -> R<Atom> {
                    let l = fb.expr(&args[k], v, false)?;
                    let direct = done.then_some(&args[..k]);
                    let vals = match done {
                        true => None,
                        false => Some(fb.arg_values(&d.sig.params, args, k, read)?),
                    };
                    match fed {
                        true => fb.feed(&cell, l, None, &mut |fb, r, y| fb.whole(c, args, k, direct, y, r.or(handed.clone()), vals.clone(), tail)),
                        false => fb.whole(c, args, k, direct, l, handed.clone(), vals.clone(), tail),
                    }
                };
                match infix && !nothing {
                    true => self.feed(&cell, x.clone(), None, &mut |fb, read, y| {
                        let r = read.or(handed.clone()).unwrap_or(y.clone());
                        written(fb, y, r, false)
                    }),
                    false => written(self, x.clone(), handed.clone().unwrap_or(x.clone()), !infix),
                }
            }
        }?;
        Ok(if nothing && step { x } else { r })
    }

    /// The body of the call `c` with its first `n` arguments of `args` on `x`: with the arguments in place where `direct` gives them and that runs as the
    /// call, else in a frame.
    #[allow(clippy::too_many_arguments)]
    fn whole(&mut self, c: &Arc<crate::sema::defs::Call>, args: &crate::sema::ast::Args, n: usize, direct: Option<&[Pipe]>, x: Atom, read: Option<Atom>, vals: Option<Vec<Atom>>, tail: bool) -> R<Atom> {
        let d = c.def.clone();
        if n + 1 == d.params.len() && !d.step() {
            let all = vec![ast::given_value(); n + 1];
            let c2 = Arc::new(c.with_args(&all)?);
            return self.frame_body(&c2, args, n, None, Atom::Nothing, None, vals, Some(x), tail);
        }
        let body = direct.and_then(|a| c.direct(a)).cloned();
        match body {
            Some(b) => self.body_steps(&d, &b, x, true, tail),
            None => self.frame_body(c, args, n, None, x, read, vals, None, tail),
        }
    }

    /// The body of the call `c` run in a frame of its arguments.
    #[allow(clippy::too_many_arguments)]
    fn frame_body(&mut self, c: &Arc<crate::sema::defs::Call>, args: &crate::sema::ast::Args, n: usize, _direct: Option<&[Pipe]>, x: Atom, read: Option<Atom>, vals: Option<Vec<Atom>>, extra: Option<Atom>, tail: bool) -> R<Atom> {
        let d = c.def.clone();
        let caller = self.active;
        let mut closures = Vec::new();
        for (i, p) in d.params.iter().enumerate() {
            closures.push(match &p.ty {
                Ty::Fn(..) if i < n && i < args.len() => {
                    let active = self.active;
                    self.active = caller;
                    let t = &c.params()[i].ty;
                    let r = match crate::interp::eval::infix(&d) {
                        true => self.reading(args, i, t, x.clone()),
                        false => self.fn_arg(args, i, t, false),
                    };
                    self.active = active;
                    Some(local_of(&r?))
                }
                _ => None,
            });
        }
        let site_args = match n == args.len() {
            true => args.clone(),
            false => args.with_list(args[..n].to_vec()),
        };
        let frame = PFrame::Inline { def: d.clone(), args: site_args, caller, closures, vals, extra, read, tail };
        self.params.push(frame);
        let (active, framed) = (self.active, self.framed);
        self.active = self.params.len() - 1;
        self.framed = true;
        let r = self.body_steps(&d, &c.body.clone(), x, false, tail);
        self.active = active;
        self.framed = framed;
        self.params.pop();
        r
    }

    /// The steps of the body `body` of `d` on `x`, put in place where `direct`.
    fn body_steps(&mut self, d: &Def, body: &Pipe, x: Atom, direct: bool, tail: bool) -> R<Atom> {
        if d.expr || d.gives().is_some() {
            let (binds, last) = match body {
                Pipe::Seq(ps) if !direct && d.has_names() => ps.split_last().map(|(l, b)| (b, l)).expect("a body"),
                b => (&[][..], b),
            };
            let run = |fb: &mut Self| -> R<Atom> {
                for q in binds {
                    fb.step(q, x.clone(), false)?;
                }
                match d.expr {
                    true => fb.expr(last, x.clone(), tail),
                    false => fb.tuple(last, x.clone(), tail),
                }
            };
            return self.scoped_if(body, run);
        }
        let ps = match body {
            Pipe::Seq(ps) => &ps[..],
            b => std::slice::from_ref(b),
        };
        let mut v = x;
        for (i, q) in ps.iter().enumerate() {
            v = self.step(q, v, tail && i + 1 == ps.len())?;
        }
        Ok(v)
    }

    // Applications.

    fn apply(&mut self, a: &Arc<ast::Apply>, x: Atom) -> R<Atom> {
        match a.takes_previous {
            true => {
                let a2 = a.clone();
                self.feed(&a.feed, x, None, &mut |fb, read, y| fb.apply_whole(&a2, y, read))
            }
            false => self.apply_whole(a, x, None),
        }
    }

    /// The application `a` on `v`, its arguments reading `read`, else `v`.
    fn apply_whole(&mut self, a: &Arc<ast::Apply>, v: Atom, read: Option<Atom>) -> R<Atom> {
        let span = self.span(&Pipe::Apply(a.clone()));
        match &a.head {
            Head::Call { .. } => {
                let given = match (a.holes.len(), self.ty(&v)) {
                    (1, t) => vec![t],
                    (k, Ty::Tuple(ref ts)) if ts.len() == k => ts.to_vec(),
                    _ => Vec::new(),
                };
                let hint = (a.takes_previous && given.len() == a.holes.len()).then(|| Ty::function(&given, Ty::Nothing));
                let read = read.unwrap_or(v.clone());
                let handed = a.takes_previous.then(|| self.ty(&read));
                let f = self.lambda(a, hint.as_ref(), handed)?;
                if !a.takes_previous {
                    return Ok(f);
                }
                let (more, last) = self.spread(a.holes.len(), v)?;
                let r = self.call_value(f, last, Some(more), Some(read))?;
                if let Some(s) = span {
                    self.set_span(s);
                }
                Ok(r)
            }
            Head::Value(f, args) => {
                let by_ref = a.applied_param().and_then(|i| self.param_fn(i));
                let fv = match by_ref {
                    Some(f) => f,
                    None => self.closure(f, None)?,
                };
                let read = read.unwrap_or(v.clone());
                let fps: Vec<Ty> = self.ty(&fv).params_of().0.into_iter().cloned().collect();
                let mut vals = Vec::new();
                for (k, (q, t)) in args.iter().enumerate() {
                    let t = match fps.get(k) {
                        Some(p) if matches!(t, Ty::Nothing) || t.has_vars() && !p.has_vars() => p,
                        _ => t,
                    };
                    let x = self.arg(q, t, read.clone())?;
                    let x = match (self.ty(&x), a.feed.wrap(k)) {
                        (_, None) => x,
                        (Ty::Fn(..), Some(w)) => {
                            let ft = self.ty(&x);
                            let (ps, r) = ft.params_of();
                            let (ps, r): (Vec<Ty>, Ty) = (ps.into_iter().cloned().collect(), r.clone());
                            let (c, r) = self.conv(w, &r)?;
                            self.let_(Ty::function(&ps, r), Rhs::Then(x, c), None)
                        }
                        (_, Some(w)) => self.convert(w, x)?,
                    };
                    vals.push(x);
                }
                let last = match a.takes_previous {
                    true => {
                        let (more, last) = self.spread(a.holes.len(), v)?;
                        vals.extend(more);
                        Some(last)
                    }
                    false => None,
                };
                let ft = self.ty(&fv);
                let (ps, r) = ft.params_of();
                let (ps, r): (Vec<Ty>, Ty) = (ps.into_iter().cloned().collect(), r.clone());
                let given = vals.len() + usize::from(last.is_some());
                let result = match given >= ps.len() {
                    true => r,
                    false => Ty::function(&ps[vals.len()..ps.len() - usize::from(last.is_some())], r),
                };
                let Head::Value(written, _) = &a.head else { unreachable!("an application of a function value") };
                let written = Some(self.written(written));
                Ok(self.let_(result, Rhs::Apply(Apply { f: fv, args: vals, last, handed: None, written }), span))
            }
        }
    }

    fn set_span(&mut self, s: Span) {
        if let Some(st) = self.blocks.last_mut().and_then(|b| b.last_mut()) {
            st.span = Some(s);
        }
    }

    /// `v` spread over `holes` parameters: the positions of a tuple where there are several
    /// (`eval::spread`).
    fn spread(&mut self, holes: usize, v: Atom) -> R<(Vec<Atom>, Atom)> {
        if holes <= 1 {
            return Ok((Vec::new(), v));
        }
        let ts = match &self.ty(&v) {
            Ty::Tuple(ts) => ts.clone(),
            _ => return Ok((Vec::new(), v)),
        };
        let ls: Vec<LocalId> = ts.iter().map(|t| self.temp(t.clone())).collect();
        self.emit(StmtKind::Unpack(ls.iter().map(|l| Some(*l)).collect(), v), None);
        let mut atoms: Vec<Atom> = ls.into_iter().map(Atom::Local).collect();
        let last = atoms.pop().expect("a position");
        Ok((atoms, last))
    }

    /// The function value of the call with parameters left `a` (of an `Apply`): its
    /// parameters the holes, its body the call once each is given, the value
    /// its arguments read of type `handed` where the application gives one, else its last
    /// parameter's.
    fn lambda(&mut self, a: &Arc<ast::Apply>, hint: Option<&Ty>, handed: Option<Ty>) -> R<Atom> {
        let Head::Call { call, on_set, .. } = &a.head else { return Err("a call with parameters left".into()) };
        let span = self.span(&Pipe::Apply(a.clone()));
        let known = hint.cloned().or_else(|| plain_ty(&a.feed)).filter(|t| matches!(t, Ty::Fn(..)) && t.params_of().0.len() == a.holes.len());
        let tys: Vec<Ty> = match &known {
            Some(t) => t.params_of().0.into_iter().cloned().collect(),
            None => a.holes.iter().map(|p| p.ty.clone()).collect(),
        };
        self.copies.push(Level::default());
        let framed = std::mem::replace(&mut self.framed, false);
        let params: Vec<LocalId> = a.holes.iter().zip(&tys).map(|(p, t)| self.local(p.name, t.clone(), LocalKind::ClosureParam)).collect();
        let reads = !crate::interp::eval::flows_not(call) && matches!(call, Pipe::App(_, args) if args.cell.reads_handed());
        let handed = reads.then(|| {
            let t = handed.unwrap_or_else(|| tys.last().cloned().unwrap_or(Ty::Nothing));
            self.local(Sym::HANDED_LOCAL, t, LocalKind::ClosureParam)
        });
        self.givens.push(GFrame { params: params.clone() });
        let set = match (on_set, params.last()) {
            (true, Some(l)) => Atom::Local(*l),
            _ => Atom::Nothing,
        };
        let values = matches!(a.result, Ty::Tuple(_) | Ty::Fn(..));
        let h = handed.map(Atom::Local);
        let body = self.block(|fb| fb.handed(call, values, set, h));
        self.givens.pop();
        let level = self.copies.pop().expect("a level");
        self.framed = framed;
        let body = body?;
        let id = IdRule::None;
        let ty = Ty::function(&tys, self.ty(&body.ret));
        let name = self.written(&Pipe::Apply(a.clone()));
        let c = Closure { kind: ClosureKind::Copy, params, handed, captures: level.captures, id, name, body, out: None, native: None };
        Ok(self.let_(ty, Rhs::Closure(Box::new(c)), span))
    }

    /// The call `call` of a function value once each of its parameters is given, on `set`, its
    /// arguments reading `handed`.
    fn handed(&mut self, call: &Pipe, values: bool, set: Atom, handed: Option<Atom>) -> R<Atom> {
        let reads = handed.is_some();
        match call {
            Pipe::App(Fun::Builtin(b), args) if reads && !crate::interp::eval::same_call(b, args) => {
                let r = self.builtin(b, args, set.clone(), handed, false)?;
                Ok(if b.sig.gives_nothing() { set } else { r })
            }
            Pipe::App(Fun::Def(c), args) if reads && c.def.inline => self.inline(c, args, set, handed, false, !values),
            Pipe::App(Fun::Def(c), args) if reads && (!values || crate::interp::eval::written_at(&c.def, args).is_some()) => {
                let r = self.def_call(c, args, set.clone(), handed, false)?;
                Ok(if c.def.sig.gives_nothing() { set } else { r })
            }
            Pipe::App(Fun::Def(c), args) if reads => self.tuple_def(c, args, set, handed, false),
            call if values => self.tuple(call, set, false),
            call => self.step(call, set, false),
        }
    }

    /// A function value over the term `p`, one parameter the value it is given:
    /// it copies the variables it reads.
    fn captured(&mut self, p: &Pipe, ty: Option<Ty>, out: Option<&RoleCall>) -> R<Atom> {
        if let Pipe::Apply(a) = p
            && !a.filled()
            && matches!(a.head, Head::Call { .. })
        {
            return self.lambda(a, ty.as_ref(), None);
        }
        let span = self.span(p);
        let ins: Vec<Ty> = match &ty {
            Some(t @ Ty::Fn(..)) => t.params_of().0.into_iter().cloned().collect(),
            _ => vec![self.fresh_var()],
        };
        self.copies.push(Level::default());
        let framed = std::mem::replace(&mut self.framed, false);
        let params: Vec<LocalId> = ins.iter().map(|t| self.local(Sym::X_LOCAL, t.clone(), LocalKind::ClosureParam)).collect();
        let x = match params.len() {
            1 => Atom::Local(params[0]),
            _ => Atom::Nothing,
        };
        let body = self.block(|fb| {
            let x = match fb.locals.len() {
                _ if params.len() > 1 => {
                    let tt = Ty::Tuple(ins.iter().cloned().collect());
                    fb.let_(tt, Rhs::Tuple(params.iter().map(|p| Atom::Local(*p)).collect()), None)
                }
                _ => x,
            };
            match p {
                Pipe::Apply(a) if a.filled() => fb.seq(std::slice::from_ref(p), x, false),
                p => fb.step(p, x, false),
            }
        });
        let level = self.copies.pop().expect("a level");
        self.framed = framed;
        let body = body?;
        let (out, rt) = self.closure_out(out, &body.ret)?;
        let id = match crate::host::fun::node(p, None) {
            None => IdRule::None,
            Some(n) if self.lw.closed(p) => IdRule::Fixed(self.lw.key(n)),
            Some(n) => IdRule::IfBare(self.lw.key(n)),
        };
        let native = self.native(p);
        let c = Closure { kind: ClosureKind::Copy, params, handed: None, captures: level.captures, id, name: self.written(p), body, out, native };
        let fty = Ty::function(&ins, rt);
        Ok(self.let_(fty, Rhs::Closure(Box::new(c)), span))
    }
}

/// The full name of the built-in `b`; its name alone for one of no module (a `case`).
fn full_name(b: &crate::host::builtins::Builtin) -> Full {
    Full::new(b.module, b.name)
}

/// The Rust type the `foreign` item of the foreign type of `t` declares (`crate::` the crate
/// that registers it), each of its parameters replaced by the Rust type of the same place in
/// `args` (`std::vec::Vec<a>` with `u64` is `std::vec::Vec<u64>`).
pub fn foreign_path(t: &Ty, args: &[String]) -> Option<String> {
    let Ty::Foreign(e, _) = t else { return None };
    let path = crate::host::registry::installed().paths().foreign(e.name())?;
    let params = &e.ty().params;
    if params.len() != args.len() {
        return None;
    }
    let ident = |c: char| c.is_alphanumeric() || c == '_';
    let mut out = String::with_capacity(path.len());
    let mut at = 0;
    while at < path.len() {
        let rest = &path[at..];
        let n = rest.find(|c| !ident(c)).unwrap_or(rest.len()).max(rest.chars().next().map_or(0, char::len_utf8));
        let word = &rest[..n];
        let segment = path[..at].ends_with("::") || rest[n..].starts_with("::");
        match params.iter().position(|p| p == word).filter(|_| !segment) {
            Some(k) => out.push_str(&args[k]),
            None => out.push_str(word),
        }
        at += n;
    }
    Some(out)
}

/// The `extern` items of the registered source of `module`, the methods of its implementations
/// too, each with its full name and the Rust path it declares: what code registering the
/// library in process is written for.
pub fn module_externs(module: Sym) -> Vec<(Full, &'static crate::types::Sig, Option<Sym>)> {
    let reg = crate::host::registry::installed();
    let items = reg.builtins().iter().filter(|b| b.module == module).map(|b| &b.sig);
    let methods = crate::types::traits::method_sigs_of(module);
    items.chain(methods).map(|s| (s.full_name(), s, extern_path(s.full_name()))).collect()
}

/// The foreign types the registered source of `module` declares: each one's name, carrier,
/// whether it is `@clone`, and the Rust path it declares.
pub fn module_types(module: Sym) -> Vec<(Sym, crate::host::rep::Carrier, bool, Option<&'static str>)> {
    let paths = crate::host::registry::installed().paths();
    crate::types::foreign_types().iter().filter(|t| t.module == module).map(|t| (t.name, t.carrier, t.cloned, paths.foreign(t.name))).collect()
}

/// Whether compiled code holds the values of the foreign type `t` in an `Rc`: carried as `obj`
/// and not declared `@clone`.
pub fn in_rc(t: &Ty) -> bool {
    matches!(t, Ty::Foreign(e, _) if e.ty().carrier == crate::host::rep::Carrier::Obj && !e.ty().cloned)
}

/// Whether a host function's argument of type `t` is given through `rt::Given`: a type held in
/// an `Rc` (`in_rc`), or a list or option of one.
pub fn holds_rc(t: &Ty) -> bool {
    in_rc(t)
        || t.opt_of().is_some_and(in_rc)
        || matches!(t, Ty::Foreign(_, xs) if t.is_list() && in_rc(&xs[0]))
}

/// The Rust path the `extern` item of full name `full` declares, a method of an implementation
/// too.
pub fn extern_path(full: Full) -> Option<Sym> {
    crate::host::registry::installed().paths().named(full)
}

/// The registered trait of full name `full`.
fn registered_trait(full: Full) -> Option<&'static Arc<crate::types::traits::Trait>> {
    crate::types::traits::registered().iter().find(|t| t.full_name() == full)
}

/// The Rust trait the registered trait of full name `full` declares (`@rust PATH`), with each
/// method's Rust name and its parameter and result types in the trait's variable 0.
pub fn rust_trait(full: Full) -> Option<RustTrait> {
    let t = registered_trait(full)?;
    let r = t.rust.as_ref()?;
    let methods = t.methods.iter().zip(&r.methods).map(|(b, name)| RustMethod { name: *name, params: b.sig.params.iter().chain(&b.sig.last).map(|p| p.ty.clone()).collect(), result: b.sig.result.clone() });
    Some(RustTrait { path: r.path, methods: methods.collect() })
}

fn role(t: &crate::types::traits::Trait) -> Option<Role> {
    Some(match t.core? {
        Core::Eq => Role::Eq,
        Core::Ord => Role::Ord,
        Core::Show => Role::Show,
    })
}

/// The role of the registered trait of full name `full`.
pub fn role_of(full: Full) -> Option<Role> {
    role(registered_trait(full)?)
}

/// The full name of the registered trait of the role `r`.
pub fn role_trait(r: Role) -> Option<Full> {
    crate::types::traits::registered().iter().find(|t| role(t) == Some(r)).map(|t| t.full_name())
}

/// The declaration of the `extern` method of an implementation of full name `full`.
pub fn extern_decl(full: Full) -> Option<&'static crate::types::Sig> {
    crate::types::traits::method_sig(full)
}

/// The `extern` methods of the implementations of the trait of full name `full` the sources
/// read: each one's full name and the type of its first parameter, the implementation's head
/// in its letters; only those of its method at place `m`.
pub fn extern_methods(full: Full, m: usize) -> Vec<(Full, Ty)> {
    let Some(t) = registered_trait(full) else { return Vec::new() };
    let Some(name) = t.methods.get(m).map(|b| b.name) else { return Vec::new() };
    let of = |s: &crate::types::Sig| s.name.rsplit_once(").").is_some_and(|(_, n)| name == n);
    crate::types::traits::extern_methods_of(&t.name).into_iter().filter(|s| of(s)).filter_map(|s| Some((s.full_name(), s.params.first().or(s.last.as_ref())?.ty.clone()))).collect()
}

/// The tags of `X?`, the `@postfix` alias, in order, each with whether it carries a value;
/// `None` where no installed source declares one.
pub fn opt_tags() -> Option<[(Sym, bool); 2]> {
    let p = crate::types::sums::postfix()?;
    let (v, e) = ((p.value, true), (p.empty, false));
    Some(match p.value_at {
        0 => [v, e],
        _ => [e, v],
    })
}

/// The parameters and result of the typed host function the `extern` method of an implementation
/// of full name `full` runs, where the process has one.
pub fn extern_sig(full: Full) -> Option<HostSig> {
    match crate::host::registry::installed().code(full)? {
        Impl::Native(f) => f.typed().map(host_sig),
        _ => None,
    }
}

fn host_sig(t: &crate::host::builtins::Typed) -> HostSig {
    HostSig {
        params: t.params.iter().enumerate().map(|(i, s)| HostParam { shape: s.clone(), borrowed: i < 32 && t.borrowed >> i & 1 != 0 }).collect(),
        result: t.result.clone(),
        fallible: t.fallible,
        takes_cx: t.takes_cx,
    }
}

/// What a call of the built-in `b` runs.
pub fn callee(b: &crate::host::builtins::Builtin) -> Callee {
    let kind = match &b.imp {
        Impl::Declared => ImplKind::Declared,
        Impl::Native(f) => ImplKind::Native { constrained: b.constrained, tail: f.choose().is_some() },
        _ => ImplKind::Native { constrained: b.constrained, tail: false },
    };
    let host = match b.typed() {
        Some(t) => Some(HostFn {
            path: crate::host::registry::installed().paths().of(&b.sig).unwrap_or_else(|| Sym::of(&crate::host::registry::plain_path(t.path))),
            sig: Some(host_sig(t)),
        }),
        None => crate::host::registry::installed().paths().of(&b.sig).map(|path| HostFn { path, sig: None }),
    };
    Callee(Arc::new(CalleeInfo { name: full_name(b), id: (b.id != usize::MAX).then_some(b.id), kind, host }))
}

/// The tag `b` makes a value of, where it is a tag's constructor.
fn tag_of_ctor(b: &BuiltinRef) -> Option<Sym> {
    let c = crate::types::sums::ctor_of(Full::new(b.module, b.name))?;
    (c == *b).then_some(b.name)
}

/// The type the check gives the node of `cell` where it is fed as it is: through a junction or
/// a conversion that is the type of what those give, not of the call.
fn plain_ty(cell: &Cell) -> Option<Ty> {
    cell.joint().is_none_or(|j| j.plain).then(|| cell.ty()).flatten()
}

/// Whether `t` holds a variable no signature names.
fn free(t: &Ty) -> bool {
    let mut any = false;
    t.map_vars(&mut |k| {
        any |= k >= FREE;
        Ty::Var(k)
    });
    any
}

fn local_of(a: &Atom) -> LocalId {
    match a {
        Atom::Local(l) => *l,
        _ => unreachable!("a closure is a local"),
    }
}

fn lit(l: &ast::Lit) -> Atom {
    match l {
        ast::Lit::Word(n, t, _) => Atom::Word(*n, t.clone()),
        ast::Lit::Float(x, t, _) => Atom::Float(*x, t.clone()),
        ast::Lit::Conv(i, ..) => Atom::Lit(*i as LitId),
    }
}

/// The type of the atom `a` in a function whose locals are `locals`, of a program whose literals
/// are `literals`.
fn atom_ty(a: &Atom, locals: &[Local], literals: &[ast::Literal]) -> Ty {
    match a {
        Atom::Word(_, t) | Atom::Float(_, t) => t.clone(),
        Atom::Lit(i) => literals.get(*i as usize).map_or(Ty::Nothing, |l| l.ty.clone()),
        Atom::Local(l) => locals.get(*l as usize).map_or(Ty::Nothing, |x| x.ty.clone()),
        Atom::Nothing => Ty::Nothing,
    }
}

/// The literals of the parse of `c`, as the program converts them.
fn literals(c: &Compiled) -> Vec<LitDef> {
    let callee_of = |f: crate::sym::Full| callee(&crate::host::builtins::builtin(f).expect("a literal's function is a built-in"));
    c.globals.literals.iter().map(|l| LitDef { text: l.text.clone(), callee: callee_of(l.callee), ty: l.ty.clone() }).collect()
}

/// The type a tag of the sum `whole` carries, a reference to the recursive sum made `whole`.
pub(super) fn unfold(t: &Ty, whole: &Ty) -> Ty {
    match whole {
        Ty::Rec(_) => t.walk(0, &mut |u, d| matches!(u, Ty::RecVar(k) if *k == d).then(|| whole.clone())),
        _ => t.clone(),
    }
}

/// Matches the type `p` of a signature against `a`, writing into `s` what its variables stand
/// for; a variable bound keeps its first type.
pub(super) fn match_ty(p: &Ty, a: &Ty, s: &mut [Option<Ty>]) {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| match_ty(p, a, s));
    }
    match (p, a) {
        (Ty::Var(k), _) if (*k as usize) < s.len() => {
            if s[*k as usize].is_none() && !matches!(a, Ty::Nothing) {
                s[*k as usize] = Some(a.clone());
            }
        }
        (Ty::Fn(p1, p2), Ty::Fn(a1, a2)) => {
            match_ty(p1, a1, s);
            match_ty(p2, a2, s);
        }
        (Ty::Returned(x), Ty::Returned(y)) => match_ty(x, y, s),
        (Ty::Returned(x), y) => match_ty(x, y, s),
        (x, Ty::Returned(y)) => match_ty(x, y, s),
        (Ty::Tuple(ps), Ty::Tuple(xs)) if ps.len() == xs.len() => ps.iter().zip(xs.iter()).for_each(|(p, x)| match_ty(p, x, s)),
        (Ty::Foreign(e, ps), Ty::Foreign(f, xs)) if e == f => ps.iter().zip(xs.iter()).for_each(|(p, x)| match_ty(p, x, s)),
        (Ty::Sum(ps) | Ty::Rec(ps), Ty::Sum(xs) | Ty::Rec(xs)) => {
            for ((pn, pt), (xn, xt)) in ps.tags.iter().zip(xs.tags.iter()) {
                if pn == xn
                    && let (Some(p), Some(x)) = (pt, xt)
                {
                    match_ty(p, x, s);
                }
            }
            if let (Some(ph), Some(xh)) = (&ps.hint.0, &xs.hint.0)
                && ph.0 == xh.0
            {
                ph.1.iter().zip(xh.1.iter()).for_each(|(p, x)| match_ty(p, x, s));
            }
        }
        _ => {}
    }
}

/// What `feed` does with the value a site fills: given the value before it, which the site's
/// arguments read.
type Fill<'f, S> = dyn FnMut(&mut S, Option<Atom>, Atom) -> R<Atom> + 'f;
