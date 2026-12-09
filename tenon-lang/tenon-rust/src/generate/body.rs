use rustc_hash::FxHashMap;
use std::fmt::Write;
use tenon_lang::Carrier;
use tenon_lang::ir::*;
use super::{R, Gen, Repr, Pass, CX_ARG};
use super::types::{params_of, sum_of, word};
use super::calls::{HostLast, short_name};
use super::closures::Env;
use super::uses::{Use, all_blocks, collect_uses, count_atoms, stmt_binds, walk_closures};

/// What the code of one function needs while it is written.
pub(super) struct Fc<'f> {
    pub(super) f: &'f FnDef,
    /// The number of the function, none for the top level.
    pub(super) me: Option<FnId>,
    /// The type of each literal of the program.
    lit_tys: Vec<Ty>,
    pub(super) repr: Vec<Repr>,
    pub(super) used_cx: bool,
    pub(super) closure_depth: u32,
    pub(super) declared: Declared,
    pub(super) inline_tail: FxHashMap<LocalId, &'f Closure>,
    /// The function values applied where they are made, written in place.
    pub(super) inline_apply: FxHashMap<LocalId, &'f Closure>,
    /// The scope guards opened in the body of the function since its loop started.
    pub(super) guards: Vec<String>,
    fresh: u32,
    pub(super) moves: Vec<LocalId>,
    pub(super) uses: FxHashMap<LocalId, u32>,
    /// Every closure of the function by the local it is bound to.
    pub(super) all: FxHashMap<LocalId, &'f Closure>,
    /// The code written so far in the run under way has bound a local variable, so a function
    /// argument written there is not bare (`IdRule::IfBare`).
    pub(super) bound_var: bool,
    /// `bound_var` where each closure of a step was made, by its address.
    pub(super) made_at: FxHashMap<usize, bool>,
    /// What the function of each frozen closure takes of the run, by the local it is bound to.
    pub(super) envs: FxHashMap<LocalId, Vec<Env>>,
    /// What the body of each closure reads and binds, found when first asked.
    pub(super) bodies: std::cell::OnceCell<walk::Closures>,
}

/// The locals declared in the Rust blocks open, innermost last.
pub(super) struct Declared {
    blocks: Vec<Vec<LocalId>>,
    /// The variables each block declares in one `let` at its start, by name and Rust type (`_`
    /// where the assignment gives it): debug information nests a scope per `let`, and a long run
    /// of them overflows the stack of the Rust compiler.
    heads: Vec<Vec<(String, String)>>,
    /// For each local, the blocks it is declared in, outermost first.
    at: Vec<Vec<usize>>,
}

impl Declared {
    fn new(locals: usize) -> Declared {
        Declared { blocks: vec![Vec::new()], heads: vec![Vec::new()], at: vec![Vec::new(); locals] }
    }

    pub(super) fn push(&mut self, ls: impl IntoIterator<Item = LocalId>) {
        self.blocks.push(Vec::new());
        self.heads.push(Vec::new());
        ls.into_iter().for_each(|l| self.insert(l));
    }

    pub(super) fn pop(&mut self) {
        self.heads.pop();
        let k = self.blocks.len() - 1;
        for l in self.blocks.pop().unwrap_or_default() {
            if self.at[l as usize].last() == Some(&k) {
                self.at[l as usize].pop();
            }
        }
    }

    /// Declares `l` in the innermost block.
    pub(super) fn insert(&mut self, l: LocalId) {
        let k = self.blocks.len() - 1;
        if self.at[l as usize].last() != Some(&k) {
            self.at[l as usize].push(k);
            self.blocks[k].push(l);
        }
    }

    /// Declares the variable `name` of Rust type `ty` at the start of the innermost block.
    pub(super) fn head(&mut self, name: String, ty: String) {
        self.heads.last_mut().unwrap().push((name, ty));
    }

    /// The `let` declaring the variables of the innermost block, which its code assigns.
    pub(super) fn take_head(&mut self) -> String {
        let hs = std::mem::take(self.heads.last_mut().unwrap());
        match &hs[..] {
            [] => String::new(),
            [(n, t)] => format!("let mut {n}: {t};\n"),
            _ => {
                let names: Vec<String> = hs.iter().map(|(n, _)| format!("mut {n}")).collect();
                let tys: Vec<&str> = hs.iter().map(|(_, t)| t.as_str()).collect();
                format!("let ({}): ({});\n", names.join(", "), tys.join(", "))
            }
        }
    }

    pub(super) fn any(&self, l: LocalId) -> bool {
        !self.at[l as usize].is_empty()
    }

    pub(super) fn in_last(&self, l: LocalId) -> bool {
        self.at[l as usize].last() == Some(&(self.blocks.len() - 1))
    }

    /// Takes `l` out of every block, giving those it was in.
    pub(super) fn hide(&mut self, l: LocalId) -> Vec<usize> {
        std::mem::take(&mut self.at[l as usize])
    }

    pub(super) fn unhide(&mut self, l: LocalId, ks: Vec<usize>) {
        let at = &mut self.at[l as usize];
        at.extend(ks);
        at.sort_unstable();
        at.dedup();
    }
}

impl<'f> Fc<'f> {
    pub(super) fn atom_ty(&self, a: &Atom) -> Ty {
        match a {
            Atom::Local(l) => self.f.local(*l).ty.clone(),
            Atom::Word(_, t) | Atom::Float(_, t) => t.clone(),
            Atom::Lit(i) => self.lit_tys[*i as usize].clone(),
            Atom::Nothing => Ty::Nothing,
        }
    }

    pub(super) fn new(g: &mut Gen, f: &'f FnDef) -> R<Fc<'f>> {
        let mut repr = vec![Repr::Plain; f.locals.len()];
        for (i, l) in f.locals.iter().enumerate() {
            repr[i] = match (&l.ty, l.shared) {
                (Ty::Fn(..), _) => Repr::FnVal,
                (t, true) if word(t) => Repr::Cell,
                (_, true) => Repr::RefCell,
                _ => Repr::Plain,
            };
        }
        for q in &f.params {
            repr[q.local as usize] = match g.pass_of(f, q) {
                Pass::Fn => Repr::FnRef,
                Pass::Ref => Repr::Borrowed,
                Pass::Value => Repr::Plain,
            };
        }
        let mut fc = Fc {
            f,
            me: None,
            lit_tys: g.p.literals.iter().map(|l| l.ty.clone()).collect(),
            repr,
            used_cx: false,
            closure_depth: 0,
            declared: Declared::new(f.locals.len()),
            inline_tail: FxHashMap::default(),
            inline_apply: FxHashMap::default(),
            guards: Vec::new(),
            fresh: 0,
            moves: Vec::new(),
            uses: FxHashMap::default(),
            all: FxHashMap::default(),
            bound_var: false,
            made_at: FxHashMap::default(),
            envs: FxHashMap::default(),
            bodies: std::cell::OnceCell::new(),
        };
        let mut lets = Vec::new();
        walk_closures(&f.body, &mut lets);
        fc.all = lets.into_iter().collect();
        fc.closures(&f.body);
        Ok(fc)
    }

    /// Decides how each closure of `b` is held: called by the code (`ByRef`), inlined where a
    /// `@tail` parameter takes it, or `Frozen` where a function takes it or a function value
    /// copies it.
    fn closures(&mut self, b: &'f Block) {
        if tenon_lang::rt::stack_low() {
            return tenon_lang::rt::on_new_stack(|| self.closures(b));
        }
        let mut uses: FxHashMap<LocalId, Vec<Use>> = FxHashMap::default();
        let mut inner: FxHashMap<LocalId, Vec<LocalId>> = FxHashMap::default();
        collect_uses(b, &mut uses, &mut inner);
        let mut lets: Vec<(LocalId, &'f Closure)> = Vec::new();
        walk_closures(b, &mut lets);
        for (l, c) in lets {
            if c.kind != ClosureKind::ByRef {
                continue;
            }
            let us = uses.get(&l).cloned().unwrap_or_default();
            if us.len() == 1 && us[0] == Use::Tail {
                self.inline_tail.insert(l, c);
                continue;
            }
            self.repr[l as usize] = match us.iter().all(|u| matches!(u, Use::Builtin | Use::Apply)) {
                true => Repr::ByRef,
                false => Repr::Frozen,
            };
        }
        // A closure a frozen one calls is frozen too: a function value copies what it reads.
        let mut changed = true;
        while changed {
            changed = false;
            for (c, ls) in &inner {
                if self.repr[*c as usize] != Repr::Frozen {
                    continue;
                }
                for l in ls {
                    if self.repr[*l as usize] == Repr::ByRef && self.all.get(l).is_some_and(|k| k.kind == ClosureKind::ByRef) {
                        self.repr[*l as usize] = Repr::Frozen;
                        changed = true;
                    }
                }
            }
        }
        let mut blocks = Vec::new();
        all_blocks(b, &mut blocks);
        for blk in blocks {
            for (i, st) in blk.stmts.iter().enumerate() {
                let StmtKind::Let(l, Rhs::Closure(c)) = &st.kind else { continue };
                if c.kind != ClosureKind::Copy || !uses.get(l).is_some_and(|u| u.len() == 1) {
                    continue;
                }
                for later in &blk.stmts[i + 1..] {
                    if let StmtKind::Let(_, Rhs::Apply(a)) = &later.kind
                        && a.f == Atom::Local(*l)
                    {
                        if a.args.len() + usize::from(a.last.is_some()) >= c.params.len() {
                            self.inline_apply.insert(*l, c);
                        }
                        break;
                    }
                    if c.captures.iter().any(|(o, _)| stmt_binds(later, *o)) {
                        break;
                    }
                }
            }
        }
    }

    pub(super) fn name(&self, l: LocalId) -> String {
        format!("l{l}")
    }

    pub(super) fn cx(&mut self) -> &'static str {
        if self.closure_depth == 0 {
            self.used_cx = true;
        }
        "cx"
    }

    pub(super) fn fresh(&mut self, base: &str) -> String {
        self.fresh += 1;
        format!("{base}{}", self.fresh)
    }

    fn is_declared(&self, l: LocalId) -> bool {
        self.declared.any(l)
    }

    // Atoms.

    /// The value of `a`, moved where this statement reads it for the last time and once.
    pub(super) fn read(&mut self, _g: &mut Gen, a: &Atom) -> R<String> {
        Ok(match a {
            Atom::Word(n, t) => match _g.rty(t)?.as_str() {
                "u64" => format!("{n}u64"),
                r => format!("<{r} as rt::Word>::from_word({n}u64)"),
            },
            Atom::Float(x, t) => match _g.rty(t)?.as_str() {
                "f64" => format!("{x:?}f64"),
                r => format!("<{r} as rt::Float>::from_float({x:?}f64)"),
            },
            Atom::Lit(i) => format!("lit{i}()"),
            Atom::Nothing => "()".into(),
            Atom::Local(l) => {
                let n = self.name(*l);
                let ty = &self.f.local(*l).ty;
                match self.repr[*l as usize] {
                    Repr::Plain if word(ty) || *ty == Ty::Nothing => n,
                    Repr::Plain if self.moves.contains(l) && self.uses.get(l).copied().unwrap_or(0) <= 1 => n,
                    Repr::Plain | Repr::Borrowed => format!("{n}.clone()"),
                    Repr::Cell => format!("{n}.get()"),
                    Repr::RefCell => format!("{n}.borrow().clone()"),
                    Repr::FnVal => format!("{n}.clone()"),
                    Repr::FnRef | Repr::Frozen | Repr::FnArg => format!("{n}.freeze()"),
                    Repr::ByRef => return Err(format!("the closure {n} read as a value")),
                }
            }
        })
    }

    /// A reference to the value of `a`.
    pub(super) fn refer(&mut self, g: &mut Gen, a: &Atom) -> R<String> {
        Ok(match a {
            Atom::Local(l) => {
                let n = self.name(*l);
                match self.repr[*l as usize] {
                    Repr::Plain | Repr::FnVal | Repr::Frozen | Repr::FnArg => format!("&{n}"),
                    Repr::Borrowed | Repr::FnRef => n,
                    Repr::Cell => format!("&{n}.get()"),
                    Repr::RefCell => format!("&{n}.borrow().clone()"),
                    Repr::ByRef => return Err(format!("the closure {n} read as a value")),
                }
            }
            a => format!("&{}", self.read(g, a)?),
        })
    }

    /// The call of the function `a` on `x`.
    pub(super) fn call_fn(&mut self, a: &Atom, x: &str) -> R<String> {
        let Atom::Local(l) = a else { return Err("a call of no function".into()) };
        let n = self.name(*l);
        let cx = self.cx();
        Ok(match self.repr[*l as usize] {
            Repr::ByRef => format!("{n}({cx}, {x})"),
            Repr::FnRef | Repr::Frozen | Repr::FnVal | Repr::FnArg => format!("{n}.call({cx}, {x})"),
            r => return Err(format!("a call of {n} held as {r:?}")),
        })
    }

    /// `a` as the argument of a function parameter, `&dyn rt::Func` where `erase` and its Rust
    /// type is made from the type parameters of the function written.
    pub(super) fn fn_arg(&mut self, g: &mut Gen, a: &Atom, erase: bool) -> R<String> {
        let Atom::Local(l) = a else { return Err("a function argument that is no local".into()) };
        let n = self.name(*l);
        Ok(match self.repr[*l as usize] {
            Repr::FnRef => n,
            Repr::FnVal => format!("&{n}"),
            Repr::Frozen | Repr::FnArg if erase => {
                let (pa, pr) = g.fn_parts(&self.f.local(*l).ty)?;
                format!("&{n} as &dyn rt::Func<{pa}, {pr}>")
            }
            Repr::Frozen | Repr::FnArg => format!("&{n}"),
            r => return Err(format!("the function argument {n} held as {r:?}")),
        })
    }

    /// Binds `l` to the value `v` in the current Rust scope: a `let` where it is new, else an
    /// assignment.
    pub(super) fn bind(&mut self, g: &mut Gen, l: LocalId, v: &str, out: &mut String) -> R<()> {
        if self.f.local(l).kind == LocalKind::Var {
            self.bound_var = true;
        }
        let n = self.name(l);
        let ty = self.f.local(l).ty.clone();
        if self.is_declared(l) {
            match self.repr[l as usize] {
                Repr::Cell => writeln!(out, "{n}.set({v});").unwrap(),
                Repr::RefCell => writeln!(out, "*{n}.borrow_mut() = {v};").unwrap(),
                _ => writeln!(out, "{n} = {v};").unwrap(),
            }
            return Ok(());
        }
        self.declared.insert(l);
        let rt = self.local_ty(g, l, &ty)?;
        match self.repr[l as usize] {
            Repr::Cell => {
                writeln!(out, "{n} = Cell::new({v});").unwrap();
                self.declared.head(n, format!("Cell<{rt}>"));
            }
            Repr::RefCell => {
                writeln!(out, "{n} = RefCell::new({v});").unwrap();
                self.declared.head(n, format!("RefCell<{rt}>"));
            }
            _ => {
                writeln!(out, "{n} = {v};").unwrap();
                self.declared.head(n, rt);
            }
        }
        Ok(())
    }

    fn local_ty(&mut self, g: &mut Gen, l: LocalId, ty: &Ty) -> R<String> {
        match self.repr[l as usize] {
            Repr::FnRef => {
                let (a, b) = g.fn_parts(ty)?;
                Ok(format!("&dyn rt::Func<{a}, {b}>"))
            }
            _ => g.rty(ty),
        }
    }

    // Blocks and statements.

    /// The statements of `b` and the expression of its value.
    pub(super) fn block_parts(&mut self, g: &mut Gen, b: &'f Block) -> R<(String, String)> {
        if tenon_lang::rt::stack_low() {
            return tenon_lang::rt::on_new_stack(|| self.block_parts(g, b));
        }
        let mut out = String::new();
        for s in &b.stmts {
            self.stmt(g, s, &mut out)?;
        }
        self.moves.clear();
        self.uses.clear();
        if let Atom::Local(l) = b.ret
            && self.repr[l as usize] == Repr::Plain
            && self.declared.in_last(l)
        {
            self.moves.push(l);
        }
        let ret = self.read(g, &b.ret)?;
        Ok((g.piece(out), ret))
    }

    /// `b` as a Rust block expression, its locals its own.
    fn block_expr(&mut self, g: &mut Gen, b: &'f Block) -> R<String> {
        self.declared.push([]);
        let r = self.block_parts(g, b);
        let head = self.declared.take_head();
        self.declared.pop();
        let (stmts, ret) = r?;
        Ok(format!("{{\n{head}{stmts}{ret}\n}}"))
    }

    fn stmt(&mut self, g: &mut Gen, s: &'f Stmt, out: &mut String) -> R<()> {
        if tenon_lang::rt::stack_low() {
            return tenon_lang::rt::on_new_stack(|| self.stmt(g, s, out));
        }
        self.moves = s.moves.clone();
        self.uses.clear();
        count_atoms(s, &mut self.uses);
        match &s.kind {
            StmtKind::Let(l, r) => {
                if self.inline_tail.contains_key(l) || self.inline_apply.contains_key(l) {
                    return Ok(());
                }
                if let Rhs::Scope(b) = r {
                    let guard = self.fresh("scope");
                    writeln!(out, "{guard} = rt::scope::Scope::open();").unwrap();
                    self.declared.head(guard.clone(), "_".into());
                    self.guards.push(guard.clone());
                    for st in &b.stmts {
                        self.stmt(g, st, out)?;
                    }
                    self.moves.clear();
                    self.uses.clear();
                    let v = self.read(g, &b.ret)?;
                    let tmp = self.fresh("v");
                    writeln!(out, "{tmp} = {v};\ndrop({guard});").unwrap();
                    self.declared.head(tmp.clone(), "_".into());
                    self.guards.pop();
                    return self.bind(g, *l, &tmp, out);
                }
                if let Rhs::Closure(c) = r
                    && c.kind == ClosureKind::ByRef
                {
                    let e = self.by_ref(g, *l, c, out)?;
                    let n = self.name(*l);
                    self.declared.insert(*l);
                    writeln!(out, "{n} = {e};").unwrap();
                    self.declared.head(n, "_".into());
                    return Ok(());
                }
                let ty = self.f.local(*l).ty.clone();
                let e = self.rhs(g, r, &ty)?;
                self.bind(g, *l, &e, out)
            }
            StmtKind::Do(Rhs::Define(gl, b)) => {
                let v = self.block_expr(g, b)?;
                let t = &g.p.globals[*gl as usize].ty;
                match matches!(t.carrier(), Some(Carrier::Word | Carrier::Float | Carrier::Str)) {
                    true => writeln!(out, "set_g{gl}(match &settings.g{gl} {{\nSome(v) => v.clone(),\nNone => {v}\n}});").unwrap(),
                    false => writeln!(out, "set_g{gl}({v});").unwrap(),
                }
                Ok(())
            }
            StmtKind::Do(r) => {
                let e = self.rhs(g, r, &Ty::Nothing)?;
                writeln!(out, "let _ = {e};").unwrap();
                Ok(())
            }
            StmtKind::SetGlobal(gl, a) => {
                let v = self.read(g, a)?;
                writeln!(out, "set_g{gl}({v});").unwrap();
                Ok(())
            }
            StmtKind::Unpack(ls, a) => {
                let v = self.read(g, a)?;
                let tmp = self.fresh("t");
                writeln!(out, "{tmp} = {v};").unwrap();
                self.declared.head(tmp.clone(), "_".into());
                for (k, l) in ls.iter().enumerate() {
                    if let Some(l) = l {
                        self.bind(g, *l, &format!("{tmp}.{k}"), out)?;
                    }
                }
                Ok(())
            }
        }
    }

    /// The expression of `r`, a value of type `ty`.
    fn rhs(&mut self, g: &mut Gen, r: &'f Rhs, ty: &Ty) -> R<String> {
        Ok(match r {
            Rhs::Atom(a) => match a {
                Atom::Local(l) if matches!(self.f.local(*l).ty, Ty::Fn(..)) => match self.repr[*l as usize] {
                    Repr::FnVal => format!("{}.clone()", self.name(*l)),
                    _ => format!("{}.freeze()", self.name(*l)),
                },
                a => self.read(g, a)?,
            },
            Rhs::Global(i) => format!("g{i}()"),
            Rhs::Call(c) => self.call(g, c)?,
            Rhs::Builtin(b) => self.builtin(g, b, ty)?,
            Rhs::Same(a, b) => {
                let a = self.refer(g, a)?;
                let b = self.refer(g, b)?;
                format!("(rt::Same::same({a}, {b}) as u64)")
            }
            Rhs::Method(m) => self.method(g, m, ty)?,
            Rhs::Case(c) => self.case(g, c)?,
            Rhs::Tag(t) => {
                let tt = ty.clone();
                match tt.opt_of() {
                    Some(_) => match &t.value {
                        Some(v) => format!("Some({})", self.read(g, v)?),
                        None => "None".into(),
                    },
                    None => {
                        let name = g.rty(&tt)?;
                        let s = sum_of(&tt).ok_or("a tag of no sum")?;
                        let k = s.tags.iter().position(|(n, _)| **n == *t.name).ok_or("a tag the sum lacks")?;
                        match &t.value {
                            Some(v) => format!("{name}::V{k}(rt::Carried::new({}))", self.read(g, v)?),
                            None => format!("{name}::V{k}"),
                        }
                    }
                }
            }
            Rhs::Tuple(xs) => {
                let mut s = String::from("(");
                for x in xs {
                    s += &self.read(g, x)?;
                    s += ", ";
                }
                s + ")"
            }
            Rhs::Closure(c) => self.copy_closure(g, c, ty)?,
            Rhs::Apply(a) => self.apply(g, a, ty)?,
            Rhs::Freeze(a) => match a {
                Atom::Local(l) if self.repr[*l as usize] == Repr::FnVal => format!("{}.clone()", self.name(*l)),
                Atom::Local(l) => format!("{}.freeze()", self.name(*l)),
                _ => return Err("a freeze of no local".into()),
            },
            Rhs::Then(a, c) => {
                let f = match a {
                    Atom::Local(l) if self.repr[*l as usize] == Repr::FnVal => format!("{}.clone()", self.name(*l)),
                    Atom::Local(l) => format!("{}.freeze()", self.name(*l)),
                    _ => return Err("a conversion of no function".into()),
                };
                let (pa, _) = g.fn_parts(&self.f.local(local(a)?).ty)?;
                let (_, pr) = g.fn_parts(ty)?;
                self.closure_depth += 1;
                let rin = params_of(&self.f.local(local(a)?).ty).1.clone();
                let conv = self.conv_expr(g, c, "r", &rin, params_of(ty).1);
                self.closure_depth -= 1;
                let conv = conv?;
                format!("{{ let f = {f}; rt::FnVal::new(f.name(), f.id(), move |cx: &Cx, x: {pa}| -> Result<{pr}, Error> {{ let r = f.call(cx, x)?; Ok({conv}) }}) }}")
            }
            Rhs::Convert(c, a) => {
                let v = self.read(g, a)?;
                let tmp = self.fresh("c");
                let e = self.conv_expr(g, c, &tmp, &self.atom_ty(a), ty)?;
                format!("{{ let {tmp} = {v}; {e} }}")
            }
            Rhs::Scope(_) => return Err("a scope outside a binding".into()),
            Rhs::Define(..) => return Err("a definition inside an expression".into()),
        })
    }

    /// The conversion `c` of the value the Rust expression `v` gives, a value of `in_ty`, to a
    /// value of `out`.
    pub(super) fn conv_expr(&mut self, g: &mut Gen, c: &Conv, v: &str, in_ty: &Ty, out: &Ty) -> R<String> {
        match c {
            Conv::Fn { f, .. } => {
                let h = g.p.function(*f);
                let short = short_name(&h.name);
                let mut args = Vec::new();
                for q in &h.params {
                    args.push(match g.pass_of(h, q) {
                        Pass::Ref => format!("&{v}"),
                        Pass::Value => v.to_string(),
                        Pass::Fn => return Err("a conversion of a function".into()),
                    });
                }
                if h.input.is_some() {
                    args.push(v.to_string());
                }
                let cx = self.cx();
                Ok(format!("rt::deeper({cx}, {short:?}, || f{f}({CX_ARG}{f}{CX_ARG}{}))?", args.join(", ")))
            }
            Conv::Builtin { callee, .. } if callee.host.is_none() => {
                let tag = callee.name.name();
                match out.opt_of() {
                    Some(_) if tag == "some" => Ok(format!("Some({v})")),
                    _ => {
                        let name = g.rty(out)?;
                        let s = sum_of(out).ok_or_else(|| format!("the built-in {} without a Rust function", callee.name))?;
                        let k = s.tags.iter().position(|(n, c)| **n == *tag && c.is_some()).ok_or_else(|| format!("the built-in {} without a Rust function", callee.name))?;
                        Ok(format!("{name}::V{k}(rt::Carried::new({v}))"))
                    }
                }
            }
            Conv::Builtin { callee, .. } => {
                let b = BuiltinCall { callee: callee.clone(), types: Vec::new(), dicts: Vec::new(), args: Vec::new(), last: None, tail: false };
                self.host_call(g, &b, &[], Some(HostLast::Expr(v.to_string(), in_ty.clone())), out)
            }
        }
    }
}

pub(super) fn local(a: &Atom) -> R<LocalId> {
    match a {
        Atom::Local(l) => Ok(*l),
        _ => Err("an atom that is no local".into()),
    }
}
