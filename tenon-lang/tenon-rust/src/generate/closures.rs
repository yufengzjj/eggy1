use rustc_hash::FxHashSet;
use std::fmt::Write;
use tenon_lang::ir::*;
use super::{R, Gen, Repr};
use super::types::{params_of, sum_of, word};
use super::body::{Fc, local};

impl<'f> Fc<'f> {
    pub(super) fn bodies(&self) -> &walk::Closures {
        self.bodies.get_or_init(|| walk::Closures::of(self.f))
    }

    /// The number the function argument or value `a` holds tells itself apart by in memo keys
    /// (`Step::id`), as a Rust expression of `Option<u64>`.
    pub(super) fn id_of(&self, a: &Atom) -> R<String> {
        let Atom::Local(l) = a else { return Ok("None".into()) };
        match self.repr[*l as usize] {
            Repr::FnRef | Repr::FnVal | Repr::Frozen | Repr::FnArg => Ok(format!("{}.id()", self.name(*l))),
            _ => match self.all.get(l) {
                Some(c) => self.rule_id(c),
                None => Err(format!("the number of {} held as {:?}", self.name(*l), self.repr[*l as usize])),
            },
        }
    }

    /// `bound_var` where the closure of a step `c` was made.
    fn bound_at(&self, c: &Closure) -> bool {
        self.made_at.get(&(std::ptr::from_ref(c) as usize)).copied().unwrap_or(self.bound_var)
    }

    /// The number of the closure `c` made here (`IdRule`).
    pub(super) fn rule_id(&self, c: &Closure) -> R<String> {
        Ok(match c.id {
            IdRule::None => "None".into(),
            IdRule::Fixed(n) => format!("Some({n})"),
            IdRule::IfBare(n) => match c.kind {
                ClosureKind::ByRef if !self.bound_at(c) => format!("Some({n})"),
                ClosureKind::Copy if c.captures.is_empty() => format!("Some({n})"),
                _ => "None".into(),
            },
            IdRule::Same(x) => self.id_of(&Atom::Local(x))?,
        })
    }

    pub(super) fn case(&mut self, g: &mut Gen, c: &'f Case) -> R<String> {
        let t = self.atom_ty(&c.on);
        let moved = matches!(&c.on, Atom::Local(l) if self.moves.contains(l) && self.repr[*l as usize] == Repr::Plain);
        let on = match moved {
            true => self.read(g, &c.on)?,
            false => self.refer(g, &c.on)?,
        };
        let opt = t.opt_of().is_some();
        let s = sum_of(&t).ok_or("case on no sum")?.clone();
        let name = if opt { String::new() } else { g.rty(&t)? };
        let mut arms = String::new();
        let before = self.bound_var;
        let mut after = before;
        for a in &c.arms {
            self.bound_var = before;
            let k = match &a.tag {
                Some(n) => Some(s.tags.iter().position(|(m, _)| *m == *n).ok_or("a tag the sum lacks")?),
                None => None,
            };
            let carries = k.is_some_and(|k| s.tags[k].1.is_some());
            let pat = |inner: &str| -> String {
                match (k, opt) {
                    (None, _) => "_".into(),
                    (Some(_), true) if carries => format!("Some({inner})"),
                    (Some(_), true) => "None".into(),
                    (Some(k), false) if carries => format!("{name}::V{k}({inner})"),
                    (Some(k), false) => format!("{name}::V{k}"),
                }
            };
            self.declared.push([]);
            let mut pre = String::new();
            let pattern = match (a.form, a.bind) {
                (Form::Carried, Some(l)) => {
                    let v = match (moved, opt) {
                        (true, true) => "p".to_string(),
                        (true, false) => "rt::Carried::into_inner(p)".to_string(),
                        (false, true) => "p.clone()".to_string(),
                        (false, false) => "(**p).clone()".to_string(),
                    };
                    self.bind(g, l, &v, &mut pre)?;
                    pat("p")
                }
                (Form::Whole, Some(l)) => {
                    let v = if moved { "w" } else { "w.clone()" };
                    self.bind(g, l, v, &mut pre)?;
                    format!("w @ {}", pat("_"))
                }
                _ => pat("_"),
            };
            let r = self.block_parts(g, &a.body);
            let head = self.declared.take_head();
            self.declared.pop();
            let (stmts, ret) = r?;
            writeln!(arms, "{pattern} => {{\n{head}{pre}{stmts}{ret}\n}}").unwrap();
            after |= self.bound_var;
        }
        self.bound_var = after;
        Ok(format!("match {on} {{\n{arms}#[allow(unreachable_patterns)]\n_ => unreachable!(\"a case without the branch\"),\n}}"))
    }

    // Closures and applications.

    /// A closure of a function argument: a Rust closure borrowing the locals of this run, with
    /// the maker of its function value where it is `Frozen`. A frozen one's body is written once,
    /// as the function `b{l}` put in `out`, which both call on the variables it reads.
    pub(super) fn by_ref(&mut self, g: &mut Gen, l: LocalId, c: &'f Closure, out: &mut String) -> R<String> {
        self.made_at.insert(std::ptr::from_ref(c) as usize, self.bound_var);
        let id = self.rule_id(c)?;
        let ty = self.f.local(l).ty.clone();
        let (pa, pr) = g.fn_parts(&ty)?;
        let params = self.closure_params(c);
        if self.repr[l as usize] != Repr::Frozen {
            let body = self.closure_body(g, c, &ty, "")?;
            return Ok(format!("|cx: &Cx, {params}: {pa}| -> Result<{pr}, Error> {body}"));
        }
        let env = self.env_of(g, c)?;
        let outer: Vec<Repr> = env.iter().map(|e| self.repr[e.l as usize]).collect();
        for e in &env {
            self.repr[e.l as usize] = e.inner();
        }
        let body = self.closure_body(g, c, &ty, "");
        for (e, r) in env.iter().zip(outer) {
            self.repr[e.l as usize] = r;
        }
        let body = body?;
        let generics: Vec<&str> = env.iter().filter_map(|e| e.bound.as_deref()).collect();
        let generics = match generics.is_empty() {
            true => String::new(),
            false => format!("<{}>", generics.join(", ")),
        };
        let decl: String = env.iter().map(|e| format!(", {}: {}", self.name(e.l), e.param)).collect();
        writeln!(out, "fn b{l}{generics}(cx: &Cx, {params}: {pa}{decl}) -> Result<{pr}, Error> {body}").unwrap();
        let args: String = env.iter().map(|e| format!(", {}", e.by_ref(&self.name(e.l)))).collect();
        let call = format!("|cx: &Cx, x: {pa}| -> Result<{pr}, Error> {{ b{l}(cx, x{args}) }}");
        let name = g.text(&c.name);
        let made = self.frozen_value(g, l, c, &env, &name, false)?;
        self.envs.insert(l, env);
        Ok(format!("rt::Frozen({name}, {id}, {call}, || {made})"))
    }

    /// The variables the body of the frozen closure `c` reads or binds of the run around it, as
    /// its function `b{l}` takes them.
    fn env_of(&self, g: &mut Gen, c: &Closure) -> R<Vec<Env>> {
        let mut ls = self.bodies().reads(c).to_vec();
        let free = ls.len();
        ls.extend_from_slice(self.bodies().binds(c));
        let mut seen: FxHashSet<LocalId> = c.params.iter().copied().chain(c.handed).collect();
        let mut env = Vec::new();
        for (k, l) in ls.into_iter().enumerate() {
            if !self.declared.any(l) || !seen.insert(l) {
                continue;
            }
            let n = self.name(l);
            let ty = &self.f.local(l).ty;
            let r = self.repr[l as usize];
            let kind = match (ty, r) {
                (Ty::Fn(..), Repr::FnRef) => EnvKind::Generic,
                (Ty::Fn(..), Repr::FnVal) => EnvKind::FnVal,
                (Ty::Fn(..), Repr::Frozen | Repr::FnArg) => EnvKind::Dyn,
                (Ty::Fn(..), r) => return Err(format!("a frozen closure reading {n} held as {r:?}")),
                (_, Repr::Cell) => EnvKind::Cell,
                (_, Repr::RefCell) => EnvKind::RefCell,
                (_, r) if k >= free => return Err(format!("a frozen closure binding {n} held as {r:?}")),
                (t, _) if word(t) || *t == Ty::Nothing => EnvKind::Word,
                _ => EnvKind::Ref,
            };
            let (param, bound) = match kind {
                EnvKind::Generic | EnvKind::FnVal | EnvKind::Dyn => {
                    let (a, b) = g.fn_parts(ty)?;
                    match kind {
                        EnvKind::Generic => (format!("&G{l}"), Some(format!("G{l}: rt::Func<{a}, {b}> + ?Sized"))),
                        EnvKind::FnVal => (format!("&rt::FnVal<{a}, {b}>"), None),
                        _ => (format!("&dyn rt::Func<{a}, {b}>"), None),
                    }
                }
                EnvKind::Cell => (format!("&Cell<{}>", g.rty(ty)?), None),
                EnvKind::RefCell => (format!("&RefCell<{}>", g.rty(ty)?), None),
                EnvKind::Word => (g.rty(ty)?, None),
                EnvKind::Ref => (format!("&{}", g.rty(ty)?), None),
            };
            env.push(Env { l, kind, outer: r, param, bound, fresh: k >= free });
        }
        Ok(env)
    }

    /// The function value of the frozen closure `c` bound to `l`, over copies of the variables
    /// `env` made now. `shared`: the variables it binds stay bound from one call to the next (an
    /// argument a self tail call gives, which runs in the round that made it); else each call
    /// starts from the copies.
    pub(super) fn frozen_value(&self, g: &mut Gen, l: LocalId, c: &Closure, env: &[Env], name: &str, shared: bool) -> R<String> {
        let id = self.rule_id(c)?;
        let (pa, pr) = g.fn_parts(&self.f.local(l).ty)?;
        let mut pre = String::new();
        let mut prelude = String::new();
        let mut args = String::new();
        for e in env {
            let n = self.name(e.l);
            let keep = shared && !e.fresh;
            match e.kind {
                EnvKind::Generic | EnvKind::Dyn => writeln!(pre, "let {n} = {n}.freeze();").unwrap(),
                EnvKind::Cell if keep => writeln!(pre, "let {n} = Rc::new(Cell::new({n}.get()));").unwrap(),
                EnvKind::RefCell if keep => writeln!(pre, "let {n} = Rc::new(RefCell::new({n}.borrow().clone()));").unwrap(),
                EnvKind::Cell => {
                    writeln!(pre, "let {n} = {n}.get();").unwrap();
                    writeln!(prelude, "let {n} = Cell::new({n});").unwrap();
                }
                EnvKind::RefCell => {
                    writeln!(pre, "let {n} = {n}.borrow().clone();").unwrap();
                    writeln!(prelude, "let {n} = RefCell::new({n}.clone());").unwrap();
                }
                _ => writeln!(pre, "let {n} = {n}.clone();").unwrap(),
            }
            match e.kind {
                EnvKind::Word => write!(args, ", {n}").unwrap(),
                _ => write!(args, ", &{n}").unwrap(),
            }
        }
        Ok(format!("{{\n{pre}rt::FnVal::new({name}, {id}, move |cx: &Cx, x: {pa}| -> Result<{pr}, Error> {{\n{prelude}b{l}(cx, x{args})\n}})\n}}"))
    }

    pub(super) fn closure_params(&self, c: &Closure) -> String {
        match c.params.len() {
            1 => self.name(c.params[0]),
            _ => format!("({})", c.params.iter().map(|p| format!("mut {}", self.name(*p))).collect::<Vec<_>>().join(", ")),
        }
    }

    /// The body of a closure as a Rust block giving `Result`, its result taking its conversion.
    fn closure_body(&mut self, g: &mut Gen, c: &'f Closure, out: &Ty, prelude: &str) -> R<String> {
        self.closure_depth += 1;
        self.declared.push(c.params.iter().copied().chain(c.handed).chain(c.captures.iter().map(|(_, i)| *i)));
        let guards = std::mem::take(&mut self.guards);
        let r = self.block_parts(g, &c.body);
        let conv = match (&c.out, &r) {
            (Some(conv), Ok((_, ret))) => Some(self.conv_expr(g, conv, &format!("{{ {ret} }}"), &self.atom_ty(&c.body.ret), params_of(out).1)),
            _ => None,
        };
        self.guards = guards;
        let head = self.declared.take_head();
        self.declared.pop();
        self.closure_depth -= 1;
        let (stmts, ret) = r?;
        let handed = match (c.handed.filter(|h| self.bodies().reads(c).contains(h)), c.params.last()) {
            (Some(h), Some(p)) => format!("let {} = {}.clone();\n", self.name(h), self.name(*p)),
            _ => String::new(),
        };
        let ret = match conv {
            Some(e) => e?,
            None => ret,
        };
        Ok(format!("{{\n{prelude}{handed}{head}{stmts}Ok({ret})\n}}"))
    }

    /// A function value: a closure over copies of what it reads.
    pub(super) fn copy_closure(&mut self, g: &mut Gen, c: &'f Closure, ty: &Ty) -> R<String> {
        let (pa, pr) = g.fn_parts(ty)?;
        let id = self.rule_id(c)?;
        let mut pre = String::new();
        let mut prelude = String::new();
        for (o, i) in &c.captures {
            let src = self.copy_of(*o)?;
            let n = self.name(*i);
            writeln!(pre, "let {n} = {src};").unwrap();
            let local = self.f.local(*i);
            self.repr[*i as usize] = match &local.ty {
                Ty::Fn(..) => Repr::FnVal,
                t if local.shared && word(t) => {
                    writeln!(prelude, "let {n} = Cell::new({n});").unwrap();
                    Repr::Cell
                }
                _ if local.shared => {
                    writeln!(prelude, "let {n} = RefCell::new({n}.clone());").unwrap();
                    Repr::RefCell
                }
                _ if self.bodies().binds(c).contains(i) => {
                    writeln!(prelude, "let mut {n} = {n}.clone();").unwrap();
                    Repr::Plain
                }
                _ => Repr::Plain,
            };
        }
        for p in c.params.iter().chain(&c.handed) {
            if !matches!(self.f.local(*p).ty, Ty::Fn(..)) {
                self.repr[*p as usize] = Repr::Plain;
            }
        }
        let params = self.closure_params(c);
        let bound = std::mem::replace(&mut self.bound_var, !c.captures.is_empty());
        let hidden = self.hide_own(c);
        let body = self.closure_body(g, c, ty, &prelude);
        self.unhide(hidden);
        self.bound_var = bound;
        let body = body?;
        let name = g.text(&c.name);
        Ok(format!("{{\n{pre}rt::FnVal::new({name}, {id}, move |cx: &Cx, {params}: {pa}| -> Result<{pr}, Error> {body})\n}}"))
    }

    pub(super) fn apply(&mut self, g: &mut Gen, a: &Apply, ty: &Ty) -> R<String> {
        let fl = local(&a.f)?;
        let ft = self.f.local(fl).ty.clone();
        let (ps, _) = params_of(&ft);
        let n = ps.len();
        let given = a.args.len() + usize::from(a.last.is_some());
        if let (Some(h), Some(l)) = (&a.handed, &a.last)
            && h != l
            && !self.inline_apply.contains_key(&fl)
            && self.reads_handed(fl)
        {
            return Err("an application handing its function another value than its last argument".into());
        }
        let inner = self.application(g, a, fl, &ft, n, given, ty)?;
        Ok(match &a.written {
            Some(w) => {
                let cx = self.cx();
                let w = g.text(w);
                format!("rt::deeper({cx}, {w}, || {inner})?")
            }
            None => format!("{inner}?"),
        })
    }

    /// The application `a` of the function `fl` of type `ft`, of `n` parameters and `given`
    /// arguments, as a Rust expression giving a `Result`: one call deeper where all are given.
    #[allow(clippy::too_many_arguments)]
    fn application(&mut self, g: &mut Gen, a: &Apply, fl: LocalId, ft: &Ty, n: usize, given: usize, ty: &Ty) -> R<String> {
        if let Some(c) = self.inline_apply.get(&fl).copied() {
            return self.applied(g, a, c, ft);
        }
        if given >= n {
            let mut xs = Vec::new();
            for x in a.args.iter().chain(&a.last) {
                xs.push(self.read(g, x)?);
            }
            let arg = match xs.len() {
                1 => xs.pop().unwrap(),
                _ => format!("({},)", xs.join(", ")),
            };
            let call = self.call_fn(&a.f, &arg)?;
            let cx = self.cx();
            let name = match self.repr[fl as usize] {
                Repr::ByRef => self.closure_name(g, fl),
                _ => format!("{}.name()", self.name(fl)),
            };
            return Ok(format!("rt::deeper({cx}, {name}, || {call})"));
        }
        let f = match self.repr[fl as usize] {
            Repr::FnVal => format!("{}.clone()", self.name(fl)),
            Repr::FnRef | Repr::Frozen | Repr::FnArg => format!("{}.freeze()", self.name(fl)),
            r => return Err(format!("a partial application of a function held as {r:?}")),
        };
        let mut pre = format!("let f = {f};\n");
        let mut slots: Vec<Option<String>> = vec![None; n];
        for (k, x) in a.args.iter().enumerate() {
            let v = self.read(g, x)?;
            writeln!(pre, "let a{k} = {v};").unwrap();
            slots[k] = Some(format!("a{k}.clone()"));
        }
        if let Some(x) = &a.last {
            let v = self.read(g, x)?;
            writeln!(pre, "let z = {v};").unwrap();
            slots[n - 1] = Some("z.clone()".into());
        }
        let left: Vec<usize> = (0..n).filter(|k| slots[*k].is_none()).collect();
        let (pa, pr) = g.fn_parts(ty)?;
        let pat = match left.len() {
            1 => format!("r{}", left[0]),
            _ => format!("({})", left.iter().map(|k| format!("r{k}")).collect::<Vec<_>>().join(", ")),
        };
        let all: Vec<String> = (0..n).map(|k| slots[k].clone().unwrap_or_else(|| format!("r{k}"))).collect();
        let arg = format!("({},)", all.join(", "));
        Ok(format!("Ok({{\n{pre}rt::FnVal::new(f.name(), None, move |cx: &Cx, {pat}: {pa}| -> Result<{pr}, Error> {{ f.call(cx, {arg}) }})\n}})"))
    }

    /// Whether the function value of `l` may read the value an application hands it: it is not
    /// a closure of this function whose body leaves that value unread.
    fn reads_handed(&self, l: LocalId) -> bool {
        match self.all.get(&l) {
            Some(c) => c.handed.is_some_and(|h| self.bodies().reads(c).contains(&h)),
            None => true,
        }
    }

    /// The function value `c` applied by `a` where it is made: its body in place, one call deeper.
    fn applied(&mut self, g: &mut Gen, a: &Apply, c: &'f Closure, ft: &Ty) -> R<String> {
        let mut pre = String::new();
        let given: Vec<&Atom> = a.args.iter().chain(&a.last).collect();
        let mut vals = Vec::new();
        for x in &given {
            vals.push(self.read(g, x)?);
        }
        let handed = match (c.handed, &a.handed) {
            (Some(_), Some(h)) => Some(self.read(g, h)?),
            _ => None,
        };
        for (o, i) in &c.captures {
            let src = self.copy_of(*o)?;
            let n = self.name(*i);
            let local = self.f.local(*i);
            self.repr[*i as usize] = match &local.ty {
                Ty::Fn(..) => Repr::FnVal,
                t if local.shared && word(t) => Repr::Cell,
                _ if local.shared => Repr::RefCell,
                _ => Repr::Plain,
            };
            match self.repr[*i as usize] {
                Repr::Cell => writeln!(pre, "let {n} = Cell::new({src});").unwrap(),
                Repr::RefCell => writeln!(pre, "let {n} = RefCell::new({src});").unwrap(),
                _ => writeln!(pre, "let mut {n} = {src};").unwrap(),
            }
        }
        for (p, v) in c.params.iter().zip(&vals) {
            writeln!(pre, "let mut {} = {v};", self.name(*p)).unwrap();
            if !matches!(self.f.local(*p).ty, Ty::Fn(..)) {
                self.repr[*p as usize] = Repr::Plain;
            }
        }
        if let Some(h) = c.handed.filter(|h| self.bodies().reads(c).contains(h)) {
            let v = match handed {
                Some(v) => v,
                None => format!("{}.clone()", self.name(*c.params.last().ok_or("a function value without parameters")?)),
            };
            writeln!(pre, "let {} = {v};", self.name(h)).unwrap();
        }
        let hidden = self.hide_own(c);
        self.declared.push(c.params.iter().copied().chain(c.handed).chain(c.captures.iter().map(|(_, i)| *i)));
        let guards = std::mem::take(&mut self.guards);
        let r = self.block_parts(g, &c.body);
        let conv = match (&c.out, &r) {
            (Some(conv), Ok((_, ret))) => Some(self.conv_expr(g, conv, &format!("{{ {ret} }}"), &self.atom_ty(&c.body.ret), params_of(ft).1)),
            _ => None,
        };
        self.guards = guards;
        let head = self.declared.take_head();
        self.declared.pop();
        self.unhide(hidden);
        let (stmts, ret) = r?;
        let ret = match conv {
            Some(e) => e?,
            None => ret,
        };
        let cx = self.cx();
        let name = g.text(&c.name);
        Ok(format!("rt::deeper({cx}, {name}, || {{\n{pre}{head}{stmts}Ok({ret})\n}})"))
    }

    /// Takes out of the declared locals those the body of the function value `c` binds before
    /// reading them: each call binds its own, never a variable of the run that made it.
    fn hide_own(&mut self, c: &Closure) -> Vec<(LocalId, Vec<usize>)> {
        let f = self.f;
        let bodies = self.bodies.get_or_init(|| walk::Closures::of(f));
        let free: FxHashSet<LocalId> = bodies.reads(c).iter().copied().collect();
        bodies.binds(c).iter().filter(|l| !free.contains(l)).map(|l| (*l, self.declared.hide(*l))).filter(|(_, ks)| !ks.is_empty()).collect()
    }

    fn unhide(&mut self, hidden: Vec<(LocalId, Vec<usize>)>) {
        for (l, ks) in hidden {
            self.declared.unhide(l, ks);
        }
    }

    /// A copy of the local `o` for a function value.
    fn copy_of(&self, o: LocalId) -> R<String> {
        let n = self.name(o);
        Ok(match self.repr[o as usize] {
            Repr::FnVal | Repr::Plain | Repr::Borrowed => format!("{n}.clone()"),
            Repr::FnRef | Repr::Frozen | Repr::FnArg => format!("{n}.freeze()"),
            Repr::Cell => format!("{n}.get()"),
            Repr::RefCell => format!("{n}.borrow().clone()"),
            Repr::ByRef => return Err("a function value copying a closure".into()),
        })
    }

    /// The Rust expression of what the closure at `l` is written as.
    fn closure_name(&self, g: &mut Gen, l: LocalId) -> String {
        match self.all.get(&l) {
            Some(c) => g.text(&c.name),
            None => format!("{:?}", "function value"),
        }
    }
}

/// A variable of the run that a frozen closure's function `b{l}` takes.
pub(super) struct Env {
    l: LocalId,
    kind: EnvKind,
    /// How the run holds it.
    outer: Repr,
    /// The Rust type of the parameter.
    param: String,
    /// The bound of its type parameter (`Generic`).
    bound: Option<String>,
    /// The body binds it before reading it, so a function value's calls start from a new one.
    fresh: bool,
}

/// How `b{l}` takes a variable: a function parameter of the run by a type parameter of its own,
/// a function value by reference, a closure of the run as `&dyn rt::Func`, a cell by reference, a
/// number by value, any other value by reference.
#[derive(Clone, Copy, PartialEq, Eq)]
enum EnvKind {
    Generic,
    FnVal,
    Dyn,
    Cell,
    RefCell,
    Word,
    Ref,
}

impl Env {
    fn inner(&self) -> Repr {
        match self.kind {
            EnvKind::Generic | EnvKind::FnVal | EnvKind::Dyn => Repr::FnRef,
            EnvKind::Cell => Repr::Cell,
            EnvKind::RefCell => Repr::RefCell,
            EnvKind::Word => Repr::Plain,
            EnvKind::Ref => Repr::Borrowed,
        }
    }

    /// The argument the closure gives for it, `n` its name.
    fn by_ref(&self, n: &str) -> String {
        match (self.kind, self.outer) {
            (EnvKind::Generic, _) | (EnvKind::Ref, Repr::Borrowed) => n.to_string(),
            (EnvKind::Word, Repr::Borrowed) => format!("{n}.clone()"),
            (EnvKind::Word, _) => n.to_string(),
            _ => format!("&{n}"),
        }
    }
}
