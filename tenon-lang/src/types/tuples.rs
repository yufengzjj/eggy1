//! Tuples in elaboration (`tenon-lang/docs/tuples.md`): `(a, b, ...)` and `(a, b) = t`.

use crate::sema::ast::{Choice, Fun, Holds, On, Pipe, Slot, show_tuple_taken, stage, starts_with_value};
use crate::sema::elab::{ELEM, Elab, name_read, reading_of, some_value};
use crate::sym::Sym;
use crate::parse::syntax::{Node, Pipeline, Syn};
use crate::types::Ty;
use crate::interp::vars::var_index;
use std::sync::Arc;

/// What the positions of a tuple written out are read by: no type, the tuple type a
/// parameter takes, or the type the check gives a parameter of the group read together, whose
/// head leaves it open.
#[derive(Clone, Copy)]
pub(crate) enum Wanted<'t> {
    Nothing,
    Type(&'t Ty),
    Open,
}

impl<'a> Elab<'a> {
    /// The tuple type written for the parameter `n`.
    pub(crate) fn tuple_var(&self, n: Sym) -> Option<Ty> {
        self.param(n).and_then(|i| self.params[i].ty.clone()).filter(|t| t.positions().is_some())
    }

    /// Whether `x` is a tuple by how it is written: a tuple written out, or a parameter of a
    /// tuple type.
    pub(crate) fn written_tuple(&self, x: &Syn) -> bool {
        match &x.node {
            Node::Tuple(_) => true,
            Node::Name(n) => self.tuple_var(*n).is_some(),
            _ => false,
        }
    }

    /// The value `x` a tuple is read from: a parameter or variable, a tuple written out, a
    /// call, or a step.
    pub(crate) fn tuple_subject(&mut self, x: &Syn) -> Result<Pipe, String> {
        match &x.node {
            Node::Name(n) if self.param(*n).is_some() => {
                match self.tuple_var(*n) {
                    Some(t) => self.use_param(*n, t)?,
                    None => self.count_param(*n),
                }
                Ok(name_read(*n))
            }
            Node::Name(n) if self.value_var(*n) => Ok(name_read(*n)),
            Node::Tuple(_) => Ok(self.tuple_literal(x, Wanted::Nothing)?.0),
            _ => self.stage(x),
        }
    }

    /// A tuple written out or a parameter of a tuple type (`written_tuple`), and its type as
    /// written; `want` reads the positions of one written out.
    pub(crate) fn tuple_term(&mut self, x: &Syn, want: Wanted) -> Result<(Pipe, Ty), String> {
        match &x.node {
            Node::Name(n) if let Some(ty) = self.tuple_var(*n) => {
                self.use_param(*n, ty.clone())?;
                Ok((name_read(*n), ty))
            }
            _ => self.tuple_literal(x, want),
        }
    }

    /// `(a, b, ...)`: each position read as `position` reads it, by what `want` says of it.
    pub(crate) fn tuple_literal(&mut self, x: &Syn, want: Wanted) -> Result<(Pipe, Ty), String> {
        let positions = x.tuple().expect("a tuple");
        let mut ps = Vec::new();
        for pl in positions {
            let at = match want {
                Wanted::Type(t) => t.positions().and_then(|ts| ts.get(ps.len())).map_or(Wanted::Nothing, Wanted::Type),
                w => w,
            };
            ps.push(self.inside(|e| e.position(pl, at))?);
        }
        let ts: Vec<Ty> = ps.iter().map(|(_, t)| t.clone()).collect();
        Ok((Pipe::Tuple(ps.into(), Default::default()), Ty::tuple(ts)?))
    }

    /// A position of a tuple, one item, and how the run reads it (`some_value` where the check
    /// gives its type): a text, a tuple, a function variable or parameter
    /// alone (its function value). Where `want` is a function type, any other item is read as an
    /// argument of that type is (`elab::reading_of`); where it is the type the check gives a
    /// parameter of the group read together, in each of those readings (`ast::Choice`), which
    /// the check picks. Else it is a value, as the right side of an assignment reads it, a
    /// function written alone too, whatever it gives.
    fn position(&mut self, pl: &Pipeline, want: Wanted) -> Result<(Pipe, Ty), String> {
        let st = &pl.stages[0];
        let x = &st.items[0];
        let alone = st.items.len() == 1 && pl.stages.len() == 1;
        let out = match &x.node {
            Node::Assign(crate::parse::syntax::Lhs::Name(n), _) => return Err(format!("a position of a tuple is a value, not an assignment: {n} = ...")),
            Node::Tuple(_) => self.tuple_literal(x, want)?,
            Node::Name(n) if alone && self.tuple_var(*n).is_some() => self.tuple_term(x, want)?,
            Node::Name(n) if alone && self.param(*n).is_none() && self.fn_var(*n).is_some() => {
                let f = self.fn_read(*n);
                let Pipe::Var(Slot::Local(_, Holds::Fn(t, _))) = &f else { unreachable!("a function variable read") };
                let t = t.clone();
                (f, t)
            }
            Node::Name(n) if alone && self.param(*n).is_some_and(|i| self.params[i].ty.as_ref().is_some_and(Ty::is_function)) => {
                let i = self.param(*n).unwrap();
                self.count_param(*n);
                (Pipe::Var(Slot::Param(i, (*n).into(), Default::default())), self.params[i].ty.clone().unwrap())
            }
            _ if let Wanted::Type(w) = want
                && w.is_function() =>
            {
                self.no_macro_value(x, || format!("a position of the tuple takes {w}"))?;
                let outer = self.has_previous;
                let f = self.arg_read(x, outer, w, reading_of(w), &|| format!("a position of the tuple takes {w}"));
                self.has_previous = outer;
                (f?, w.clone())
            }
            _ if matches!(want, Wanted::Open) && self.may_be_function(x) => {
                let (has_previous, mut value) = (self.has_previous, some_value());
                let p = self.readings(On::Arg, 3, &mut |e: &mut Self, k| match k {
                    Choice::VALUE => {
                        let (p, t) = e.position_value(x, alone)?;
                        value = t;
                        Ok(p)
                    }
                    k => {
                        e.has_previous = k == Choice::STEP;
                        let r = e.reading(x, &Ty::Var(0), k);
                        e.has_previous = has_previous;
                        r
                    }
                })?;
                (p, value)
            }
            _ => self.position_value(x, alone)?,
        };
        if pl.stages.len() > 1 {
            return Err(format!("a position of a tuple is one value or step: write a pipeline in parentheses, as in (({} |> ...), 1)", stage(&out.0)));
        }
        if let Some(y) = st.items.get(1) {
            return Err(format!("expected , or ) in a tuple, found {}", self.tok(y.at)));
        }
        Ok(out)
    }

    /// Whether the item `x` may be read as a function where a type says so: anything but a
    /// text, a tuple and a name that names a parameter, a variable or nothing.
    fn may_be_function(&self, x: &Syn) -> bool {
        match &x.node {
            Node::Str(_) | Node::Tuple(_) => false,
            Node::Name(n) => self.param(*n).is_none() && self.fn_var(*n).is_none() && !self.value_var(*n) && var_index(*n).is_none() && !self.unknown(*n),
            _ => true,
        }
    }

    /// The position `x` read as a value, `alone` where it is all the position holds.
    fn position_value(&mut self, x: &Syn, alone: bool) -> Result<(Pipe, Ty), String> {
        Ok(match &x.node {
            Node::Name(n) if alone && self.names_value(*n) => {
                let t = self.param(*n).and_then(|i| self.params[i].ty.clone()).unwrap_or_else(crate::sema::elab::some_value);
                self.use_param(*n, some_value())?;
                (name_read(*n), t)
            }
            Node::Name(n) if alone && self.param(*n).is_none() && self.unknown(*n) && self.local_kind(*n).is_none() => {
                self.known_local(*n)?;
                self.value_use(*n)?;
                (name_read(*n), some_value())
            }
            Node::Name(n) if alone && self.param(*n).is_some_and(|i| self.params[i].ty.is_none()) => {
                self.count_param(*n);
                self.holes.push(*n);
                (Pipe::Var(Slot::Param(self.param(*n).unwrap(), (*n).into(), Default::default())), some_value())
            }
            _ if self.value_step(x) => (self.expr(x)?, some_value()),
            _ => (self.rhs_step(x)?, some_value()),
        })
    }

    /// `(a, b, ...) = t`: each name bound to its position of the tuple `t`, a value variable,
    /// or a function variable where a function type is written for it (`(h:term->num, k) =
    /// t`).
    pub(crate) fn unpack(&mut self, names: &[(Sym, Option<crate::parse::syntax::TypeToks>)], rhs: &Syn) -> Result<Pipe, String> {
        for (i, (n, _)) in names.iter().enumerate() {
            if names[..i].iter().any(|(m, _)| m == n) {
                let before: Vec<&str> = names[..i].iter().map(|(m, _)| m.as_str()).collect();
                return Err(format!("{n} is written twice in ({}, {n}, ...) = ...", before.join(", ")));
            }
        }
        let lhs = || format!("({})", names.iter().map(|(n, t)| t.as_ref().map_or_else(|| n.to_string(), |t| format!("{n}:{}", t.text()))).collect::<Vec<_>>().join(", "));
        let e = match &rhs.node {
            Node::Name(_) | Node::Tuple(_) | Node::Paren(_) => self.tuple_subject(rhs)?,
            _ => {
                let lhs = lhs();
                return Err(format!("{lhs} = ... takes a tuple, as in {lhs} = (1, t), a variable that holds one or a call of a function that gives one; found {}", self.tok(rhs.at)));
            }
        };
        let mut slots = Vec::new();
        for (i, (n, t)) in names.iter().enumerate() {
            let holds = match t {
                None => Holds::Value,
                Some(t) => match Ty::read(t) {
                    Ok(ty) if ty.is_function() => Holds::Fn(ty, Default::default()),
                    _ => return Err(format!("{n}:{} in {} = ...: a name there takes a type where it holds a function value, as in (h:num->num, k) = ...", t.text(), lhs())),
                },
            };
            let kind = if matches!(holds, Holds::Fn(..)) { "function" } else { "value" };
            if let Some(k) = self.local_kind(*n).filter(|k| *k != kind) {
                return Err(format!("{n} is a {k} variable, so it cannot hold position {i} of {}", show_tuple_taken(&e)));
            }
            if var_index(*n).is_some() {
                return Err(format!("{n} is a global variable; {} = ... binds local variables", lhs()));
            }
            self.local_name(*n)?;
            match &holds {
                Holds::Value if !self.value_var(*n) => self.values.push(*n),
                Holds::Fn(t, _) => self.fns.push((*n, t.clone())),
                _ => {}
            }
            slots.push(Slot::Local((*n).into(), holds));
        }
        Ok(Pipe::Unpack(slots.into(), e.into()))
    }

    /// Gives the parameters written alone in positions of the tuple `e` of type `have`
    /// (`some_value` in `have`) the types `want` has there.
    pub(crate) fn fill_holes(&mut self, e: &Pipe, have: &Ty, want: &Ty) {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.fill_holes(e, have, want));
        }
        match (have, want, e) {
            (Ty::Var(ELEM), w, Pipe::Var(Slot::Param(_, n, _))) => {
                let _ = self.use_param(n.base, w.clone());
            }
            (Ty::Tuple(hs), Ty::Tuple(ws), Pipe::Tuple(ps, _)) if hs.len() == ws.len() => ps.iter().zip(ws.iter()).for_each(|((q, h), w)| self.fill_holes(q, h, w)),
            _ => {}
        }
    }

    /// Whether the tuple or function value `p` gives reads the previous step's output: one of
    /// the tuple's positions does, or the call that gives it takes that output.
    /// Whether `p` gives its value without reading the previous step's output.
    fn gives_value(&self, p: &Pipe) -> bool {
        match p {
            Pipe::Tuple(..) => !self.tuple_reads(p),
            p => starts_with_value(p),
        }
    }

    pub(crate) fn tuple_reads(&self, p: &Pipe) -> bool {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.tuple_reads(p));
        }
        match p {
            Pipe::Tuple(ps, _) => ps.iter().any(|(q, t)| match t {
                Ty::Var(ELEM) => match q {
                    Pipe::Tuple(..) => self.tuple_reads(q),
                    Pipe::Var(Slot::Param(..)) => false,
                    q if crate::sema::ast::written_value(q) => self.previous_ty(q).is_some(),
                    q => !starts_with_value(q),
                },
                t if t.is_value() => !starts_with_value(q),
                Ty::Tuple(_) => self.tuple_reads(q),
                _ => false,
            }),
            Pipe::Name(n) => *n == crate::sema::ast::given(),
            Pipe::App(Fun::Def(c), args) => c.def.step() && args.len() <= c.def.params.len(),
            Pipe::Apply(a) => a.takes_previous,
            // Bindings of values pass on the previous step's output to the step after them.
            Pipe::Seq(ps) => match ps.iter().find(|q| !matches!(q, Pipe::Bind(_, r, _) | Pipe::Unpack(_, r) if self.gives_value(r))) {
                Some(q @ Pipe::Tuple(..)) => self.tuple_reads(q),
                Some(q) => !starts_with_value(q),
                None => false,
            },
            _ => false,
        }
    }
}

/// The body `p` of a definition with the parameters written alone in positions of its tuples
/// (`holes`) read by the types `params` now have, as the run reads each position.
pub(crate) fn fill(p: &Pipe, params: &[crate::sema::infer::ParamUse]) -> Pipe {
    fill_in(p, params, &mut Default::default())
}

/// `fill`, `done` the shared nodes filled (`Pipe::shared`), each holding its node: each is filled
/// once and its copy shared alike.
fn fill_in(p: &Pipe, params: &[crate::sema::infer::ParamUse], done: &mut crate::hash::FastMap<usize, (Pipe, Pipe)>) -> Pipe {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| fill_in(p, params, done));
    }
    let Some(k) = p.shared() else { return fill_node(p, params, done) };
    if let Some((_, q)) = done.get(&k) {
        return q.clone();
    }
    let q = fill_node(p, params, done);
    done.insert(k, (p.clone(), q.clone()));
    q
}

fn fill_node(p: &Pipe, params: &[crate::sema::infer::ParamUse], done: &mut crate::hash::FastMap<usize, (Pipe, Pipe)>) -> Pipe {
    let mut all = |ps: &[Pipe]| ps.iter().map(|q| fill_in(q, params, done)).collect::<Vec<_>>();
    match p {
        Pipe::Tuple(ps, cell) => Pipe::Tuple(
            ps.with_value(ps.iter()
                .map(|(q, t)| match (t, q) {
                    (Ty::Var(ELEM), Pipe::Var(Slot::Param(i, n, _))) => match params[*i].ty.clone().unwrap_or_else(some_value) {
                        t @ Ty::Fn(..) => (q.clone(), t),
                        t => (name_read(n.base), t),
                    },
                    (t, q) => (fill_in(q, params, done), t.clone()),
                })
                .collect::<Vec<_>>()),
            cell.clone(),
        ),
        Pipe::Seq(ps) => Pipe::Seq(ps.with_value(all(ps))),
        Pipe::App(f, args) => Pipe::App(f.clone(), args.with_list(all(args))),
        Pipe::Bind(x, q, c) => Pipe::Bind(x.clone(), q.with_value(fill_in(q, params, done)), c.clone()),
        Pipe::Unpack(x, q) => Pipe::Unpack(x.clone(), q.with_value(fill_in(q, params, done))),
        Pipe::FnValue(q) => Pipe::FnValue(Arc::new(fill_in(q, params, done))),
        Pipe::Apply(a) => Pipe::Apply(Arc::new(a.map(|q| Ok::<_, ()>(fill_in(q, params, done))).unwrap())),
        Pipe::Choice(c) => {
            let readings = c.readings.iter().map(|r| r.as_ref().map(|q| fill_in(q, params, done)).map_err(String::clone)).collect();
            Pipe::Choice(Arc::new(Choice { readings, on: c.on, picked: c.picked.clone() }))
        }
        Pipe::Lit(_) | Pipe::Name(_) | Pipe::Var(_) => p.clone(),
    }
}

