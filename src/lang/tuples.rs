//! Tuples in elaboration (`docs/lang/tuples.md`): `(a, b, ...)`; the form `(tuple.index i t)`,
//! whose position `i` is a number written out, the type of the position the check's; `(a, b) =
//! t`.

use super::ast::{Choice, Fun, Holds, On, Pipe, Slot, input_of, show_expr, show_tuple_input, stage, starts_with_value, value_ty};
use super::elab::{Elab, Items, Rhs, name_read, reading_of};
use super::syntax::{Node, Pipeline, Syn};
use super::types::Ty;
use super::vars::var_index;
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
    pub(crate) fn tuple_var(&self, n: &str) -> Option<Ty> {
        self.param(n).and_then(|i| self.params[i].ty.clone()).filter(|t| t.positions().is_some())
    }

    /// Whether `x` is a tuple by how it is written: a tuple written out, or a parameter of a
    /// tuple type.
    pub(crate) fn written_tuple(&self, x: &Syn) -> bool {
        match &x.node {
            Node::Tuple(_) => true,
            Node::Name(n) => self.tuple_var(n).is_some(),
            _ => false,
        }
    }

    /// Whether the name `n` written is the form `tuple.index`.
    pub(crate) fn is_tuple_index(&self, n: &str) -> bool {
        n.ends_with("index") && self.param(n).is_none() && super::names::resolve(n).as_deref() == Some("tuple.index")
    }

    /// Whether `x` is written `(tuple.index i t)` or `(tuple.index i)`.
    fn index_form(&self, x: &Syn) -> bool {
        x.head_stage().is_some_and(|st| st.items.len() >= 2 && st.items[0].name().is_some_and(|n| self.is_tuple_index(n)))
    }

    /// `(tuple.index i t)` where `x` is written so, and `(tuple.index i)`, which reads the
    /// tuple the step is given; `None` for anything else. Whether `t` gives a tuple, and of
    /// what type the position is, the check says.
    pub(crate) fn tuple_index(&mut self, x: &Syn) -> Result<Option<Pipe>, String> {
        self.tuple_index_after(x, None)
    }

    /// `tuple_index` of the step `x` after the step `before`, which errors name.
    pub(crate) fn tuple_index_after(&mut self, x: &Syn, before: Option<&Pipe>) -> Result<Option<Pipe>, String> {
        if !self.index_form(x) {
            return Ok(None);
        }
        let st = x.head_stage().unwrap();
        let tx = st.items.get(2);
        let shown = |e: &mut Self| -> Result<String, String> {
            Ok(match tx {
                Some(t) => format!(" {}", show_tuple_input(&e.tuple_subject(t)?)),
                None => String::new(),
            })
        };
        let i = match &st.items[1].node {
            Node::Num(i) => *i,
            _ => {
                let mut c = Items::of(x);
                let e = self.expr_next(&mut c)?;
                let t = shown(self)?;
                let (origin, ty) = match before.filter(|_| tx.is_none()) {
                    Some(b) => (format!("{} | ", stage(b)), value_ty(b).map_or_else(String::new, |ty| format!(" ({} is {ty})", stage(b)))),
                    None => (String::new(), String::new()),
                };
                return Err(format!("{origin}(tuple.index {}{t}): a position of a tuple is a number written out, as in (tuple.index 0{t}), since each position has its own type{ty}", show_expr(&e, 7)));
            }
        };
        if let Some(y) = st.items.get(3) {
            return Err(format!("expected ), found {}", self.tok(y.at)));
        }
        let t = match tx {
            Some(t) => self.tuple_subject(t)?,
            None => input_of(),
        };
        Ok(Some(Pipe::Index(Arc::new(t), usize::try_from(i).unwrap_or(usize::MAX))))
    }

    /// The value `x` a tuple is read from: a parameter or variable, a tuple written out, a
    /// call, or a step.
    pub(crate) fn tuple_subject(&mut self, x: &Syn) -> Result<Pipe, String> {
        match &x.node {
            Node::Name(n) if self.param(n).is_some() => {
                match self.tuple_var(n) {
                    Some(t) => self.use_param(n, t)?,
                    None => self.count_param(n),
                }
                Ok(name_read(n.to_string()))
            }
            Node::Name(n) if self.value_var(n) => Ok(name_read(n.to_string())),
            Node::Tuple(_) => Ok(self.tuple_literal(x, Wanted::Nothing)?.0),
            Node::Paren(_) if self.index_form(x) => Ok(self.tuple_index(x)?.expect("an index form")),
            _ => self.stage(x),
        }
    }

    /// A tuple written out or a parameter of a tuple type (`written_tuple`), and its type as
    /// written; `want` reads the positions of one written out.
    pub(crate) fn tuple_term(&mut self, x: &Syn, want: Wanted) -> Result<(Pipe, Ty), String> {
        match &x.node {
            Node::Name(n) if let Some(ty) = self.tuple_var(n) => {
                self.use_param(n, ty.clone())?;
                Ok((name_read(n.to_string()), ty))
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
        let ty = if ts.contains(&Ty::Any) { Ty::Tuple(ts.into()) } else { Ty::tuple(ts)? };
        Ok((Pipe::Tuple(ps.into()), ty))
    }

    /// A position of a tuple, one item, and how the run reads it (`any` where the check gives
    /// its type): a text, `(tuple.index i t)`, a tuple, a function variable or parameter alone
    /// (its function value). Where `want` is a function type, any other item is read as an
    /// argument of that type is (`elab::reading_of`); where it is the type the check gives a
    /// parameter of the group read together, in each of those readings (`ast::Choice`), which
    /// the check picks. Else it is a value, as the right side of an assignment reads it, a
    /// function written alone too, whatever it gives.
    fn position(&mut self, pl: &Pipeline, want: Wanted) -> Result<(Pipe, Ty), String> {
        let st = &pl.stages[0];
        let x = &st.items[0];
        let alone = st.items.len() == 1 && pl.stages.len() == 1;
        let out = match &x.node {
            Node::Assign(super::syntax::Lhs::Name(n), _) => return Err(format!("a position of a tuple is a value, not an assignment: {n} = ...")),
            Node::Tuple(_) => self.tuple_literal(x, want)?,
            _ if self.text_item(x) => (self.text_value(x)?, Ty::text()),
            _ if let Some(p) = self.tuple_index(x)? => (p, Ty::Any),
            Node::Name(n) if alone && self.tuple_var(n).is_some() => self.tuple_term(x, want)?,
            Node::Name(n) if alone && self.param(n).is_none() && self.fn_var(n).is_some() => {
                let f = self.fn_read(n.to_string());
                let Pipe::Var(Slot::Local(_, Holds::Fn(t))) = &f else { unreachable!("a function variable read") };
                let t = t.clone();
                (f, t)
            }
            Node::Name(n) if alone && self.param(n).is_some_and(|i| self.params[i].ty.as_ref().is_some_and(Ty::is_function)) => {
                let i = self.param(n).unwrap();
                self.count_param(n);
                (Pipe::Var(Slot::Param(i, n.to_string(), Default::default())), self.params[i].ty.clone().unwrap())
            }
            _ if let Wanted::Type(w) = want
                && w.is_function() =>
            {
                self.no_macro_value(x, &format!("a position of the tuple takes {w}"))?;
                let outer = self.input;
                let f = self.arg_read(x, outer, w, reading_of(w), &|| format!("a position of the tuple takes {w}"));
                self.input = outer;
                (f?, w.clone())
            }
            _ if matches!(want, Wanted::Open) && self.may_be_function(x) => {
                let (input, mut value) = (self.input, Ty::Any);
                let p = self.readings(On::Arg, 3, &mut |e: &mut Self, k| match k {
                    Choice::VALUE => {
                        let (p, t) = e.position_value(x, alone)?;
                        value = t;
                        Ok(p)
                    }
                    k => {
                        e.input = k == Choice::STEP;
                        let r = e.reading(x, &Ty::Var(0), k);
                        e.input = input;
                        r
                    }
                })?;
                (p, value)
            }
            _ => self.position_value(x, alone)?,
        };
        if pl.stages.len() > 1 {
            return Err(format!("a position of a tuple is one value or step: write a pipeline in parentheses, as in (({} | ...), 1)", stage(&out.0)));
        }
        if let Some(y) = st.items.get(1) {
            return Err(format!("expected , or ) in a tuple, found {}", self.tok(y.at)));
        }
        Ok(out)
    }

    /// Whether the item `x` may be read as a function where a type says so: anything but a
    /// text, a tuple, `(tuple.index i t)` and a name that names a parameter, a variable or
    /// nothing.
    fn may_be_function(&self, x: &Syn) -> bool {
        match &x.node {
            Node::Str(_) | Node::Tuple(_) => false,
            Node::Name(n) => self.param(n).is_none() && self.fn_var(n).is_none() && !self.value_var(n) && var_index(n).is_none() && !self.unknown(n),
            _ => !self.index_form(x),
        }
    }

    /// The position `x` read as a value, `alone` where it is all the position holds.
    fn position_value(&mut self, x: &Syn, alone: bool) -> Result<(Pipe, Ty), String> {
        Ok(match &x.node {
            Node::Name(n) if alone && self.list_value(n) => {
                self.use_param(n, super::elab::some_list())?;
                (name_read(n.to_string()), Ty::list(Ty::term()))
            }
            Node::Name(n) if alone && self.param(n).is_none() && self.unknown(n) && self.local_kind(n).is_none() => {
                self.list_name(n)?;
                (name_read(n.to_string()), Ty::list(Ty::term()))
            }
            Node::Name(n) if alone && self.param(n).is_some_and(|i| self.params[i].ty.is_none()) => {
                self.count_param(n);
                self.holes.push(n.to_string());
                (Pipe::Var(Slot::Param(self.param(n).unwrap(), n.to_string(), Default::default())), Ty::Any)
            }
            _ if self.rhs_number(x, true) => (self.expr(x)?, Ty::num()),
            _ => match self.rhs_step(x)? {
                Rhs::Value(e) => (e, Ty::num()),
                Rhs::List(p) => (p, Ty::Any),
            },
        })
    }

    /// `(a, b, ...) = t`: each name bound to its position of the tuple `t`, a value variable,
    /// or a function variable where a function type is written for it (`(h:term->num, k) =
    /// t`).
    pub(crate) fn unpack(&mut self, names: &[(&str, Option<String>)], rhs: &Syn) -> Result<Pipe, String> {
        for (i, (n, _)) in names.iter().enumerate() {
            if names[..i].iter().any(|(m, _)| m == n) {
                let before: Vec<&str> = names[..i].iter().map(|(m, _)| *m).collect();
                return Err(format!("{n} is written twice in ({}, {n}, ...) = ...", before.join(", ")));
            }
        }
        let lhs = format!("({})", names.iter().map(|(n, t)| t.as_ref().map_or_else(|| n.to_string(), |t| format!("{n}:{t}"))).collect::<Vec<_>>().join(", "));
        let e = match &rhs.node {
            Node::Name(_) | Node::Tuple(_) | Node::Paren(_) => self.tuple_subject(rhs)?,
            _ => return Err(format!("{lhs} = ... takes a tuple, as in {lhs} = (1, t), a variable that holds one or a call of a function that gives one; found {}", self.tok(rhs.at))),
        };
        let mut slots = Vec::new();
        for (i, (n, t)) in names.iter().enumerate() {
            let holds = match t {
                None => Holds::Value,
                Some(t) => match Ty::parse(t) {
                    Ok(ty) if ty.is_function() => Holds::Fn(ty),
                    _ => return Err(format!("{n}:{t} in {lhs} = ...: a name there takes a type where it holds a function value, as in (h:term->num, k) = ...")),
                },
            };
            let kind = if matches!(holds, Holds::Fn(_)) { "function" } else { "value" };
            if let Some(k) = self.local_kind(n).filter(|k| *k != kind) {
                return Err(format!("{n} is a {k} variable, so it cannot hold position {i} of {}", show_tuple_input(&e)));
            }
            if var_index(n).is_some() {
                return Err(format!("{n} is a global variable; {lhs} = ... binds local variables"));
            }
            self.local_name(n)?;
            match &holds {
                Holds::Value if !self.value_var(n) => self.values.push(n.to_string()),
                Holds::Fn(t) => self.fns.push((n.to_string(), t.clone())),
                _ => {}
            }
            slots.push(Slot::Local(n.to_string(), holds));
        }
        Ok(Pipe::Unpack(slots.into(), Arc::new(e)))
    }

    /// Gives the parameters written alone in positions of the tuple `e` of type `have` (`any`
    /// in `have`) the types `want` has there.
    pub(crate) fn fill_holes(&mut self, e: &Pipe, have: &Ty, want: &Ty) {
        match (have, want, e) {
            (Ty::Any, w, Pipe::Var(Slot::Param(_, n, _))) => {
                let _ = self.use_param(n, w.clone());
            }
            (Ty::Tuple(hs), Ty::Tuple(ws), Pipe::Tuple(ps)) if hs.len() == ws.len() => ps.iter().zip(ws.iter()).for_each(|((q, h), w)| self.fill_holes(q, h, w)),
            _ => {}
        }
    }

    /// Whether the tuple or function value `p` gives reads the input of the step: one of the
    /// tuple's positions does, or the call that gives it takes the input.
    pub(crate) fn tuple_reads(&self, p: &Pipe) -> bool {
        match p {
            Pipe::Tuple(ps) => ps.iter().any(|(q, t)| match t {
                t if t.is_num() => self.input_ty(q).is_some(),
                Ty::List(_) => !starts_with_value(q),
                t if t.is_text() => matches!(q, Pipe::App(_, a) if a.is_empty()),
                Ty::Tuple(_) => self.tuple_reads(q),
                Ty::Any => match q {
                    Pipe::Index(..) => self.tuple_reads(q),
                    Pipe::Var(Slot::Param(..)) => false,
                    q => !starts_with_value(q),
                },
                _ => false,
            }),
            Pipe::Index(t, _) => self.tuple_reads(t),
            Pipe::Name(n) => n == super::ast::INPUT,
            Pipe::App(Fun::Def(c), args) => c.def.step() && args.len() <= c.def.params.len(),
            Pipe::Apply(a) => a.takes_input,
            Pipe::Seq(ps) => !ps.first().is_some_and(starts_with_value),
            _ => false,
        }
    }
}

/// The body `p` of a definition with the parameters written alone in positions of its tuples
/// (`holes`) read by the types `params` now have, as the run reads each position.
pub(crate) fn fill(p: &Pipe, params: &[super::infer::ParamUse]) -> Pipe {
    let all = |ps: &[Pipe]| ps.iter().map(|q| fill(q, params)).collect::<Vec<_>>();
    match p {
        Pipe::Tuple(ps) => Pipe::Tuple(
            ps.iter()
                .map(|(q, t)| match (t, q) {
                    (Ty::Any, Pipe::Var(Slot::Param(i, n, _))) => match params[*i].ty.clone().unwrap_or(Ty::Any) {
                        t @ Ty::Fn(..) => (q.clone(), t),
                        t if t.is_num_or_text() => (name_read(n.clone()), t),
                        t @ Ty::Tuple(_) => (name_read(n.clone()), t),
                        _ => (name_read(n.clone()), Ty::list(Ty::term())),
                    },
                    (t, q) => (fill(q, params), t.clone()),
                })
                .collect(),
        ),
        Pipe::Seq(ps) => Pipe::Seq(all(ps)),
        Pipe::App(f, args) => Pipe::App(f.clone(), super::ast::Args::with_cell(all(args), args.cell)),
        Pipe::Bind(x, q) => Pipe::Bind(x.clone(), Arc::new(fill(q, params))),
        Pipe::Index(q, i) => Pipe::Index(Arc::new(fill(q, params)), *i),
        Pipe::Unpack(x, q) => Pipe::Unpack(x.clone(), Arc::new(fill(q, params))),
        Pipe::FnValue(q) => Pipe::FnValue(Arc::new(fill(q, params))),
        Pipe::Apply(a) => Pipe::Apply(Arc::new(a.map(|q| Ok::<_, ()>(fill(q, params))).unwrap())),
        Pipe::Choice(c) => Pipe::Choice(Arc::new(super::ast::Choice { readings: c.readings.iter().map(|r| r.as_ref().map(|q| fill(q, params)).map_err(String::clone)).collect(), ..(**c).clone() })),
        Pipe::Lit(_) | Pipe::Name(_) | Pipe::Var(_) => p.clone(),
    }
}

