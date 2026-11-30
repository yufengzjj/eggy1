//! Tuples in elaboration (`docs/lang/tuples.md`): `(a, b, ...)`; the form `(tuple.index i t)`,
//! whose position `i` is a number written out, the type of the position the check's; `(a, b) =
//! t`; and a step that gives a tuple followed by one that takes it.

use super::ast::{Fun, Holds, Pipe, Slot, input_of, show_expr, show_tuple_input, stage, starts_with_value, value_ty};
use super::defs::def_sig;
use super::elab::{Elab, Items, Rhs, name_read};
use super::syntax::{Node, Pipeline, Syn};
use super::types::Ty;
use super::vars::var_index;
use std::sync::Arc;

impl<'a> Elab<'a> {
    /// The tuple type written for the parameter `n`.
    pub(crate) fn tuple_var(&self, n: &str) -> Option<Ty> {
        self.param(n).and_then(|i| self.params[i].ty.clone()).filter(|t| t.positions().is_some())
    }

    /// Whether `n` is a function defined that gives a tuple.
    pub(crate) fn tuple_def(&self, n: &str) -> bool {
        self.param(n).is_none() && self.defs.get(n).and_then(|d| d.def.as_ref()).is_some_and(|d| d.gives().as_ref().is_some_and(|t| t.positions().is_some()))
    }

    /// Whether `n` is a built-in function that gives a tuple.
    fn tuple_builtin(&self, n: &str) -> bool {
        self.param(n).is_none() && !self.defs.contains_key(n) && super::builtins::get(n).is_some_and(|s| s.result.positions().is_some())
    }

    /// Whether the name `n` alone gives a tuple by its written type: a parameter of a tuple
    /// type, or a function without parameters that gives one and is applied here.
    pub(crate) fn tuple_term_name(&self, n: &str) -> bool {
        self.tuple_var(n).is_some() || self.tuple_def(n) && self.defs[n].params.is_empty() && (self.input || self.defs[n].def.as_ref().is_some_and(|d| !d.step()))
    }

    /// Whether `x` gives a tuple by what it is written of: a tuple, a name that gives one, or
    /// a call of a function that gives one.
    pub(crate) fn tuple_term_known(&self, x: &Syn) -> bool {
        match &x.node {
            Node::Name(n) => self.tuple_term_name(n),
            Node::Tuple(_) => true,
            Node::Paren(_) => x.head_name().is_some_and(|n| self.tuple_def(n) || self.tuple_builtin(n)),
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
                return Err(format!("(tuple.index {}{t}): a position of a tuple is a number written out, as in (tuple.index 0{t}), since each position has its own type", show_expr(&e, 7)));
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
            Node::Tuple(_) => Ok(self.tuple_literal(x, None)?.0),
            Node::Paren(_) if self.index_form(x) => Ok(self.tuple_index(x)?.expect("an index form")),
            _ => self.stage(x),
        }
    }

    /// A term that gives a tuple by what it is written of, and the tuple's type as written.
    pub(crate) fn tuple_term(&mut self, x: &Syn) -> Result<(Pipe, Ty), String> {
        self.tuple_term_for(x, None)
    }

    /// `tuple_term` where a tuple of type `want` is taken, which a tuple written out reads its
    /// positions by.
    fn tuple_term_for(&mut self, x: &Syn, want: Option<&Ty>) -> Result<(Pipe, Ty), String> {
        let not_tuple = |e: &Self| format!("expected a tuple, as in (1, t), a variable that holds one or a call of a function that gives one; found {}", e.tok(x.at));
        match &x.node {
            Node::Name(n) if let Some(ty) = self.tuple_var(n) => {
                self.use_param(n, ty.clone())?;
                Ok((name_read(n.to_string()), ty))
            }
            Node::Name(n) if self.tuple_term_name(n) => {
                self.used.push(n.to_string());
                let p = self.defs[*n].pipe.with_fresh_cell();
                let ty = value_ty(&p).unwrap_or(Ty::Any);
                Ok((p, ty))
            }
            Node::Tuple(_) => self.tuple_literal(x, want),
            Node::Paren(_) if x.head_name().is_some_and(|n| self.tuple_builtin(n)) => {
                let p = self.stage(x)?;
                let ty = value_ty(&p).unwrap_or(Ty::Any);
                Ok((p, ty))
            }
            Node::Paren(_) if x.head_name().is_some_and(|n| self.tuple_def(n)) => {
                let n = x.head_name().unwrap().to_string();
                let mut c = Items::of(x);
                let p = self.def_call_in(&n, &mut c)?;
                let ty = value_ty(&p).unwrap_or(Ty::Any);
                Ok((p, ty))
            }
            Node::Paren(_) => {
                let p = self.stage(x)?;
                let ty = value_ty(&p).unwrap_or(Ty::Any);
                Ok((p, ty))
            }
            _ => Err(not_tuple(self)),
        }
    }

    /// `(a, b, ...)`: each position read as `position` reads it, where a tuple of type `want`
    /// is taken by the type of that position.
    pub(crate) fn tuple_literal(&mut self, x: &Syn, want: Option<&Ty>) -> Result<(Pipe, Ty), String> {
        let positions = x.tuple().expect("a tuple");
        let mut ps = Vec::new();
        for pl in positions {
            let at = want.and_then(Ty::positions).and_then(|ts| ts.get(ps.len()));
            ps.push(self.inside(|e| e.position(pl, at))?);
        }
        let ts: Vec<Ty> = ps.iter().map(|(_, t)| t.clone()).collect();
        let ty = if ts.contains(&Ty::Any) { Ty::Tuple(ts.into()) } else { Ty::tuple(ts)? };
        Ok((Pipe::Tuple(ps.into()), ty))
    }

    /// A position of a tuple and how the run reads it, `want` where the tuple is taken by a
    /// parameter of a tuple type: a text, a tuple, `(index i t)`, a function written alone, a
    /// function variable or parameter, a value, an expression, or else one step (a pipeline in
    /// parentheses), as the right side of an assignment reads it. A function written alone
    /// that lacks at most its input is applied to the previous step's output where `want` is no function
    /// type and the step has an input, else it is the function value. `any` marks a position
    /// the check gives the type of.
    fn position(&mut self, pl: &Pipeline, want: Option<&Ty>) -> Result<(Pipe, Ty), String> {
        let st = &pl.stages[0];
        let x = &st.items[0];
        let alone = st.items.len() == 1 && pl.stages.len() == 1;
        let out = match &x.node {
            Node::Assign(super::syntax::Lhs::Name(n), _) => return Err(format!("a position of a tuple is a value, not an assignment: {n} = ...")),
            Node::Name(n) if alone && let Some(s) = self.bare_fn(n) => match want.filter(|w| w.is_function()) {
                None if self.input || s.last.is_none() => match s.result {
                    Ty::Num => (self.expr(x)?, Ty::Num),
                    Ty::Text => (self.text_value(x)?, Ty::Text),
                    _ => (self.stage(x)?, Ty::list(Ty::term())),
                },
                w => {
                    let ty = w.cloned().unwrap_or_else(|| {
                        let input = s.last.as_ref().map_or_else(|| Ty::list(Ty::term()), |i| i.ty.clone());
                        Ty::func(input, s.result.clone())
                    });
                    let outer = std::mem::replace(&mut self.input, true);
                    let f = self.fn_rhs("a position", &ty, x);
                    self.input = outer;
                    (f?, ty)
                }
            },
            _ if self.text_item(x) => (self.text_value(x)?, Ty::Text),
            _ if let Some(p) = self.tuple_index(x)? => (p, Ty::Any),
            _ if self.tuple_term_known(x) => self.tuple_term_for(x, want.filter(|w| w.positions().is_some()))?,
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
            _ if self.rhs_number(x, true) => (self.expr(x)?, Ty::Num),
            _ => match self.rhs_step(x)? {
                Rhs::Value(e) => (e, Ty::Num),
                Rhs::List(p) => match value_ty(&p).filter(|t| t.positions().is_some()) {
                    Some(t) => (p, t),
                    None => (p, Ty::list(Ty::term())),
                },
            },
        };
        if pl.stages.len() > 1 {
            return Err(format!("a position of a tuple is one value or step: write a pipeline in parentheses, as in (({} | ...), 1)", stage(&out.0)));
        }
        if let Some(y) = st.items.get(1) {
            return Err(format!("expected , or ) in a tuple, found {}", self.tok(y.at)));
        }
        Ok(out)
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

    /// The argument for the parameter of type `want` (a tuple) of a call; `whose` names it.
    pub(crate) fn tuple_arg(&mut self, c: &mut Items, want: &Ty, whose: &dyn Fn() -> String) -> Result<Pipe, String> {
        let Some(x) = c.peek() else { return Err(format!("{}; found {}", whose(), self.tok(c.tok()))) };
        if let Node::Name(n) = &x.node
            && self.param(n).is_some_and(|i| self.params[i].ty.is_none())
        {
            c.next();
            self.use_param(n, want.clone())?;
            return Ok(name_read(n.to_string()));
        }
        match &x.node {
            _ if self.tuple_term_known(x) => {
                c.next();
                let (e, ty) = self.tuple_term_for(x, Some(want))?;
                self.fill_holes(&e, &ty, want);
                Ok(e)
            }
            Node::Name(_) | Node::Paren(_) => {
                c.next();
                self.tuple_subject(x)
            }
            _ => Err(format!("{}; found {}", whose(), self.tok(x.at))),
        }
    }

    /// Whether the step `x` after `|` takes the tuple the step before gives: `(index i)`, or a
    /// function defined whose last parameter takes a tuple.
    pub(crate) fn tuple_taking(&self, x: &Syn) -> bool {
        if let Some(st) = x.head_stage()
            && st.items.len() == 2
            && st.items[0].name().is_some_and(|n| self.is_tuple_index(n))
        {
            return true;
        }
        let n = match &x.node {
            Node::Name(n) => *n,
            Node::Paren(_) => x.head_name().unwrap_or(""),
            _ => return false,
        };
        self.param(n).is_none() && self.defs.get(n).and_then(|d| d.def.as_ref()).is_some_and(|d| d.params.last().is_some_and(|p| p.ty.positions().is_some()))
    }

    /// The step `x` after `| ` that takes the tuple of type `ty` the step `origin` gives,
    /// without the tuple, which the run puts in: `(index i)`, which takes its position `i`, or a
    /// call of a function whose last parameter takes that tuple; and the type it gives, `any`
    /// for a position, whose type the check gives.
    pub(crate) fn tuple_taker(&mut self, origin: &Pipe, ty: &Ty, x: &Syn) -> Result<(Pipe, Ty), String> {
        let shown = stage(origin);
        if let Some(st) = x.head_stage()
            && st.items.len() == 2
            && st.items[0].name().is_some_and(|n| self.is_tuple_index(n))
        {
            let Node::Num(i) = st.items[1].node else {
                let mut c = Items::of(x);
                let e = self.expr_next(&mut c)?;
                return Err(format!("{shown} | (tuple.index {}): a position of a tuple is a number written out, as in (tuple.index 0), since each position has its own type ({shown} is {ty})", show_expr(&e, 7)));
            };
            return Ok((Pipe::Index(Arc::new(input_of()), usize::try_from(i).unwrap_or(usize::MAX)), Ty::Any));
        }
        let (open, n) = match &x.node {
            Node::Name(n) => (false, n.to_string()),
            Node::Paren(_) => (true, x.head_name().unwrap_or("").to_string()),
            _ => (false, String::new()),
        };
        let takes = self.param(&n).is_none().then(|| self.defs.get(&n)).flatten().and_then(|d| d.def.clone()).filter(|d| d.params.last().is_some_and(|p| p.ty.positions().is_some()));
        let Some(d) = takes else { return Err(format!("{shown} gives {ty}; {}", self.takes(x))) };
        let last = d.params.last().unwrap();
        self.fill_holes(origin, ty, &last.ty);
        let rest = def_sig(&n, &d.params[..d.params.len() - 1]);
        let args = match open {
            true => {
                let mut c = Items::of(x);
                self.open_args = Some(true);
                let a = match rest.params.is_empty() {
                    true => Vec::new(),
                    false => self.inside(|e| e.args(&rest, &mut c))?,
                };
                self.open_args = None;
                self.close(&c)?;
                a
            }
            false => Vec::new(),
        };
        if args.iter().any(|a| matches!(a, super::elab::Arg::Hole)) {
            let outer = std::mem::replace(&mut self.input, true);
            let p = self.partial(&n, &super::defs::sig_of(&d), args, false);
            self.input = outer;
            let p = p?;
            let gives = self.stage_ty(&p);
            return Ok((p, gives));
        }
        self.used.push(n.clone());
        let gives = match (d.gives(), &d.value) {
            (Some(t), _) => t.clone(),
            (None, Some(_)) => Ty::Num,
            (None, None) => d.result().clone(),
        };
        Ok((self.call_of(&n, args, None)?, gives))
    }

    /// Gives the parameters written alone in positions of the tuple `e` of type `have` (`any`
    /// in `have`) the types `want` has there.
    fn fill_holes(&mut self, e: &Pipe, have: &Ty, want: &Ty) {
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
                Ty::Num => self.input_ty(q).is_some(),
                Ty::List(_) => !starts_with_value(q),
                Ty::Text => matches!(q, Pipe::App(_, a) if a.is_empty()),
                Ty::Tuple(_) => self.tuple_reads(q),
                _ => matches!(q, Pipe::Index(..)) && self.tuple_reads(q),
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
                        t @ (Ty::Num | Ty::Text | Ty::Fn(..)) => (q.clone(), t),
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
        Pipe::Num(_) | Pipe::Name(_) | Pipe::Text(_) | Pipe::Var(_) => p.clone(),
    }
}

