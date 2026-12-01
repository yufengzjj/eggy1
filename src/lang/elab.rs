//! Elaboration: the syntax tree (`syntax`) of a pipeline, a statement, an assignment or a
//! definition made into `ast::Pipe`. Names are resolved by what they name, and each position
//! is read by what it takes (`docs/lang/evaluation.md`): a number, a list, a tuple, a text or
//! a function value.

use super::ast::{Apply, Choice, Fun, Head, Holds, On, Pipe, Slot, gives_tuple, piped, show, show_expr, stage, starts_with_value, value_ty};
use super::builtins::{number_names, step_names};
use super::names::{get, step as resolve};
use super::defs::{Call, Defs, Named, def_sig, sig_of};
use super::infer::ParamUse;
use super::lexer::{NO_EXTERN, Tok, lex, show_tok};
use super::reader::NO_ASSIGN;
use super::run::{Gives, Top};
use super::syntax::{Lhs, Node, Pipeline, Stage, Syn};
use super::types::{Param, Rep, Sig, Ty};
use super::vars::{INF, var_index};
use std::sync::Arc;

const NO_IMPORT: &str = "(import \"PATH\") is a top-level item of a program, not a step";

/// An argument of a call, as its parameter's type reads it.
#[derive(Clone)]
pub(crate) enum Arg {
    Num(Pipe),
    Pipe(Pipe),
    Pipes(Vec<Pipe>),
    /// A parameter not written, which the function value of the call takes.
    Hole,
}

/// The stages of a pipeline: the items of the first one and the stages after it; none where
/// `first` is empty.
#[derive(Clone, Copy)]
pub(crate) struct Stages<'s> {
    first: &'s [Syn<'s>],
    rest: &'s [Stage<'s>],
}

impl<'s> Stages<'s> {
    pub(crate) fn of(p: &'s Pipeline<'s>) -> Stages<'s> {
        Stages { first: &p.stages[0].items, rest: &p.stages[1..] }
    }

    pub(crate) fn len(&self) -> usize {
        if self.first.is_empty() { 0 } else { 1 + self.rest.len() }
    }

    pub(crate) fn get(&self, i: usize) -> Option<&'s [Syn<'s>]> {
        match i {
            0 => Some(self.first).filter(|f| !f.is_empty()),
            i => self.rest.get(i - 1).map(|s| &s.items[..]),
        }
    }

    pub(crate) fn at(&self, i: usize) -> &'s [Syn<'s>] {
        self.get(i).expect("a stage")
    }

    /// The stages from the one at `i` on.
    pub(crate) fn from(&self, i: usize) -> Stages<'s> {
        match i {
            0 => *self,
            i if i > self.rest.len() => Stages { first: &[], rest: &[] },
            i => Stages { first: &self.rest[i - 1].items, rest: &self.rest[i..] },
        }
    }
}

/// The arguments of a call being read: the items after its name.
pub(crate) struct Items<'s> {
    items: &'s [Syn<'s>],
    k: usize,
    end: usize,
}

impl<'s> Items<'s> {
    /// The arguments of the call `x`, `(NAME ...)`.
    pub(crate) fn of(x: &'s Syn<'s>) -> Items<'s> {
        let s = x.head_stage().expect("a call in parentheses");
        Items { items: &s.items, k: 1, end: s.end }
    }

    pub(crate) fn peek(&self) -> Option<&'s Syn<'s>> {
        self.items.get(self.k)
    }

    pub(crate) fn next(&mut self) -> Option<&'s Syn<'s>> {
        let x = self.items.get(self.k);
        self.k += 1;
        x
    }

    pub(crate) fn at_close(&self) -> bool {
        self.k >= self.items.len()
    }

    /// Whether the next item is the last one before the `)`.
    pub(crate) fn before_close(&self) -> bool {
        self.k + 1 == self.items.len()
    }
}

/// The application of the built-in function `f` to the arguments read by its parameters:
/// for `if` without its second branch `id` there; `None` when no Rust code implements `f`.
pub(crate) fn construct(f: &str, args: Vec<Arg>) -> Option<Pipe> {
    let b = super::names::builtin(f).filter(|b| !matches!(b.imp, super::builtins::Impl::Missing))?;
    let mut out = Vec::with_capacity(args.len());
    for a in args {
        match a {
            Arg::Num(e) | Arg::Pipe(e) => out.push(e),
            Arg::Pipes(ps) => out.extend(ps),
            Arg::Hole => {}
        }
    }
    Some(match f {
        _ => Pipe::App(Fun::Builtin(b), out.into()),
    })
}

/// The variable that stands for an element type elaboration leaves to the check: a parameter
/// read as a list value is `[ELEM]`, a list of elements of a type its uses give.
pub(crate) const ELEM: u32 = u32::MAX;

/// A list of elements of a type the check gives (`ELEM`).
pub(crate) fn some_list() -> Ty {
    Ty::list(Ty::Var(ELEM))
}

/// The value variable `n` read: its value.
pub(crate) fn list(n: String) -> Pipe {
    Pipe::Var(Slot::Local(n, Holds::Value))
}

/// The name `n` written where a value is read: the global variable `n` where there is one,
/// else the value variable or parameter `n`.
pub(crate) fn name_read(n: String) -> Pipe {
    match var_index(&n) {
        Some(i) => Pipe::global(i),
        None => list(n),
    }
}

/// The global variable `n` where it holds a value other than a number.
fn value_global(n: &str) -> Option<usize> {
    var_index(n).filter(|i| !super::vars::holds_number(*i))
}

fn param_var(i: usize, n: String) -> Pipe {
    Pipe::Var(Slot::Param(i, n, super::ast::Cell::new()))
}

/// The operator `op` applied to its operands.
pub(crate) fn op(op: &str, args: Vec<Pipe>) -> Pipe {
    Pipe::app(op, args)
}

fn unimplemented(s: &Sig) -> String {
    format!("{s} is declared but nothing implements it")
}

/// The expression a name stands for: a variable, a function of the elements or `inf`.
fn name_expr(n: &str) -> Result<Pipe, String> {
    if let Some(s) = get(n).filter(|s| s.is_number() || s.gives_var() && s.last.is_some()) {
        return construct(n, Vec::new()).ok_or_else(|| unimplemented(s));
    }
    if let Some(i) = var_index(n) {
        Ok(Pipe::global(i))
    } else if n == "inf" {
        Ok(Pipe::Num(INF))
    } else if let Some(s) = get(n) {
        Err(format!("{n} gives a list, not a number: {s}; an expression reads variables and number functions"))
    } else {
        let vars = super::vars::var_names();
        Err(super::warn::unknown(format!("unknown name {n} in an expression"), n, number_names().chain(vars)))
    }
}


/// The right side of an assignment, by how it is read: an expression or a text, or a step.
pub(crate) enum Rhs {
    Value(Pipe),
    List(Pipe),
}

pub(crate) fn seq_of(mut stages: Vec<Pipe>) -> Pipe {
    if stages.len() == 1 { stages.pop().unwrap() } else { Pipe::Seq(stages) }
}

/// Whether the stage `p` gives a number or a text: a call of a function that gives one, or a
/// pipeline in parentheses that ends in one.
fn gives_value(p: &Pipe) -> bool {
    matches!(p, Pipe::Seq(_) | Pipe::App(Fun::Def(_), _)) && super::eval::step_kind(p) == super::eval::StepKind::Value && !gives_tuple(p)
}

/// The pipeline `p | e` that gives the number `e` gives, `p` a sequence written out: `p` and
/// its steps are one scope alike, and it shows the same.
pub(crate) fn number_seq(p: Pipe, e: Pipe) -> Pipe {
    let mut ps = match p {
        Pipe::Seq(ps) if ps.is_empty() => return e,
        Pipe::Seq(ps) if ps.len() > 1 => ps,
        p => vec![p],
    };
    ps.push(e);
    Pipe::Seq(ps)
}

/// The leftmost operand of the expression `x` and the token after it, where `x` applies an
/// operator.
fn leftmost<'s>(x: &'s Syn<'s>) -> Option<(&'s Syn<'s>, usize)> {
    fn first<'s>(x: &'s Syn<'s>) -> &'s Syn<'s> {
        match &x.node {
            Node::Op(_, a, _) => first(a),
            Node::And(es) | Node::Or(es) => first(&es[0]),
            _ => x,
        }
    }
    match &x.node {
        Node::Op(..) | Node::And(_) | Node::Or(_) => {
            let a = first(x);
            Some((a, a.end))
        }
        _ => None,
    }
}

pub(crate) struct Elab<'a> {
    pub(crate) toks: &'a [Tok],
    pub(crate) defs: &'a Defs,
    /// The names of `defs` expanded.
    pub(crate) used: Vec<String>,
    pub(crate) params: Vec<ParamUse>,
    /// The value variables bound so far in the text, which a name reads as its value; the
    /// check gives each its type.
    pub(crate) values: Vec<String>,
    /// The function variables bound so far in the text (`f:term->num = size`) and their types.
    pub(crate) fns: Vec<(String, Ty)>,
    /// The parameters without a type written alone in a position of a tuple, whose type the
    /// tuple's takes once the parameter's other uses give it.
    pub(crate) holes: Vec<String>,
    /// Reading a top-level statement, whose last step may give a text.
    pub(crate) text_tail: bool,
    /// The step read has an input: not at the top level of a program before a step gives a
    /// value. A function that gives a number written alone is applied to it only then.
    pub(crate) input: bool,
    /// Reading the top level of a statement, outside parentheses.
    pub(crate) top: bool,
    /// Reading the body of a function that runs on its own, which starts with no previous
    /// step's output.
    pub(crate) body: bool,
    /// The arguments of the call read next may leave parameters to the function value it
    /// gives (`Arg::Hole`); `Some(true)` also list parameters, which a `def` takes by value.
    pub(crate) open_args: Option<bool>,
    /// The `@inline` bodies `note_bound` walked, with the list variables each binds.
    bodies: Vec<(Arc<Pipe>, Vec<String>)>,
}

/// The local variables the top-level statements of a program bound so far, which the later
/// ones read.
#[derive(Clone, Default)]
pub(crate) struct TopNames {
    values: Vec<String>,
    /// The types of the value variables by the check of the statements before.
    pub(crate) types: Vec<(String, Ty)>,
    /// The type of the value the statements before give; `None` before one gives one.
    pub(crate) input: Option<Ty>,
    fns: Vec<(String, Ty)>,
    /// A statement gave a value, which the later ones take as their input.
    pub(crate) value: bool,
}

impl TopNames {
    /// Whether `n` is a value variable of the statements so far.
    pub(crate) fn has_value(&self, n: &str) -> bool {
        self.values.iter().any(|v| v == n)
    }
}

impl<'a> Elab<'a> {
    pub(crate) fn new(toks: &'a [Tok], defs: &'a Defs) -> Elab<'a> {
        Elab { toks, defs, used: Vec::new(), params: Vec::new(), values: Vec::new(), fns: Vec::new(), holes: Vec::new(), text_tail: false, input: true, top: false, body: false, open_args: None, bodies: Vec::new() }
    }

    pub(crate) fn tok(&self, i: usize) -> String {
        show_tok(self.toks.get(i))
    }

    /// The error for items left after a step: past the end of a top-level statement, or
    /// before the `)`.
    fn leftover(&self, at: usize) -> String {
        match self.top {
            true => format!("unexpected {} after the pipeline", self.tok(at)),
            false => format!("expected ), found {}", self.tok(at)),
        }
    }

    fn one_item(&self, s: &[Syn]) -> Result<(), String> {
        match s.get(1) {
            Some(x) => Err(self.leftover(x.at)),
            None => Ok(()),
        }
    }

    /// An error where items are left before the `)` of a call.
    pub(crate) fn close(&self, c: &Items) -> Result<(), String> {
        match c.peek() {
            Some(x) => Err(format!("expected ), found {}", self.tok(x.at))),
            None => Ok(()),
        }
    }

    /// `f` read inside parentheses.
    pub(crate) fn inside<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        let top = std::mem::replace(&mut self.top, false);
        let r = f(self);
        self.top = top;
        r
    }

    /// Whether `n` is a list value: a list parameter, a value variable bound before in the
    /// text that names nothing else, or a global variable that holds no number.
    pub(crate) fn list_value(&self, n: &str) -> bool {
        match self.param(n) {
            Some(i) => matches!(self.params[i].ty, Some(Ty::List(_) | Ty::Foreign(_) | Ty::Opt(_))),
            None => self.values.iter().any(|v| v == n) && !self.defs.contains_key(n) && !known_name(n) && resolve(n).is_none() || value_global(n).is_some(),
        }
    }

    /// Whether `n` is a value variable bound before in the text, or a global variable that
    /// holds no number.
    pub(crate) fn value_var(&self, n: &str) -> bool {
        self.values.iter().any(|v| v == n) || value_global(n).is_some()
    }

    fn input_name(&self, n: &str, loose: bool) -> bool {
        self.list_value(n) || self.param(n).is_some_and(|i| self.params[i].ty.is_none()) || loose && self.param(n).is_none() && self.unknown(n)
    }

    /// Whether `n` is a function put in place that takes only its input (`main`), which
    /// `list_input` reads as an explicit input.
    fn input_def(&self, n: &str) -> bool {
        self.param(n).is_none() && self.defs.get(n).is_some_and(|d| d.input.is_some() && d.params.is_empty())
    }

    /// An explicit input next in a call: a list value's name, a step in parentheses (run on
    /// the previous step's output unless it starts with a value), or with `loose` a name that names
    /// nothing else, read as a list variable (the checks find it unbound); `None` (nothing
    /// read) otherwise.
    fn list_input(&mut self, c: &mut Items) -> Result<Option<Pipe>, String> {
        self.list_input_of(c, true)
    }

    fn list_input_of(&mut self, c: &mut Items, loose: bool) -> Result<Option<Pipe>, String> {
        let Some(x) = c.peek() else { return Ok(None) };
        match &x.node {
            Node::Name(n) if self.input_def(n) => {
                c.k += 1;
                self.used.push(n.to_string());
                self.call_of(n, Vec::new(), None).map(Some)
            }
            Node::Name(n) if self.input_name(n, loose) => {
                c.k += 1;
                self.use_param(n, some_list())?;
                Ok(Some(name_read(n.to_string())))
            }
            Node::Paren(_) | Node::Tuple(_) => {
                c.k += 1;
                self.stage(x).map(Some)
            }
            _ => Ok(None),
        }
    }

    /// The last parameter, of type `ty`, written next in `c`: a value argument (`value_item`);
    /// a name that names nothing only with `loose`, read as a local variable. `None` (nothing
    /// read) where nothing is written.
    fn last_arg(&mut self, ty: Option<&Ty>, c: &mut Items, loose: bool) -> Result<Option<Pipe>, String> {
        let (Some(ty), Some(x)) = (ty, c.peek()) else { return Ok(None) };
        match &x.node {
            Node::Name(n) if self.param(n).is_none() && self.input_def(n) => self.list_input_of(c, loose),
            Node::Name(n) if self.param(n).is_none() && self.unknown(n) && !(loose && self.local_kind(n).is_none()) && !self.value_var(n) => Ok(None),
            _ => {
                c.k += 1;
                self.value_item(x, ty).map(Some)
            }
        }
    }

    /// Whether a last parameter is written next in `c`, as `last_arg` reads it.
    fn last_next(&self, c: &Items, loose: bool) -> bool {
        match c.peek().map(|x| &x.node) {
            None => false,
            Some(Node::Name(n)) => self.param(n).is_some() || self.value_var(n) || !self.unknown(n) || loose && self.local_kind(n).is_none(),
            Some(_) => true,
        }
    }

    /// Whether an explicit input is next in `c`, as `list_input` reads it.
    fn input_next(&self, c: &Items, loose: bool) -> bool {
        match c.peek().map(|x| &x.node) {
            Some(Node::Name(n)) => self.input_name(n, loose) || self.input_def(n),
            Some(Node::Paren(_) | Node::Tuple(_)) => true,
            _ => false,
        }
    }

    /// Whether `n` names no variable, function, definition or word of the language.
    pub(crate) fn unknown(&self, n: &str) -> bool {
        !(self.defs.contains_key(n) || known_name(n) || resolve(n).is_some() || ["inf", "def", "extern"].contains(&n))
    }

    /// Whether the value `e` gives is a text, not a number.
    pub(crate) fn is_text(&self, e: &Pipe) -> bool {
        match e {
            Pipe::Var(Slot::Param(_, n, _)) => self.text_fn_name(n),
            Pipe::Var(Slot::Local(n, Holds::Value)) if let Some(i) = self.param(n) => matches!(&self.params[i].ty, Some(t) if *t == Ty::Text || matches!(t, Ty::Opt(e) if **e == Ty::Text)),
            Pipe::Seq(ps) => ps.iter().rev().find(|q| !super::ast::passes_on(q)).is_some_and(|q| self.is_text(q)),
            e => super::ast::gives_text(e),
        }
    }

    /// The type of the function variable `n` bound before in the text.
    pub(crate) fn fn_var(&self, n: &str) -> Option<Ty> {
        self.fns.iter().rev().find(|(f, _)| f == n).map(|(_, t)| t.clone())
    }

    /// Whether `n` is a parameter or function variable that holds a function giving a number.
    fn number_fn_name(&self, n: &str) -> bool {
        let gives_number = |t: &Ty| matches!(t, Ty::Fn(_, b) if **b == Ty::Num);
        match self.param(n) {
            Some(i) => self.params[i].ty.as_ref().is_some_and(gives_number),
            None => self.fn_var(n).as_ref().is_some_and(gives_number),
        }
    }

    /// Whether `n` is a function defined whose body is an expression.
    fn number_def(&self, n: &str) -> bool {
        self.defs.get(n).and_then(|d| d.def.as_ref()).is_some_and(|d| d.value.is_some() && *d.result().inner() == Ty::Num)
    }

    /// Whether `n` is a function defined whose body gives a text.
    fn text_def(&self, n: &str) -> bool {
        self.param(n).is_none() && self.defs.get(n).and_then(|d| d.def.as_ref()).is_some_and(|d| d.value.is_some() && *d.result().inner() == Ty::Text)
    }

    /// The function the next item, a name alone, stands for where a function of type `want` is wanted:
    /// a parameter not typed otherwise, which gets that type unless annotated, or a function
    /// variable; `None` (nothing read) for another name. `whose` names the parameter the
    /// argument is for.
    fn function_name(&mut self, c: &mut Items, want: &Ty, whose: &dyn Fn() -> String) -> Result<Option<Pipe>, String> {
        let Some(n) = c.peek().and_then(Syn::name) else { return Ok(None) };
        if let Some(i) = self.param(n) {
            if self.params[i].ty.as_ref().is_some_and(|t| !matches!(t, Ty::Fn(..))) {
                return Ok(None);
            }
            c.k += 1;
            self.use_param(n, want.clone())?;
            return Ok(Some(param_var(i, n.into())));
        }
        let Some(t) = self.fn_var(n) else { return Ok(None) };
        c.k += 1;
        if !t.fits(want) {
            return Err(format!("{}; {n} is {t}", whose()));
        }
        Ok(Some(Pipe::Var(Slot::Local(n.into(), Holds::Fn(t)))))
    }

    /// The parameter `n` at `i` read: its value where its type is known to be no function,
    /// else its argument.
    pub(crate) fn param_read(&self, i: usize, n: &str) -> Pipe {
        match &self.params[i].ty {
            Some(t) if !matches!(t, Ty::Fn(..)) => name_read(n.into()),
            _ => param_var(i, n.into()),
        }
    }

    /// An error for `x` where it is the name of an `@inline` function alone that takes arguments
    /// or the previous step's output, taken as a function value by `place`: a macro is put in
    /// place where it is written and has no value.
    pub(crate) fn no_macro_value(&self, x: &Syn, place: &str) -> Result<(), String> {
        let Some(n) = x.name() else { return Ok(()) };
        let function = |d: &Named| !d.run && (!d.params.is_empty() || d.def.as_ref().is_some_and(|f| f.step() || f.input.is_some()));
        if self.param(n).is_some() || self.fn_var(n).is_some() || self.value_var(n) || !self.defs.get(n).is_some_and(function) {
            return Ok(());
        }
        Err(format!("{n} is @inline, a macro put in place where it is written, which is no function value: {place}; write the steps it stands for, or define {n} without @inline"))
    }

    /// The function variable `n` read.
    pub(crate) fn fn_read(&self, n: String) -> Pipe {
        let t = self.fn_var(&n).unwrap_or_else(Ty::pipe);
        Pipe::Var(Slot::Local(n, Holds::Fn(t)))
    }

    /// The type of the function a stage is: a built-in function without its input, a
    /// parameter, a function variable, else `pipe`.
    pub(crate) fn stage_ty(&self, p: &Pipe) -> Ty {
        self.known_stage_ty(p).unwrap_or_else(Ty::pipe)
    }

    /// `stage_ty` where the stage tells it; `None` for one whose type only the check gives.
    pub(crate) fn known_stage_ty(&self, p: &Pipe) -> Option<Ty> {
        if let Some(t) = gives_fn(p) {
            return Some(t);
        }
        match p {
            Pipe::App(Fun::Builtin(b), _) => b.sig.last.as_ref().map(|i| Ty::func(i.ty.clone(), b.sig.result.clone())),
            Pipe::Var(Slot::Param(i, _, _)) => self.params[*i].ty.clone(),
            Pipe::Var(Slot::Local(_, Holds::Fn(t))) => Some(t.clone()),
            Pipe::App(Fun::Def(c), _) if c.def.step() && c.def.value.is_none() && c.def.gives().is_none() => Some(Ty::func(c.def.in_ty().clone(), c.def.result().clone())),
            Pipe::Apply(a) => Some(a.gives()),
            _ => None,
        }
    }

    /// The function value of `call`, the function `f` (signature `s`) applied to `args` read
    /// by its parameters, some left (`Arg::Hole`): the previous step's output fills the last where the
    /// step has one.
    pub(crate) fn partial(&mut self, f: &str, s: &Sig, args: Vec<Arg>, builtin: bool) -> Result<Pipe, String> {
        let mut holes: Vec<Param> = Vec::new();
        let (mut full, mut written) = (Vec::new(), Vec::new());
        for (a, p) in args.into_iter().zip(&s.params) {
            match a {
                Arg::Hole => {
                    full.push(Arg::Pipe(Pipe::Var(Slot::Given(holes.len()))));
                    holes.push(p.clone());
                }
                a => {
                    written.push(a.clone());
                    full.push(a);
                }
            }
        }
        let input = s.last.clone().expect("a function with parameters left takes an input");
        let in_args = !builtin && self.defs[f].def.as_ref().is_some_and(|d| !d.step());
        let from_text = builtin && s.from_text();
        if in_args || from_text {
            full.push(Arg::Pipe(Pipe::Var(Slot::Given(holes.len()))));
        }
        holes.push(input);
        let (call, shown) = match builtin {
            true => {
                let b = super::names::builtin(f).unwrap();
                let shown: Vec<Pipe> = written.into_iter().flat_map(|a| match a {
                    Arg::Num(e) | Arg::Pipe(e) => vec![e],
                    Arg::Pipes(ps) => ps,
                    Arg::Hole => vec![],
                }).collect();
                (construct(f, full).ok_or_else(|| unimplemented(s))?, Pipe::App(Fun::Builtin(b), shown.into()))
            }
            false => {
                self.used.push(f.to_string());
                let call = self.call_of(f, full, None)?;
                let Pipe::App(fun, all) = &call else { return Err(format!("{f} needs parentheses: ({f} ...); {s}")) };
                let shown: Vec<Pipe> = all.iter().filter(|q| !matches!(q, Pipe::Var(Slot::Given(_)))).cloned().collect();
                let shown = Pipe::App(fun.clone(), shown.into());
                (call, shown)
            }
        };
        let arity = s.params.len() + 1;
        let on_set = !in_args && !from_text;
        Ok(Pipe::Apply(Arc::new(Apply { head: Head::Call { call, written: shown, arity, on_set }, holes, takes_input: self.input, result: s.result.clone(), feed: Default::default(), checked: Default::default() })))
    }

    /// The function `f` (signature `s`) written alone with every parameter left: its function
    /// value, the previous step's output filling the last where the step has one; `None` where a
    /// parameter cannot be left (`any`, or one written any number of times).
    fn bare_partial(&mut self, f: &str, s: &Sig, builtin: bool) -> Result<Option<Pipe>, String> {
        let mut args = Vec::new();
        for p in &s.params {
            args.push(match (&p.ty, p.rep) {
                (Ty::Any, _) | (_, Rep::Many) => return Ok(None),
                _ => Arg::Hole,
            });
        }
        if s.last.is_none() || s.gives_nothing() {
            return Ok(None);
        }
        self.partial(f, s, args, builtin).map(Some)
    }

    /// The function value `f` of type `ty` written alone where a step is: applied to the
    /// step's input where it has one.
    fn value_alone(&self, f: Pipe, ty: &Ty) -> Pipe {
        let (ps, r) = ty.params_of();
        let holes = ps.iter().map(|t| Param { name: String::new(), ty: (*t).clone(), rep: Rep::One }).collect();
        Pipe::Apply(Arc::new(Apply { head: Head::Value(f, Vec::new()), holes, takes_input: self.input, result: r.clone(), feed: Default::default(), checked: Default::default() }))
    }

    /// The function value `f` applied to the arguments in `c`, read by `ty`'s parameters, or
    /// for a parameter without a type by how each is written; the previous step's output fills the
    /// last parameter left.
    fn value_call(&mut self, f: Pipe, ty: Option<Ty>, c: &mut Items) -> Result<Pipe, String> {
        let shown = super::ast::show(&f);
        let Some(ty) = ty else {
            let mut args = Vec::new();
            while let Some(x) = c.next() {
                args.push(self.untyped_arg(x)?);
            }
            return Ok(Pipe::Apply(Arc::new(Apply { head: Head::Value(f, args), holes: Vec::new(), takes_input: false, result: Ty::list(Ty::term()), feed: Default::default(), checked: Default::default() })));
        };
        let (ps, r) = ty.params_of();
        let mut args = Vec::new();
        let mut i = 0;
        while i < ps.len() && !c.at_close() {
            let t = ps[i].clone();
            let whose = || format!("{shown} takes {t}; it is {ty}");
            let q = match &t {
                t if !matches!(t, Ty::Fn(..)) => self.value_next(c, t)?,
                t => {
                    let outer = std::mem::replace(&mut self.input, t.reads_input());
                    let q = match self.function_name(c, t, &whose)? {
                        Some(q) => Ok(q),
                        None if t.is_expr() => self.expr_next(c),
                        None => self.stage_next(c),
                    };
                    self.input = outer;
                    let q = q?;
                    if let Some(have) = self.known_stage_ty(&q).filter(|have| !t.is_expr() && !have.fits(t)) {
                        return Err(format!("{}; {} is {have}", whose(), stage(&q)));
                    }
                    q
                }
            };
            args.push((q, t));
            i += 1;
        }
        if !c.at_close() {
            return Err(format!("{shown} takes {} argument{}: it is {ty}", ps.len(), if ps.len() == 1 { "" } else { "s" }));
        }
        let holes: Vec<Param> = ps[i..].iter().map(|t| Param { name: String::new(), ty: (*t).clone(), rep: Rep::One }).collect();
        let takes_input = self.input && !holes.is_empty();
        Ok(Pipe::Apply(Arc::new(Apply { head: Head::Value(f, args), holes, takes_input, result: r.clone(), feed: Default::default(), checked: Default::default() })))
    }

    /// An argument of a parameter without a type called as a function, by how it is written:
    /// a number, a text, a tuple, a list value, or a step.
    fn untyped_arg(&mut self, x: &Syn) -> Result<(Pipe, Ty), String> {
        Ok(match &x.node {
            Node::Str(t) => (Pipe::Text(t.to_string()), Ty::Text),
            Node::Num(_) | Node::Not(_) | Node::Op(..) | Node::And(_) | Node::Or(_) => (self.expr(x)?, Ty::Num),
            Node::Tuple(_) => {
                let (p, t) = self.tuple_term(x)?;
                (p, t)
            }
            Node::Name(n) if self.list_value(n) => {
                self.use_param(n, some_list())?;
                (name_read(n.to_string()), Ty::list(Ty::term()))
            }
            _ if self.rhs_number(x, false) => (self.expr(x)?, Ty::Num),
            _ => {
                let outer = std::mem::replace(&mut self.input, true);
                let q = self.stage(x);
                self.input = outer;
                let q = q?;
                let t = match self.stage_ty(&q) {
                    t if t.fits(&Ty::pipe()) => Ty::pipe(),
                    t => t,
                };
                (q, t)
            }
        })
    }

    /// The input the expression `e` reads where it is not written: `term` where it reads only
    /// one term, `[term]` where it reads more, `None` where it reads none.
    pub(crate) fn input_ty(&self, e: &Pipe) -> Option<Ty> {
        let join = |a: Option<Ty>, b: Option<Ty>| match (a, b) {
            (Some(t @ Ty::List(_)), _) | (_, Some(t @ Ty::List(_))) => Some(t),
            (a, b) => a.or(b),
        };
        let input = |t: &Ty| match t {
            Ty::Fn(a, _) => Some((**a).clone()),
            _ => None,
        };
        let steps = |p: &Pipe| (!starts_with_value(p)).then(some_list);
        match e {
            Pipe::App(Fun::Builtin(b), args) => match b.last_at(args) {
                Some(k) if super::flow::is_expr(&args[k]) => self.input_ty(&args[k]),
                Some(k) => steps(&args[k]),
                None => {
                    let own = b.sig.last.as_ref().map(|i| match &i.ty {
                        Ty::Opt(e) => (**e).clone(),
                        t => t.clone(),
                    });
                    args.iter().fold(own, |acc, a| join(acc, self.input_ty(a)))
                }
            },
            Pipe::App(Fun::Op(..), args) => args.iter().fold(None, |acc, a| join(acc, self.input_ty(a))),
            Pipe::Seq(_) => steps(e),
            Pipe::App(Fun::Def(c), args) => {
                let own = match args.get(c.def.params.len()) {
                    Some(p) => steps(p),
                    None if c.def.step() => Some(super::defs::sig_of(&c.def).last.map_or_else(some_list, |i| i.ty)),
                    None => None,
                };
                args.iter().zip(&c.def.params).filter(|(_, p)| p.ty == Ty::Num).fold(own, |acc, (a, _)| join(acc, self.input_ty(a)))
            }
            Pipe::Var(Slot::Param(i, _, _)) => self.params.get(*i).and_then(|p| p.ty.as_ref()).and_then(input),
            Pipe::Var(Slot::Local(_, Holds::Fn(t))) => input(t),
            _ => None,
        }
    }

    /// The signature of the function `n` defined.
    pub(crate) fn sig_named(&self, n: &str) -> &'a Sig {
        let defs: &'a Defs = self.defs;
        &defs[n].sig
    }

    /// The signature of the function `n` names when it lacks at most its input written alone:
    /// a built-in or a `def` (one that gives a number without parameters); `None` for
    /// another name.
    pub(crate) fn bare_fn(&self, n: &str) -> Option<&'a Sig> {
        if self.param(n).is_some() || self.value_var(n) || self.fn_var(n).is_some() {
            return None;
        }
        if let Some(s) = get(n) {
            return (!s.is_op() && !s.required()).then_some(s);
        }
        if !self.defs.contains_key(n) {
            return None;
        }
        let s = self.sig_named(n);
        (!s.required() && (!self.number_def(n) || self.defs[n].params.is_empty() || self.lacks_last(n))).then_some(s)
    }

    /// Whether the function `n` defined gives a number or a text and takes only its last
    /// parameter, a value, which a call without it takes from the previous step's output.
    pub(crate) fn lacks_last(&self, n: &str) -> bool {
        self.defs.get(n).and_then(|d| d.def.as_ref()).is_some_and(|d| d.value.is_some() && !d.step() && matches!(&d.params[..], [p] if !matches!(p.ty, Ty::Fn(..))))
    }

    /// The function `n` names written as a value, without arguments: a function variable, or a
    /// built-in or defined function that gives elements; `None` for another name.
    fn function_value(&mut self, n: &str) -> Option<Pipe> {
        if self.fn_var(n).is_some() {
            return Some(self.fn_read(n.to_string()));
        }
        if let Some(b) = super::names::builtin(n).filter(|b| !b.sig.is_op()) {
            return Some(Pipe::FnValue(Arc::new(Pipe::App(Fun::Builtin(b), Vec::new().into()))));
        }
        let d = self.defs.get(n)?;
        let def = d.def.clone()?;
        self.used.push(n.to_string());
        Some(Pipe::FnValue(Arc::new(Call::bare(&def))))
    }

    /// An error where `n` cannot be a new local variable: a parameter, or the name of a
    /// variable of `VARS`, a function, a definition or a word of the language.
    pub(crate) fn local_name(&self, n: &str) -> Result<(), String> {
        if n.contains('.') {
            return Err(format!("a local name has no '.': {n}"));
        }
        if self.param(n).is_some() {
            return Err(format!("parameter {n} cannot be assigned"));
        }
        if self.defs.contains_key(n) {
            return Err(format!("{n} is a function defined by def and cannot be assigned"));
        }
        if known_name(n) || resolve(n).is_some() || ["inf", "def", "extern"].contains(&n) {
            return Err(assignable(n).err().unwrap_or_else(|| format!("{n} cannot be assigned")));
        }
        Ok(())
    }

    /// What kind of local variable `n` is bound as so far in the text.
    pub(crate) fn local_kind(&self, n: &str) -> Option<&'static str> {
        self.other_kind(n, "")
    }

    /// What kind of local variable other than `kind` `n` is bound as so far in the text.
    fn other_kind(&self, n: &str, kind: &str) -> Option<&'static str> {
        let kinds = [
            ("value", self.value_var(n)),
            ("function", self.fn_var(n).is_some()),
        ];
        kinds.into_iter().find(|(k, has)| *has && *k != kind).map(|(k, _)| k)
    }

    /// `n = f`: the function value `f` of type `ty` bound to the local variable `n`.
    fn bind_fn(&mut self, n: &str, f: Pipe, ty: Ty) -> Result<Pipe, String> {
        if let Some(k) = self.other_kind(n, "function") {
            return Err(format!("{n} is a {k} variable, so it cannot hold a function value"));
        }
        self.local_name(n)?;
        self.fns.push((n.to_string(), ty.clone()));
        Ok(Pipe::Bind(Slot::Local(n.to_string(), Holds::Fn(ty)), Arc::new(f)))
    }

    /// `n = p`: the value of `p` bound to the value variable `n`.
    fn bind(&mut self, n: &str, p: Pipe) -> Result<Pipe, String> {
        if let Some(k) = self.other_kind(n, "value") {
            return Err(format!("{n} is a {k} variable, so it cannot hold the value {} gives", stage(&p)));
        }
        self.local_name(n)?;
        if !self.value_var(n) {
            self.values.push(n.to_string());
        }
        Ok(Pipe::Bind(Slot::Local(n.to_string(), Holds::Value), Arc::new(p)))
    }

    /// `n` written where a value variable is: an error for a function or tuple variable or a
    /// global variable.
    pub(crate) fn list_name(&mut self, n: &str) -> Result<(), String> {
        if self.param(n).is_some() {
            return self.use_param(n, some_list());
        }
        if let Some(k) = self.other_kind(n, "value") {
            return Err(format!("{n} is a {k} variable, so it cannot name a list"));
        }
        match var_index(n) {
            Some(i) if super::vars::holds_number(i) => Err(format!("{n} holds num, so it cannot name a list")),
            _ => Ok(()),
        }
    }

    /// The call of the function `n` defined with `args` read by its parameters, and for one
    /// put in place that starts from its input, that input when written (`(main r)`), else the
    /// step's (`main`).
    pub(crate) fn call_of(&self, n: &str, args: Vec<Arg>, input: Option<Pipe>) -> Result<Pipe, String> {
        let d = &self.defs[n];
        let args: Vec<Pipe> = args
            .into_iter()
            .map(|a| match a {
                Arg::Pipe(p) | Arg::Num(p) => p,
                _ => unreachable!("a parameter of a def is a function or a value"),
            })
            .collect();
        match &d.def {
            Some(def) => {
                let call = Pipe::App(Fun::Def(Arc::new(Call::new(def, &args)?)), args.into());
                Ok(match input {
                    Some(i) => written_last(i, call),
                    None => call,
                })
            }
            None => unreachable!("every name a definition defines has its function"),
        }
    }

    /// A pipeline that gives a list.
    pub(crate) fn pipe(&mut self, ss: Stages) -> Result<Pipe, String> {
        let (stages, tail) = self.stages(ss, Vec::new())?;
        let p = seq_of(stages);
        match tail {
            Some(e) if matches!(&p, Pipe::Seq(ps) if ps.is_empty()) => Err(match &e {
                Pipe::Var(Slot::Param(_, n, _)) => self.step_param(n).err().unwrap_or_else(|| not_list(&e)),
                Pipe::Var(Slot::Global(i)) => bare(super::vars::var(*i).name).err().unwrap_or_else(|| not_list(&e)),
                e => not_list(e),
            }),
            Some(e) => Err(format!("{} | {} gives a number, not a list: a pipeline that ends in a number goes where a number does, as in x = (a | size)", show(&p), show_expr(&e, 1))),
            None if gives_tuple(&p) => Err(format!("{} gives {}, not a list: a tuple goes where one is taken, as in t = ... or ... | (tuple.index 0)", show(&p), value_ty(&p).unwrap())),
            None if gives_fn(&p).is_some() => Err(format!("{}, not a list", says_fn(&p))),
            None => Ok(p),
        }
    }

    /// A pipeline in parentheses, which gives what its last step gives: a list, a tuple, or a
    /// number or a text.
    fn paren_pipe(&mut self, pl: &Pipeline) -> Result<Pipe, String> {
        let (stages, tail) = self.inside(|e| e.stages(Stages::of(pl), Vec::new()))?;
        let p = seq_of(stages);
        Ok(match tail {
            Some(e) => number_seq(p, e),
            None => p,
        })
    }

    /// The input the step `x` takes, for an error after a step that gives no list: its
    /// input parameter, or `a list`.
    pub(crate) fn takes(&self, x: &Syn) -> String {
        let mut x = x;
        loop {
            x = match &x.node {
                Node::Paren(p) => &p.stages[0].items[0],
                _ => break,
            };
        }
        let input = match &x.node {
            Node::Name(n) if self.param(n).is_none() => match get(n) {
                Some(s) => s.last.as_ref().map(|i| i.to_string()),
                None => self.defs.get(*n).map(|_| self.sig_named(n)).and_then(|s| s.last.as_ref().map(|i| i.to_string())),
            },
            _ => None,
        };
        format!("{} takes {}", self.tok(x.at), input.unwrap_or_else(|| "a list".into()))
    }

    /// The stages of a pipeline whose first `stages` are elaborated already, and the
    /// expression of a last step that gives a number (`a | size`).
    pub(crate) fn stages(&mut self, ss: Stages, stages: Vec<Pipe>) -> Result<(Vec<Pipe>, Option<Pipe>), String> {
        let outer = self.input;
        self.input |= stages.iter().any(starts_with_value);
        let r = self.stages_on(ss, stages);
        self.input = outer;
        r
    }

    fn stages_on(&mut self, ss: Stages, mut stages: Vec<Pipe>) -> Result<(Vec<Pipe>, Option<Pipe>), String> {
        let mut i = 0;
        while i < ss.len() {
            let s = ss.at(i);
            let x = &s[0];
            let mut indexed = None;
            let value = match &x.node {
                _ if self.text_item(x) => Some(self.text_value(x)?),
                _ if let Some((a, at)) = self.step_cut(x, &|e, n| !e.number_step_name(n) && !e.value_var(n) && !e.param(n).is_some_and(|i| e.params[i].ty.is_none())) => {
                    self.stage(a)?;
                    return Err(self.leftover(at));
                }
                _ => match self.tuple_index(x)? {
                    Some(p) => {
                        indexed = Some(p);
                        None
                    }
                    None if self.is_number_step(x) => Some(self.expr(x)?),
                    None => None,
                },
            };
            if let Some(e) = value {
                self.one_item(s)?;
                let (steps, last) = self.then_applied(e, ss, &mut i)?;
                stages.extend(steps);
                if last.is_some() {
                    return Ok((stages, last));
                }
                self.input = true;
                i += 1;
                continue;
            }
            let flat = match &x.node {
                Node::Name(n) => self.defs.get(*n).is_some_and(|d| d.flat && d.params.is_empty()),
                Node::Paren(_) => x.head_name().is_some_and(|n| self.defs.get(n).is_some_and(|d| d.flat && !d.params.is_empty())),
                _ => false,
            };
            let p = match indexed {
                Some(p) => p,
                None => self.stage(x)?,
            };
            self.one_item(s)?;
            let had = self.input;
            self.input |= starts_with_value(&p) || super::eval::step_kind(&p) != super::eval::StepKind::Nothing;
            let more = i + 1 < ss.len();
            // Whether the steps after a call of a function of the group read together have the
            // previous step's output is whether it gives a value, which the check tells.
            if !had && more && matches!(&p, Pipe::App(Fun::Def(c), _) if c.def.open) {
                stages.push(p);
                let rest = ss.from(i + 1);
                let q = self.readings(On::Input, 2, &mut |e: &mut Self, k| {
                    e.input = k == Choice::INPUT;
                    let (steps, tail) = e.stages(rest, Vec::new())?;
                    Ok(match tail {
                        Some(t) => number_seq(seq_of(steps), t),
                        None => seq_of(steps),
                    })
                })?;
                stages.push(q);
                return Ok((stages, None));
            }
            if gives_value(&p) && !more {
                return Ok((stages, Some(p)));
            }
            if (gives_tuple(&p) || gives_value(&p) || gives_fn(&p).is_some()) && more {
                let (steps, last) = self.then_applied(p, ss, &mut i)?;
                stages.extend(steps);
                if last.is_some() {
                    return Ok((stages, last));
                }
                self.input = true;
                i += 1;
                continue;
            }
            match p {
                Pipe::Seq(ps) if flat => stages.extend(ps),
                p => stages.push(p),
            }
            i += 1;
        }
        Ok((stages, None))
    }

    /// The function after the `|` whose input takes a value of type `ty` (a number or a text):
    /// its name and signature.
    fn taker(&self, x: &Syn, ty: &Ty) -> Option<(String, &'a Sig)> {
        let n = match &x.node {
            Node::Name(n) => *n,
            Node::Paren(_) => x.head_name()?,
            _ => return None,
        };
        if self.param(n).is_some() || self.fn_var(n).is_some() || self.value_var(n) {
            return None;
        }
        let s = match get(n) {
            Some(s) => s,
            None if self.defs.contains_key(n) => self.sig_named(n),
            None => return None,
        };
        if x.head_stage().is_some_and(|st| st.items.len() > s.params.len() + 1) {
            return None;
        }
        super::flow::takes_given(ty, &s.last.as_ref()?.ty).then(|| (n.to_string(), s))
    }

    /// The value `e` of the step at `i` of `ss` and the functions after each `|` whose input
    /// takes the value the step before gives, as steps (`i` the last of them); the number or
    /// text that ends the pipeline, or `None` where the last step gives a list (a `|` may
    /// follow it) or a tuple. A `|` before a function that takes another type is an error.
    fn then_applied(&mut self, e: Pipe, ss: Stages, i: &mut usize) -> Result<(Vec<Pipe>, Option<Pipe>), String> {
        let outer = std::mem::replace(&mut self.input, true);
        let r = self.then_applied_on(e, ss, i);
        self.input = outer;
        r
    }

    fn then_applied_on(&mut self, mut e: Pipe, ss: Stages, i: &mut usize) -> Result<(Vec<Pipe>, Option<Pipe>), String> {
        let (mut steps, mut after) = (Vec::new(), Vec::new());
        let mut ty = gives_fn(&e).or_else(|| value_ty(&e)).unwrap_or_else(|| if self.is_text(&e) { Ty::Text } else { Ty::Num });
        while let Some(n) = ss.get(*i + 1) {
            let x = &n[0];
            if ty.positions().is_some() && self.tuple_taking(x) {
                *i += 1;
                let (f, gives) = self.tuple_taker(&e, &ty, x)?;
                self.one_item(n)?;
                steps.push(std::mem::replace(&mut e, f));
                steps.append(&mut after);
                if !matches!(gives, Ty::Num | Ty::Text | Ty::Tuple(_)) && !gives.is_function() {
                    steps.push(e);
                    return Ok((steps, None));
                }
                ty = gives;
            } else if let Some((name, s)) = self.taker(x, &ty) {
                *i += 1;
                let f = self.taking(x, &name, &s)?;
                self.one_item(n)?;
                steps.push(std::mem::replace(&mut e, f));
                steps.append(&mut after);
                let gives = gives_fn(&e).unwrap_or_else(|| given_result(s, &ty));
                if !matches!(gives, Ty::Num | Ty::Text | Ty::Tuple(_) | Ty::Fn(..)) {
                    steps.push(e);
                    return Ok((steps, None));
                }
                ty = gives;
            } else if self.no_value(x) {
                *i += 1;
                after.push(self.stage(x)?);
                self.one_item(n)?;
            } else {
                break;
            }
        }
        let more = *i + 1 < ss.len();
        if !more && !matches!(ty, Ty::Num | Ty::Text) {
            steps.push(e);
            steps.append(&mut after);
            return Ok((steps, None));
        }
        if !more {
            return Ok(match after.pop() {
                Some(last) => {
                    steps.push(e);
                    steps.append(&mut after);
                    (steps, Some(last))
                }
                None => (steps, Some(e)),
            });
        }
        if gives_fn(&e).is_some() {
            let takes = self.takes(&ss.at(*i + 1)[0]);
            return Err(match &e {
                Pipe::Apply(a) if a.unfilled() => format!("{}, where {takes} {}", says_fn(&e), super::flow::no_output_note(self.body)),
                e => super::flow::mismatch(&says_fn(e), &takes),
            });
        }
        // The next step takes the value as any step takes its input, or gives its own.
        steps.push(e);
        steps.append(&mut after);
        Ok((steps, None))
    }

    /// Whether the step `x` gives no value: an assignment, or a call of a function without a
    /// result (`print`, `assert`, a `def` whose body gives none).
    pub(crate) fn no_value(&self, x: &Syn) -> bool {
        let silent = |n: &str| self.param(n).is_none() && !self.value_var(n) && self.fn_var(n).is_none() && get(n).or_else(|| self.defs.get(n).map(|d| &d.sig)).is_some_and(|s| s.gives_nothing());
        match &x.node {
            Node::Assign(Lhs::Name(n) | Lhs::Typed(n, _), _) => self.param(n).is_none(),
            Node::Assign(Lhs::Names(_), _) => true,
            Node::Name(n) => silent(n),
            Node::Paren(_) => x.head_name().is_some_and(silent),
            _ => false,
        }
    }

    /// The call of the function `n` (signature `s`) the step `x` is, `NAME` or `(NAME
    /// args...)`, without its input, which the value of the step before gives.
    fn taking(&mut self, x: &Syn, n: &str, s: &Sig) -> Result<Pipe, String> {
        let reading = Sig { last: None, ..s.clone() };
        let args = match &x.node {
            Node::Paren(_) => {
                let mut c = Items::of(x);
                self.open_args = Some(super::names::builtin(n).is_none());
                let a = self.inside(|e| e.args(&reading, &mut c))?;
                self.close(&c)?;
                a
            }
            _ if s.required() => {
                let builtin = super::names::builtin(n).is_some();
                let outer = std::mem::replace(&mut self.input, true);
                let p = self.bare_partial(n, s, builtin);
                self.input = outer;
                return p?.ok_or_else(|| format!("{n} takes {}: {s}", s.arity()));
            }
            _ => Vec::new(),
        };
        if args.iter().any(|a| matches!(a, Arg::Hole)) {
            let builtin = super::names::builtin(n).is_some();
            let outer = std::mem::replace(&mut self.input, true);
            let p = self.partial(n, s, args, builtin);
            self.input = outer;
            return p;
        }
        if super::names::builtin(n).is_some() {
            return construct(n, args).ok_or_else(|| unimplemented(get(n).unwrap()));
        }
        self.used.push(n.to_string());
        self.call_of(n, args, None)
    }

    /// One step.
    pub(crate) fn stage(&mut self, x: &Syn) -> Result<Pipe, String> {
        match &x.node {
            Node::Assign(Lhs::Name(n), rhs) => return self.assign(n, rhs),
            Node::Assign(Lhs::Typed(n, t), rhs) => return self.typed_bind(n, t, rhs),
            Node::Assign(Lhs::Names(ns), rhs) => return self.unpack(ns, rhs),
            _ => {}
        }
        let p = self.stage_of(x)?;
        self.note_bound(&p);
        Ok(p)
    }

    /// The step the next item of `c` is.
    fn stage_next(&mut self, c: &mut Items) -> Result<Pipe, String> {
        match c.next() {
            Some(x) => self.stage(x),
            None => Err(format!("expected a pass or (, found {}", self.tok(c.end))),
        }
    }

    /// Adds the list variables `p` binds in this run to those a name can read: those of the
    /// bodies of `@inline` functions, which share it.
    fn note_bound(&mut self, p: &Pipe) {
        // A stage is walked again inside every stage around it, so each `@inline` body is
        // walked once and the names it binds kept.
        fn walk(p: &Pipe, bodies: &mut Vec<(Arc<Pipe>, Vec<String>)>, add: &mut dyn FnMut(&str)) {
            match p {
                Pipe::Bind(Slot::Local(n, Holds::Value), _) => add(n),
                Pipe::App(Fun::Def(c), _) if c.def.inline => {
                    let i = match bodies.iter().position(|(b, _)| Arc::ptr_eq(b, &c.body)) {
                        Some(i) => i,
                        None => {
                            let mut names = Vec::new();
                            walk(&c.body, bodies, &mut |n| names.push(n.to_string()));
                            bodies.push((c.body.clone(), names));
                            bodies.len() - 1
                        }
                    };
                    bodies[i].1.iter().for_each(|n| add(n));
                }
                _ => {}
            }
            p.each(&mut |q| walk(q, bodies, add));
        }
        let mut bodies = std::mem::take(&mut self.bodies);
        let mut found: Vec<String> = Vec::new();
        let known = |n: &str| n.contains('#') || self.value_var(n) || self.param(n).is_some();
        walk(p, &mut bodies, &mut |n| {
            if !known(n) && !found.iter().any(|f| f == n) {
                found.push(n.to_string());
            }
        });
        self.values.extend(found);
        self.bodies = bodies;
    }

    fn stage_of(&mut self, x: &Syn) -> Result<Pipe, String> {
        if x.tuple().is_some() {
            return Ok(self.tuple_literal(x, None)?.0);
        }
        if x.name().is_some_and(|n| self.tuple_var(n).is_some()) {
            return self.tuple_subject(x);
        }
        if let Some(p) = self.tuple_index(x)? {
            return Ok(p);
        }
        match &x.node {
            Node::Name(n) => self.name_step(n),
            Node::Paren(_) => self.inside(|e| e.paren_step(x)),
            _ => Err(format!("expected a pass or (, found {}", self.tok(x.at))),
        }
    }

    fn name_step(&mut self, n: &str) -> Result<Pipe, String> {
        if self.list_value(n) {
            self.use_param(n, some_list())?;
            return Ok(name_read(n.into()));
        }
        if self.param(n).is_none()
            && let Some(t) = self.fn_var(n)
        {
            return match t {
                t if !t.reads_input() => Ok(self.value_alone(Pipe::Var(Slot::Local(n.into(), Holds::Fn(t.clone()))), &t)),
                t if t.is_step() => Ok(self.value_alone(Pipe::Var(Slot::Local(n.into(), Holds::Fn(t.clone()))), &t)),
                t => Err(format!("{n} gives a number, not a list: it holds {t}; a step calls a function that gives a list")),
            };
        }
        if let Some(i) = self.param(n) {
            if let Some(t) = self.params[i].ty.clone().filter(|t| matches!(t, Ty::Fn(..)) && !t.reads_input()) {
                self.use_param(n, t.clone())?;
                return Ok(self.value_alone(param_var(i, n.into()), &t));
            }
            self.step_param(n)?;
            return Ok(param_var(i, n.into()));
        }
        if self.defs.get(n).is_some_and(|d| d.input.is_some() && d.params.is_empty()) {
            self.used.push(n.into());
            let p = self.call_of(n, Vec::new(), None)?;
            return Ok(self.lone(p, &self.sig_named(n)));
        }
        if let Some(d) = self.defs.get(n).filter(|d| d.sig.gives_nothing()) {
            let s = d.sig.clone();
            return self.no_result(n, &s, Vec::new());
        }
        if let Some(d) = self.defs.get(n) {
            if !d.params.is_empty() {
                let s = self.sig_named(n);
                if d.def.is_some()
                    && let Some(p) = self.bare_partial(n, &s, false)?
                {
                    return Ok(p);
                }
                return Err(format!("{n} needs parentheses: ({n} ...); {s}"));
            }
            if self.number_def(n) {
                return Err(format!("{n} gives a number, not a list: {}; a step calls a function that gives a list", self.sig_named(n)));
            }
            let step = d.def.as_ref().is_none_or(|d| d.step());
            let p = match d.def.as_ref().is_some_and(|d| d.inline && d.input.is_some()) {
                true => self.call_of(n, Vec::new(), None)?,
                false => d.pipe.with_fresh_cell(),
            };
            self.used.push(n.into());
            return Ok(if step { self.lone(p, &self.sig_named(n)) } else { p });
        }
        if get(n).is_some_and(|s| s.from_text()) && self.input {
            return Ok(Pipe::App(Fun::Builtin(super::names::builtin(n).unwrap()), Vec::new().into()));
        }
        if let Some(s) = get(n).filter(|s| s.from_text() && !self.input) {
            let b = super::names::builtin(n).unwrap();
            let (call, written) = (Pipe::App(Fun::Builtin(b), vec![Pipe::Var(Slot::Given(0))].into()), Pipe::App(Fun::Builtin(b), Vec::new().into()));
            return Ok(Pipe::Apply(Arc::new(Apply { head: Head::Call { call, written, arity: 1, on_set: false }, holes: vec![s.last.clone().unwrap()], takes_input: false, result: s.result.clone(), feed: Default::default(), checked: Default::default() })));
        }
        if let Some(s) = get(n).filter(|s| s.gives_nothing()) {
            return self.no_result(n, s, Vec::new());
        }
        if let Some(s) = get(n).filter(|s| !s.is_number() && !s.is_text() && !s.from_text()) {
            if s.required()
                && let Some(p) = self.bare_partial(n, s, true)?
            {
                return Ok(p);
            }
            if !s.required() {
                let p = bare(n)?;
                return Ok(self.lone(p, s));
            }
        }
        bare(n)
    }

    /// A call of the built-in `n` (signature `s`) without a result with the arguments `args`
    /// written: the previous step's output fills its last parameter where it is not written (a
    /// `TYPE...` one where none is written); without a previous step's output, or where it
    /// still lacks others, its function value.
    fn no_result(&mut self, n: &str, s: &Sig, args: Vec<Pipe>) -> Result<Pipe, String> {
        let builtin = super::names::builtin(n);
        let call = |e: &mut Self, args: Vec<Pipe>| match builtin {
            Some(b) => Ok(Pipe::App(Fun::Builtin(b), args.into())),
            None => {
                e.used.push(n.to_string());
                e.call_of(n, args.into_iter().map(Arg::Pipe).collect(), None)
            }
        };
        // A def's signature has its last parameter apart; a built-in's has it among the others.
        let all: Vec<Param> = s.params.iter().chain(&s.last).cloned().collect();
        let many = all.last().is_some_and(|p| p.rep == Rep::Many);
        let left = all.len().saturating_sub(args.len());
        if many && !args.is_empty() || left == 0 {
            return call(self, args);
        }
        if !self.input && args.is_empty() {
            let f = call(self, Vec::new())?;
            return Ok(Pipe::FnValue(Arc::new(f)));
        }
        if left == 1 && self.input {
            return call(self, args);
        }
        let mut view = s.clone();
        view.params = all;
        view.last = view.params.pop();
        let written = args.len();
        let args = args.into_iter().map(Arg::Pipe).chain((written..view.params.len()).map(|_| Arg::Hole)).collect();
        let f = if builtin.is_some() { s.full() } else { n.to_string() };
        self.partial(&f, &view, args, builtin.is_some())
    }

    /// The step `p`, a function `s` that takes only its input: where the step has none, its
    /// function value.
    fn lone(&self, p: Pipe, s: &Sig) -> Pipe {
        match (&s.last, self.input) {
            (Some(i), false) if !s.gives_nothing() => {
                let written = p.clone();
                Pipe::Apply(Arc::new(Apply { head: Head::Call { call: p, written, arity: 1, on_set: true }, holes: vec![i.clone()], takes_input: false, result: s.result.clone(), feed: Default::default(), checked: Default::default() }))
            }
            _ => p,
        }
    }

    /// A step in parentheses: a call, or a pipeline.
    fn paren_step(&mut self, x: &Syn) -> Result<Pipe, String> {
        let Some(st) = x.head_stage() else { return self.paren_pipe(x.paren().expect("no tuple")) };
        let head = &st.items[0];
        let args_follow = st.items.get(1).is_some_and(|a| !matches!(a.node, Node::Str(_)));
        let any_args = st.items.len() > 1;
        let mut c = Items::of(x);
        let n = match &head.node {
            Node::Assign(Lhs::Name(_), _) => return self.pipe(Stages::of(x.paren().unwrap())),
            Node::Name(n) => *n,
            _ => return self.paren_pipe(x.paren().unwrap()),
        };
        let p = match () {
            _ if self.defs.get(n).is_some_and(|d| !d.params.is_empty() || (d.run || d.input.is_some()) && args_follow) => self.def_call(n, &mut c)?,
            _ if self.param(n).is_none() && self.fn_var(n).is_some_and(|t| !t.on_step_value()) && any_args => {
                let t = self.fn_var(n).unwrap();
                self.value_call(self.fn_read(n.into()), Some(t), &mut c)?
            }
            _ if self.param(n).is_some_and(|i| self.params[i].ty.as_ref().is_some_and(|t| matches!(t, Ty::Fn(..)) && !t.on_step_value())) && any_args => {
                let i = self.param(n).unwrap();
                let t = self.params[i].ty.clone().unwrap();
                self.use_param(n, t.clone())?;
                self.value_call(param_var(i, n.into()), Some(t), &mut c)?
            }
            _ if self.param(n).is_some_and(|i| self.params[i].ty.is_none()) && any_args && !(st.items.len() == 2 && self.input_next(&c, false)) => {
                self.count_param(n);
                self.called_param(n);
                let i = self.param(n).unwrap();
                self.value_call(param_var(i, n.into()), None, &mut c)?
            }
            _ if self.param(n).is_none() && self.fn_var(n).is_some_and(|t| t.is_step()) && args_follow => {
                let Some(input) = self.list_input(&mut c)? else { return Err(format!("{n} takes a list value: ({n} g)")) };
                Pipe::Seq(vec![input, self.fn_read(n.into())])
            }
            _ if self.param(n).is_some_and(|i| !self.params[i].ty.as_ref().is_some_and(Ty::is_list)) && args_follow => {
                let Some(input) = self.list_input(&mut c)? else { return Err(format!("parameter {n} takes a list value: ({n} g)")) };
                self.step_param(n)?;
                Pipe::Seq(vec![input, param_var(self.param(n).unwrap(), n.into())])
            }
            _ if n == "import" => return Err(NO_IMPORT.into()),
            _ => match get(n) {
                Some(s) if s.is_number() => return Err(not_a_step(s)),
                Some(s) if s.is_text() => return Err(text_step(s)),
                Some(s) if s.from_text() => {
                    let t = match c.next() {
                        Some(t) => self.text_value(t)?,
                        None => return Err(format!("expected a text, as in \"x + y\" or (show (main t)), found {}", self.tok(c.end))),
                    };
                    Pipe::App(Fun::Builtin(super::names::builtin(n).unwrap()), vec![t].into())
                }
                Some(s) if !s.params.is_empty() => self.call(s, &mut c)?,
                Some(s) if args_follow => {
                    let Some(input) = self.last_arg(s.last.as_ref().map(|l| &l.ty), &mut c, false)? else { return Err(format!("{n} takes {}: {s}", s.arity())) };
                    written_value(&input, n, s)?;
                    written_last(input, construct(n, Vec::new()).ok_or_else(|| unimplemented(s))?)
                }
                _ => return self.paren_pipe(x.paren().unwrap()),
            },
        };
        self.close(&c)?;
        Ok(p)
    }


    /// Whether `n` is a function variable or parameter whose function gives a text.
    fn text_fn_name(&self, n: &str) -> bool {
        let t = match self.param(n) {
            Some(i) => self.params[i].ty.clone(),
            None => self.fn_var(n),
        };
        t.is_some_and(|t| matches!(t, Ty::Fn(..)) && t.params_of().1 == &Ty::Text)
    }

    /// Whether the item `x` gives a text: a string literal, a text parameter, a
    /// function that gives a text, alone or called in parentheses, or a pipeline in
    /// parentheses whose last step gives one.
    pub(crate) fn text_item(&self, x: &Syn) -> bool {
        match &x.node {
            Node::Str(_) => true,
            Node::Name(n) => match self.param(n) {
                Some(i) => matches!(&self.params[i].ty, Some(t) if *t == Ty::Text || matches!(t, Ty::Opt(e) if **e == Ty::Text)) || self.text_fn_name(n),
                None => self.text_def(n) && (self.defs[*n].params.is_empty() || self.lacks_last(n)) || self.fn_var(n).is_some_and(|t| t.params_of().1 == &Ty::Text) || self.text_fn(x),
            },
            Node::Paren(pl) if pl.stages.len() == 1 => match x.single() {
                Some(y) => self.text_item(y),
                None => x.head_name().is_some_and(|n| self.text_def(n) || self.text_fn_name(n) && pl.stages[0].items.len() == 2) || self.text_fn(x),
            },
            Node::Paren(pl) => pl.stages.last().and_then(|st| st.items.first()).is_some_and(|y| self.text_item(y)),
            _ => false,
        }
    }

    /// Whether `x` is a function that gives a text, alone or called in parentheses.
    pub(crate) fn text_fn(&self, x: &Syn) -> bool {
        let n = match &x.node {
            Node::Name(n) => *n,
            Node::Paren(pl) if pl.stages.len() == 1 && x.single().is_none() => match x.head_name() {
                Some(n) => n,
                None => return false,
            },
            _ => return false,
        };
        self.param(n).is_none() && get(n).is_some_and(Sig::is_text)
    }

    /// A text: a string literal, or a function that gives one, alone (on the previous step's output) or
    /// with its input written (`(show (main t))`).
    pub(crate) fn text_value(&mut self, x: &Syn) -> Result<Pipe, String> {
        match &x.node {
            Node::Str(t) => return Ok(Pipe::Text(t.to_string())),
            Node::Name(n) if let Some(i) = self.param(n) => {
                match self.text_fn_name(n) {
                    true => self.count_param(n),
                    false => self.use_param(n, Ty::Text)?,
                }
                return Ok(self.param_read(i, n));
            }
            Node::Name(n) if self.value_var(n) => return Ok(name_read(n.to_string())),
            Node::Name(n) if self.fn_var(n).is_some() && self.text_item(x) => return Ok(self.fn_read(n.to_string())),
            Node::Name(n) if self.text_def(n) => {
                if !self.defs[*n].params.is_empty() && !self.lacks_last(n) {
                    return Err(format!("{n} needs parentheses: ({n} ...); {}", self.sig_named(n)));
                }
                self.used.push(n.to_string());
                return Ok(Call::bare(self.defs[*n].def.as_ref().unwrap()));
            }
            Node::Paren(pl) if pl.stages.len() == 1 && pl.stages[0].items.len() == 2 && x.head_name().is_some_and(|n| self.text_fn_name(n)) => {
                let n = x.head_name().unwrap();
                let (f, t) = match self.param(n) {
                    Some(i) => {
                        self.count_param(n);
                        (param_var(i, n.to_string()), self.params[i].ty.clone())
                    }
                    None => (self.fn_read(n.to_string()), self.fn_var(n)),
                };
                let a = t.and_then(|t| t.params_of().0.first().map(|a| (*a).clone())).unwrap_or(Ty::Any);
                let arg = &x.head_stage().expect("a call").items[1];
                let input = self.inside(|e| e.value_item(arg, &a))?;
                return Ok(number_seq(input, f));
            }
            Node::Paren(pl) if pl.stages.len() == 1 && x.single().is_none() && x.head_name().is_some_and(|n| self.text_def(n)) => {
                let n = x.head_name().unwrap();
                let mut c = Items::of(x);
                let p = self.inside(|e| e.value_def_call(n, &mut c))?;
                self.close(&c)?;
                return Ok(p);
            }
            Node::Paren(pl) if (pl.stages.len() > 1 || x.single().is_some()) && self.text_item(x) => {
                let p = self.paren_pipe(pl)?;
                if !self.is_text(&p) {
                    return Err(format!("expected a text, as in \"x + y\" or (show (main t)); {} gives no text", show(&p)));
                }
                return Ok(p);
            }
            _ => {}
        }
        if x.name().or_else(|| x.head_name()).is_some_and(|n| self.open_def(n)) {
            return self.inside(|e| e.atom(x));
        }
        if !self.text_fn(x) {
            return Err(format!("expected a text, as in \"x + y\" or (show (main t)), found {}", self.tok(x.at)));
        }
        let n = match &x.node {
            Node::Name(n) => *n,
            _ => x.head_name().unwrap(),
        };
        let f = Fun::Builtin(super::names::builtin(n).unwrap());
        if x.name().is_some() {
            return Ok(Pipe::App(f, Vec::new().into()));
        }
        let mut c = Items::of(x);
        let input = self.inside(|e| e.list_input(&mut c))?;
        self.close(&c)?;
        match input {
            Some(i) => {
                Ok(Pipe::App(f, vec![i].into()))
            }
            None => Ok(Pipe::App(f, Vec::new().into())),
        }
    }

    /// A top-level statement: its steps, each with what it gives.
    fn statement(&mut self, pl: &Pipeline) -> Result<Vec<Top>, String> {
        let ss = Stages::of(pl);
        let x = &ss.at(0)[0];
        // A function written alone with no input: its function value.
        let mut alone = None;
        if let Node::Name(n) = &x.node
            && ss.at(0).len() == 1
            && !self.input
            && let Some(s) = self.bare_fn(n).filter(|s| matches!(s.result.inner(), Ty::Num | Ty::Text) && s.last.is_some())
        {
            let f = match get(n) {
                Some(_) => Pipe::App(Fun::Builtin(super::names::builtin(n).unwrap()), Vec::new().into()),
                None => match self.defs[*n].def.clone() {
                    Some(d) => {
                        self.used.push(n.to_string());
                        Call::bare(&d)
                    }
                    None => self.name_atom(n)?,
                },
            };
            let f = self.lone(f, &s);
            if ss.len() == 1 {
                return Ok(vec![Top::step(f)]);
            }
            alone = Some(f);
        } else if let Node::Name(n) = &x.node
            && ss.len() > 1
            && ss.at(0).len() == 1
            && !self.input
            && let Some(t) = self.fn_var(n)
        {
            alone = Some(self.value_alone(self.fn_read(n.to_string()), &t));
        }
        let fn_alone = matches!((&x.node, ss.len(), ss.at(0).len()), (Node::Name(n), 1, 1) if self.fn_var(n).is_some());
        let lead = match &x.node {
            _ if alone.is_some() => alone,
            _ if self.text_item(x) && ss.at(0).len() == 1 => Some(self.text_value(x)?),
            Node::Assign(..) => None,
            _ if let Some((a, at)) = self.step_cut(x, &|e, n| !e.rhs_name(n, false, true) && !e.value_var(n)) => {
                self.stage(a)?;
                return Err(self.leftover(at));
            }
            _ if fn_alone => None,
            _ => match self.tuple_index(x)? {
                Some(p) => {
                    self.one_item(ss.at(0))?;
                    let (stages, tail) = self.stages(ss.from(1), vec![p])?;
                    return Ok(stages.into_iter().chain(tail).map(Top::step).collect());
                }
                None if self.rhs_number(x, false) => Some(self.expr(x)?),
                None => None,
            },
        };
        let mut first = Vec::new();
        if let Some(e) = lead {
            self.one_item(ss.at(0))?;
            let mut i = 0;
            let (steps, last) = self.then_applied(e, ss, &mut i)?;
            if let Some(e) = last {
                let mut out: Vec<Top> = steps.into_iter().map(Top::step).collect();
                out.push(Top::step(e));
                return Ok(out);
            }
            first = steps;
            if i + 1 >= ss.len() {
                return Ok(first.into_iter().map(Top::step).collect());
            }
            self.input = true;
            self.text_tail = true;
            let r = self.stages(ss.from(i + 1), first);
            self.text_tail = false;
            let (stages, tail) = r?;
            return Ok(stages.into_iter().chain(tail).map(Top::step).collect());
        }
        if fn_alone {
            let n = x.name().unwrap().to_string();
            return Ok(vec![Top { pipe: self.fn_read(n), gives: Gives::Fn, defines: false, run: true }]);
        }
        self.text_tail = true;
        let r = self.stages(ss, first);
        self.text_tail = false;
        let (stages, tail) = r?;
        Ok(stages.into_iter().chain(tail).map(Top::step).collect())
    }

    /// `x` where it applies an operator and its leftmost operand is a name that `step` says
    /// is a step: that operand, and the token of the operator after it.
    fn step_cut<'s>(&self, x: &'s Syn<'s>, step: &dyn Fn(&Self, &str) -> bool) -> Option<(&'s Syn<'s>, usize)> {
        let (a, at) = leftmost(x)?;
        let n = a.name()?;
        step(self, n).then_some((a, at))
    }

    /// Whether the step `x` gives a number and is no expression whose leftmost operand is a
    /// step.
    pub(crate) fn number_item(&self, x: &Syn) -> bool {
        self.step_cut(x, &|e, n| !e.number_step_name(n) && !e.value_var(n) && !e.param(n).is_some_and(|i| e.params[i].ty.is_none())).is_none() && self.is_number_step(x)
    }

    /// Whether the step `x` gives a number: a number, `!`, an operator, a variable that holds
    /// a number, a function that gives one (applied to the previous step's output), or such a call or
    /// expression in parentheses.
    fn is_number_step(&self, x: &Syn) -> bool {
        match &x.node {
            Node::Num(_) | Node::Not(_) | Node::Op(..) | Node::And(_) | Node::Or(_) => true,
            Node::Name(n) => self.number_step_name(n),
            Node::Paren(_) => match x.single() {
                Some(y) => self.is_number_step(y),
                None if self.is_call(x) => x.head_name().is_some_and(|n| self.number_step_name(n)),
                None => false,
            },
            _ => false,
        }
    }

    /// Whether the name `n` written as a step gives a number.
    fn number_step_name(&self, n: &str) -> bool {
        if let Some(i) = self.param(n) {
            return self.number_fn_name(n) || matches!(&self.params[i].ty, Some(t) if *t == Ty::Num || matches!(t, Ty::Opt(e) if **e == Ty::Num));
        }
        if self.fn_var(n).is_some() {
            return self.number_fn_name(n);
        }
        if self.value_var(n) {
            return false;
        }
        get(n).is_some_and(|s| s.is_number()) || self.number_def(n) || var_index(n).is_some() && get(n).is_none() && !self.defs.contains_key(n) && !self.list_value(n)
    }

    /// Whether the parentheses `x` are a call: their first item names a function, and
    /// arguments follow it or it takes some.
    fn is_call(&self, x: &Syn) -> bool {
        let Some(st) = x.head_stage() else { return false };
        let Some(n) = st.items[0].name() else { return false };
        let named = self.param(n).is_some() || self.fn_var(n).is_some() || get(n).is_some_and(|s| !s.is_op()) || self.defs.contains_key(n);
        named && (st.items.len() > 1 || get(n).is_some_and(|s| !s.params.is_empty()) || self.defs.get(n).is_some_and(|d| !d.params.is_empty()))
    }

    /// Whether the right side `x` of an assignment gives a number, `number_var` where the left
    /// side is a variable that holds one: an expression, a name that gives a number (for a
    /// name that is also a step or an untyped parameter, where `number_var`), a call of a
    /// function that gives one, or a name or expression in parentheses that does.
    pub(crate) fn rhs_number(&self, x: &Syn, number_var: bool) -> bool {
        match &x.node {
            Node::Num(_) | Node::Not(_) | Node::Op(..) | Node::And(_) | Node::Or(_) => true,
            Node::Name(n) => self.rhs_name(n, number_var, false),
            Node::Paren(_) => match x.single().map(|y| (y, &y.node)) {
                Some((_, Node::Name(n))) => self.rhs_name(n, number_var, true),
                Some((_, Node::Assign(..) | Node::Str(_))) => false,
                Some((y, Node::Paren(_) | Node::Tuple(_))) => self.rhs_number(y, number_var),
                Some(_) => true,
                None if self.is_call(x) => {
                    let n = x.head_name().unwrap();
                    match self.param(n) {
                        Some(i) => self.params[i].ty.as_ref().is_some_and(Ty::is_expr),
                        None => get(n).is_some_and(|s| s.is_number()) || self.number_def(n) || self.number_fn_name(n),
                    }
                }
                None => false,
            },
            _ => false,
        }
    }

    /// Whether the name `n` alone on the right side of an assignment gives a number;
    /// `parens`: written in parentheses, where a name that names nothing is an expression.
    fn rhs_name(&self, n: &str, number_var: bool, parens: bool) -> bool {
        if self.value_var(n) {
            return number_var;
        }
        if let Some(i) = self.param(n) {
            return self.params[i].ty.as_ref().map_or(number_var, Ty::is_expr);
        }
        if get(n).is_some_and(|s| s.is_number()) || self.number_def(n) || self.number_fn_name(n) {
            return true;
        }
        if self.fn_var(n).is_some() || self.tuple_term_name(n) {
            return false;
        }
        if self.defs.contains_key(n) || self.list_value(n) {
            false
        } else if var_index(n).is_some() {
            resolve(n).is_none() || number_var
        } else if ["inf", "def", "extern"].contains(&n) {
            true
        } else if !self.unknown(n) {
            false
        } else {
            parens
        }
    }

    /// The right side of `n = ...`, read once: a number for a global variable that holds one,
    /// else the value the variable holds, of the type the check gives it. Where a name fits
    /// both (`relate`, a parameter `r`), `n` decides.
    fn assign(&mut self, n: &str, rhs: &Syn) -> Result<Pipe, String> {
        if let Some(d) = self.defs.get(n).filter(|d| d.run) {
            return Err(format!("{n} is a function and cannot be assigned: {}", def_sig(n, &d.params)));
        }
        if self.param(n).is_some() {
            return Err(format!("parameter {n} cannot be assigned"));
        }
        if var_index(n) == Some(super::host::NUM_TYPE) {
            let Some(t) = rhs.name() else { return Err(format!("expected a numeric type after num_type =, found {}", self.tok(rhs.at))) };
            return match t {
                t if super::host::NUM_TYPES.contains(&t) => Ok(Pipe::assign(super::host::NUM_TYPE, Pipe::Name(t.into()))),
                t => Err(format!("num_type takes a numeric type, not {t}; known: {}", super::host::NUM_TYPES.join(" "))),
            };
        }
        let global = var_index(n);
        let number = global.is_some_and(|i| super::vars::type_of(i) == Some(Ty::Num));
        let shown = global.map_or_else(|| n.to_string(), |i| super::vars::var(i).shown());
        if let Some((a, at)) = self.step_cut(rhs, &|e, m| !e.rhs_name(m, number, true) && !e.value_var(m)) {
            self.stage(a)?;
            return Err(self.leftover(at));
        }
        match self.rhs(rhs, number)? {
            Rhs::Value(e) if number && self.is_text(&e) => Err(format!("{shown} holds num, so it cannot be bound to text: {} gives text", show_expr(&e, 1))),
            Rhs::Value(e) if number => self.assign_number(n, e),
            Rhs::List(ref p) if let Some(t) = gives_fn(p) => Err(format!("{} gives {t}, a function value: a variable holds one where its type is written, as in {shown}:{t} = ...", stage(p))),
            Rhs::List(p) if number => match declared_result(&p) {
                Some(t) => Err(format!("{shown} holds num, so it cannot be bound to {t}: {} gives {t}", stage(&p))),
                None => self.assign_number(n, p),
            },
            Rhs::Value(p) | Rhs::List(p) if let Some(i) = global => Ok(Pipe::assign(i, p)),
            Rhs::Value(p) | Rhs::List(p) => self.bind(n, p),
        }
    }

    /// The value the item `x` gives, as the right side of an assignment reads it; `number`:
    /// where a number is wanted, a name that fits both is read as one.
    fn rhs(&mut self, x: &Syn, number: bool) -> Result<Rhs, String> {
        Ok(match self.tuple_index(x)? {
            Some(p) => Rhs::List(p),
            None if self.tuple_term_known(x) => Rhs::List(self.tuple_term(x)?.0),
            None if self.text_item(x) => Rhs::Value(self.text_value(x)?),
            None if self.rhs_number(x, number) => Rhs::Value(self.expr(x)?),
            None => self.rhs_step(x)?,
        })
    }

    /// The argument `x` of a value parameter of type `want`: one item, read as the right side
    /// of an assignment; a parameter written alone is its value.
    pub(crate) fn value_item(&mut self, x: &Syn, want: &Ty) -> Result<Pipe, String> {
        if matches!(x.node, Node::Assign(..)) {
            return Err(NO_ASSIGN.into());
        }
        if let Some(n) = x.name()
            && let Some(i) = self.param(n)
            && !self.params[i].ty.as_ref().is_some_and(|t| matches!(t, Ty::Fn(..)))
        {
            match want {
                Ty::List(_) if want.has_vars() => self.use_param(n, some_list())?,
                _ if want.has_vars() => self.count_param(n),
                _ => self.use_param(n, want.clone())?,
            }
            return Ok(name_read(n.into()));
        }
        if want.positions().is_some() && self.tuple_term_known(x) {
            let (e, ty) = self.tuple_term_for(x, Some(want))?;
            self.fill_holes(&e, &ty, want);
            return Ok(e);
        }
        let number = matches!(want, Ty::Num) || matches!(want, Ty::Opt(e) if **e == Ty::Num);
        Ok(match self.rhs(x, number)? {
            Rhs::Value(p) | Rhs::List(p) => p,
        })
    }

    /// The argument of a value parameter of type `want` next in `c` (`value_item`).
    pub(crate) fn value_next(&mut self, c: &mut Items, want: &Ty) -> Result<Pipe, String> {
        match c.next() {
            Some(x) => self.value_item(x, want),
            None => Err(format!("expected a value, found {}", self.tok(c.end))),
        }
    }

    /// The right side of an assignment that is no expression: a pipeline in parentheses,
    /// which gives a number where it ends in one (`(a | size)`), a value variable alone, or
    /// one step.
    pub(crate) fn rhs_step(&mut self, x: &Syn) -> Result<Rhs, String> {
        if let Some(pl) = x.paren().filter(|_| !self.is_call(x)) {
            let (stages, tail) = self.inside(|e| e.stages(Stages::of(pl), Vec::new()))?;
            let p = seq_of(stages);
            return Ok(match tail {
                Some(e) => Rhs::Value(number_seq(p, e)),
                None => Rhs::List(p),
            });
        }
        if let Node::Name(u) = &x.node
            && self.list_var_alone(u)
        {
            self.list_name(u)?;
            return Ok(Rhs::List(name_read(u.to_string())));
        }
        Ok(Rhs::List(self.stage(x)?))
    }

    /// Whether the name `n` alone on the right side of an assignment is a value variable: a
    /// name that is no variable, function or definition, or a parameter used as a list.
    fn list_var_alone(&self, n: &str) -> bool {
        match self.param(n) {
            Some(i) => self.params[i].ty.as_ref().is_some_and(Ty::is_list),
            None => !(self.defs.contains_key(n) || known_name(n) || resolve(n).is_some() || ["inf", "def", "extern"].contains(&n)),
        }
    }

    /// `n = e` for the global variable `n` that holds a number.
    fn assign_number(&mut self, n: &str, e: Pipe) -> Result<Pipe, String> {
        Ok(Pipe::assign(assignable(n)?, e))
    }

    /// `n:t = f`: the variable `n` bound to the function `f` of that type.
    fn typed_bind(&mut self, n: &str, t: &str, rhs: &Syn) -> Result<Pipe, String> {
        let ty = Ty::parse(t).ok().filter(Ty::is_function).ok_or_else(|| format!("{n}:{t} = ...: a function variable takes a function type, as in term->num or term->term"))?;
        self.no_macro_value(rhs, &format!("the function variable {n}"))?;
        let outer = std::mem::replace(&mut self.input, true);
        let f = self.fn_rhs(n, &ty, rhs);
        self.input = outer;
        let f = f?;
        self.bind_fn(n, f, ty)
    }

    /// The right side `x` of `n:t = ...`, a function of type `ty`.
    pub(crate) fn fn_rhs(&mut self, n: &str, ty: &Ty, x: &Syn) -> Result<Pipe, String> {
        if let Some(p) = self.tuple_index(x)? {
            return Ok(p);
        }
        if !ty.reads_input() {
            let outer = std::mem::replace(&mut self.input, false);
            let q = self.stage(x);
            self.input = outer;
            let q = q?;
            if super::flow::is_expr(&q) {
                let what = if super::ast::gives_text(&q) { "a text" } else { "a number" };
                return Err(format!("{n} holds {ty}; {} gives {what}, not a function value", stage(&q)));
            }
            let have = self.stage_ty(&q);
            if !have.fits(ty) {
                return Err(format!("{n} holds {ty}; {} is {have}", stage(&q)));
            }
            return Ok(q);
        }
        Ok(match ty.is_step() {
            true => {
                let q = self.stage(x)?;
                if let Pipe::Var(Slot::Param(i, m, _)) = &q
                    && self.params[*i].ty.is_none()
                {
                    self.use_param(&m.clone(), ty.clone())?;
                }
                if let Some(have) = self.known_stage_ty(&q).filter(|have| !have.fits(ty)) {
                    return Err(format!("{n} holds {ty}; {} is {have}", stage(&q)));
                }
                q
            }
            false if ty.params_of().1 == &Ty::Text => self.text_value(x)?,
            false => self.expr(x)?,
        })
    }

    /// The arguments of a call of the list function `s` after its name, as its parameters
    /// read them.
    fn call(&mut self, s: &'static Sig, c: &mut Items) -> Result<Pipe, String> {
        if s.gives_nothing() {
            let mut view = s.clone();
            let written = c.items.len() - c.k;
            if written < view.params.len() && view.params.iter().all(|p| p.rep == Rep::One) {
                view.params.truncate(written);
            }
            let args = self.args(&view, c)?;
            let args = args.into_iter().flat_map(|a| match a {
                Arg::Num(e) | Arg::Pipe(e) => vec![e],
                Arg::Pipes(ps) => ps,
                Arg::Hole => vec![],
            }).collect();
            return self.no_result(&s.full(), s, args);
        }
        self.open_args = (s.last.is_some() && !s.gives_nothing()).then_some(false);
        let args = self.args(s, c)?;
        if args.iter().any(|a| matches!(a, Arg::Hole)) {
            return self.partial(&s.full(), s, args, true);
        }
        let input = self.last_arg(s.last.as_ref().map(|l| &l.ty), c, true)?;
        if input.is_none() && !self.input && !s.gives_nothing() && s.last.is_some() {
            return self.partial(&s.full(), s, args, true);
        }
        let p = construct(&s.full(), args).ok_or_else(|| unimplemented(s))?;
        Ok(match input {
            Some(i) => {
                written_value(&i, &s.name, s)?;
                written_last(i, p)
            }
            None => p,
        })
    }

    /// The arguments of a call of `s` after its name: an expression argument (a number, a
    /// name, `!` and an argument, or one in parentheses), a name, or one item per pipeline.
    pub(crate) fn args(&mut self, s: &Sig, c: &mut Items) -> Result<Vec<Arg>, String> {
        let outer = self.input;
        let r = self.args_on(s, outer, c);
        self.input = outer;
        r
    }

    fn args_on(&mut self, s: &Sig, input: bool, c: &mut Items) -> Result<Vec<Arg>, String> {
        let holes = self.open_args.take();
        let f = s.name.as_str();
        // An `@inline` function's function parameter is put in place, not given a value.
        let into_macro = self.defs.get_full(&s.full()).is_some_and(|d| !d.run);
        let open = self.defs.get_full(&s.full()).and_then(|d| d.def.as_ref()).is_some_and(|d| d.open);
        let arity = || format!("{f} takes {}: {s}", s.arity());
        let mut args = Vec::new();
        for p in &s.params {
            let whole_value = matches!(p.ty, Ty::Fn(..)) && !p.ty.reads_input();
            self.input = !whole_value && (input || p.ty.reads_input());
            if let Some(lists) = holes
                && c.at_close()
                && p.rep == Rep::One
                && match &p.ty {
                    Ty::Any => false,
                    Ty::List(_) => lists,
                    _ => true,
                }
            {
                args.push(Arg::Hole);
                continue;
            }
            let whose = || format!("{f} takes {p}: {s}");
            if open && matches!(p.ty, Ty::Var(_))
                && let Some(x) = c.next()
            {
                args.push(Arg::Pipe(self.open_arg(x, input, &p.ty)?));
                continue;
            }
            if matches!(p.ty, Ty::Fn(..)) && !into_macro {
                for x in c.items[c.k..].iter().take(if p.rep == Rep::Many { usize::MAX } else { 1 }) {
                    self.no_macro_value(x, &whose())?;
                }
            }
            if matches!(p.ty, Ty::Fn(..)) && !p.ty.is_pipe() && p.rep == Rep::One
                && let Some(q) = self.function_name(c, &p.ty, &whose)?
            {
                args.push(if p.ty.is_step() { Arg::Pipe(q) } else { Arg::Num(q) });
                continue;
            }
            if whole_value && !c.at_close() {
                let q = self.stage_next(c)?;
                let have = self.stage_ty(&q);
                if !have.fits(&p.ty) {
                    return Err(format!("{}; {} is {have}", whose(), stage(&q)));
                }
                args.push(Arg::Pipe(q));
                continue;
            }
            if p.ty.is_step() && !p.ty.is_pipe() && !c.at_close() {
                let q = self.stage_next(c)?;
                if let Some(have) = self.known_stage_ty(&q).filter(|have| !have.fits(&p.ty)) {
                    return Err(format!("{}; {} is {have}", whose(), stage(&q)));
                }
                args.push(Arg::Pipe(q));
                continue;
            }
            args.push(match (&p.ty, p.rep) {
                (Ty::Any, _) => {
                    let mut xs = Vec::new();
                    while !c.at_close() {
                        xs.push(self.any_arg(c)?);
                    }
                    Arg::Pipes(xs)
                }
                (_, Rep::One) if c.at_close() => return Err(arity()),
                (t, _) if !matches!(t, Ty::Fn(..)) => Arg::Pipe(self.value_next(c, t)?),
                (t, _) if t.is_expr() => Arg::Num(self.expr_next(c)?),
                (t, _) if t.is_step() && matches!(c.peek().map(|x| &x.node), Some(Node::Num(_))) => return Err(arity()),
                (t, Rep::Many) if t.is_step() => {
                    let mut out = Vec::new();
                    while !c.at_close() {
                        out.push(self.stage_next(c)?);
                    }
                    Arg::Pipes(out)
                }
                (t, _) if t.is_step() => Arg::Pipe(self.stage_next(c)?),
                (t, _) if t.params_of().1 == &Ty::Text => match c.next() {
                    Some(x) => Arg::Num(self.text_value(x)?),
                    None => return Err(arity()),
                },
                _ => unreachable!("{s}"),
            });
        }
        if !c.at_close() && !(s.last.is_some() && self.last_next(c, !s.params.is_empty())) {
            return Err(arity());
        }
        Ok(args)
    }

    /// The argument `x` for a parameter (declared `ty`) of a function of the group read
    /// together whose head leaves its type open: its readings as a value, a step on the value
    /// a function is given and a function value (`ast::Choice`), on the previous step's output
    /// where `input`.
    fn open_arg(&mut self, x: &Syn, input: bool, ty: &Ty) -> Result<Pipe, String> {
        self.readings(On::Arg, 3, &mut |e: &mut Self, k| {
            e.input = match k {
                Choice::VALUE => input,
                Choice::STEP => true,
                _ => false,
            };
            if let Some(n) = x.name() {
                if let Some(i) = e.param(n) {
                    e.count_param(n);
                    return Ok(if k == Choice::VALUE { e.param_read(i, n) } else { param_var(i, n.into()) });
                }
                if k != Choice::VALUE && e.fn_var(n).is_some() {
                    return Ok(e.fn_read(n.into()));
                }
            }
            match k {
                Choice::VALUE => e.value_item(x, ty),
                Choice::STEP => e.inside(|e| e.item_steps(x)),
                _ => e.stage(x),
            }
        })
    }

    /// The item `x` read as a pipeline of one step, which may give a number or a text.
    fn item_steps(&mut self, x: &Syn) -> Result<Pipe, String> {
        let (stages, tail) = self.stages(Stages { first: std::slice::from_ref(x), rest: &[] }, Vec::new())?;
        Ok(match tail {
            Some(e) => number_seq(seq_of(stages), e),
            None => seq_of(stages),
        })
    }

    /// The item read in each of the `n` ways `read` reads it, as a `Choice` on `on` the
    /// check picks from: each from the state before; a parameter's uses kept where every
    /// reading read gives them alike, as the check of the one picked tells the rest. An error
    /// where no reading reads.
    pub(crate) fn readings(&mut self, on: On, n: usize, read: &mut dyn FnMut(&mut Self, usize) -> Result<Pipe, String>) -> Result<Pipe, String> {
        let (params, values, fns, holes) = (self.params.clone(), self.values.clone(), self.fns.clone(), self.holes.clone());
        let (input, text_tail, top, open_args) = (self.input, self.text_tail, self.top, self.open_args);
        let mut out = Vec::with_capacity(n);
        let mut read_by = Vec::new();
        for k in 0..n {
            (self.params, self.values, self.fns, self.holes) = (params.clone(), values.clone(), fns.clone(), holes.clone());
            (self.input, self.text_tail, self.top, self.open_args) = (input, text_tail, top, open_args);
            let r = read(self, k);
            if r.is_ok() {
                read_by.push((std::mem::take(&mut self.params), std::mem::take(&mut self.values), std::mem::take(&mut self.fns), std::mem::take(&mut self.holes)));
            }
            out.push(r);
        }
        (self.input, self.text_tail, self.top, self.open_args) = (input, text_tail, top, open_args);
        (self.params, self.values, self.fns, self.holes) = (params, values, fns, holes);
        if read_by.is_empty() {
            return Err(out.swap_remove(0).expect_err("an error"));
        }
        for (i, u) in self.params.iter_mut().enumerate() {
            let (first, rest) = read_by.split_first().expect("a reading");
            let p = &first.0[i];
            if rest.iter().all(|r| r.0[i].ty == p.ty && r.0[i].function == p.function) {
                (u.ty, u.function) = (p.ty.clone(), p.function);
            }
            u.uses = read_by.iter().map(|r| r.0[i].uses).max().unwrap_or(u.uses);
        }
        for (_, vs, fs, hs) in read_by {
            for v in vs {
                if !self.values.contains(&v) {
                    self.values.push(v);
                }
            }
            for f in fs {
                if !self.fns.iter().any(|(g, _)| *g == f.0) {
                    self.fns.push(f);
                }
            }
            for h in hs {
                if !self.holes.contains(&h) {
                    self.holes.push(h);
                }
            }
        }
        Ok(Pipe::Choice(Arc::new(Choice { on, readings: out, picked: super::ast::Cell::new() })))
    }

    /// Whether `n` names a function of the group read together whose head leaves types open
    /// (`Def::open`).
    pub(crate) fn open_def(&self, n: &str) -> bool {
        self.param(n).is_none() && self.defs.get(n).and_then(|d| d.def.as_ref()).is_some_and(|d| d.open)
    }

    /// An argument of type `any`: a string literal, a list value, a function value, or an
    /// expression. A function written alone that lacks at most its input is
    /// applied where it can be (the step has an input, or the function takes none), else it is
    /// a function value.
    fn any_arg(&mut self, c: &mut Items) -> Result<Pipe, String> {
        let Some(x) = c.next() else { return Err(format!("expected an expression, found {}", self.tok(c.end))) };
        // A macro that takes arguments is a function value alone, with or without an input.
        if !self.input || x.name().is_some_and(|n| self.param(n).is_none() && self.defs.get(n).is_some_and(|d| !d.run && !d.params.is_empty()) && !self.lacks_last(n)) {
            self.no_macro_value(x, "a value is printed")?;
        }
        if let Some(p) = self.tuple_index(x)? {
            return Ok(p);
        }
        if self.tuple_term_known(x) {
            return Ok(self.tuple_term(x)?.0);
        }
        let takes_input = |n: &str| get(n).is_some_and(|s| s.is_text() && s.last.is_some()) || self.text_def(n) && self.lacks_last(n);
        if self.text_item(x) && (self.input || !x.name().is_some_and(|n| self.param(n).is_none() && takes_input(n))) {
            return self.text_value(x);
        }
        if x.paren().is_some() && !self.rhs_number(x, true) {
            let p = self.stage(x)?;
            return Ok(p);
        }
        let n = match &x.node {
            Node::Str(t) => return Ok(Pipe::Text(t.to_string())),
            Node::Name(n) => *n,
            _ => return self.expr(x),
        };
        if self.list_value(n) {
            self.use_param(n, some_list())?;
            return Ok(name_read(n.into()));
        }
        if let Some(i) = self.param(n).filter(|i| self.params[*i].ty == Some(Ty::Text)) {
            self.use_param(n, Ty::Text)?;
            return Ok(self.param_read(i, n));
        }
        if self.param(n).is_none() && !self.value_var(n) && n != "inf" {
            if let Some(s) = self.bare_fn(n).filter(|s| self.input || s.last.is_none()) {
                if s.result == Ty::Text {
                    return Ok(Pipe::App(Fun::Builtin(super::names::builtin(n).expect("a function that gives a text is built in")), Vec::new().into()));
                }
                return if *s.result.inner() == Ty::Num { self.expr(x) } else { self.stage(x) };
            }
            if let Some(f) = self.function_value(n) {
                return Ok(f);
            }
        }
        self.expr(x)
    }

    /// The arguments of a call of the number function `s` after its name: names, and
    /// expressions up to `)`.
    fn number_call(&mut self, s: &'static Sig, c: &mut Items) -> Result<Pipe, String> {
        let outer = self.input;
        let r = self.number_call_on(s, outer, c);
        self.input = outer;
        r
    }

    fn number_call_on(&mut self, s: &'static Sig, input: bool, c: &mut Items) -> Result<Pipe, String> {
        let f = s.name.as_str();
        let mut args = Vec::new();
        for p in &s.params {
            self.input = input || matches!(p.ty, Ty::Fn(..));
            args.push(match &p.ty {
                _ if c.at_close() => return Err(format!("{f} takes {}: {s}", s.arity())),
                t if matches!(t, Ty::Fn(..)) && c.before_close() && c.peek().and_then(Syn::name).is_some_and(|n| self.param(n).is_some() || self.fn_var(n).is_some()) => {
                    let whose = || format!("{f} takes {p}: {s}");
                    match self.function_name(c, t, &whose)? {
                        Some(q) => Arg::Num(q),
                        None => Arg::Num(self.expr_next(c)?),
                    }
                }
                t if !matches!(t, Ty::Fn(..)) => Arg::Pipe(self.value_next(c, t)?),
                t if t.is_expr() => Arg::Num(self.expr_next(c)?),
                _ => Arg::Pipe(self.stage_next(c)?),
            });
        }
        self.input = input;
        if c.at_close() && !input && s.last.is_some() {
            return self.partial(&s.full(), s, args, true);
        }
        let e = construct(f, args).ok_or_else(|| unimplemented(s))?;
        if !c.at_close() {
            let input = s.last.as_ref().expect("a number function has an input");
            let loose = !s.params.is_empty() || !input.ty.is_list();
            if let Some(g) = self.last_arg(Some(&input.ty), c, loose)? {
                let Pipe::App(fun, args) = e else { unreachable!("a number function is applied") };
                return Ok(Pipe::App(fun, args.iter().cloned().chain([g]).collect()));
            }
            return Err(format!("{f} takes {}: {s}", s.arity()));
        }
        Ok(e)
    }

    pub(crate) fn expr_next(&mut self, c: &mut Items) -> Result<Pipe, String> {
        match c.next() {
            Some(x) => self.expr(x),
            None => Err(format!("expected an expression, found {}", self.tok(c.end))),
        }
    }


    /// The expression `x`.
    pub(crate) fn expr(&mut self, x: &Syn) -> Result<Pipe, String> {
        Ok(match &x.node {
            Node::Or(es) => op("||", es.iter().map(|e| self.expr(e)).collect::<Result<_, _>>()?),
            Node::And(es) => op("&&", es.iter().map(|e| self.expr(e)).collect::<Result<_, _>>()?),
            Node::Not(e) => op("!", vec![self.expr(e)?]),
            Node::Op(o, a, b) if ["==", "!="].contains(o) => {
                let a = self.value_item(a, &Ty::Var(ELEM))?;
                op(o, vec![a, self.value_item(b, &Ty::Var(ELEM))?])
            }
            Node::Op(o, a, b) => {
                let a = self.expr(a)?;
                op(o, vec![a, self.expr(b)?])
            }
            Node::Assign(..) => return Err(NO_ASSIGN.into()),
            _ => return self.atom(x),
        })
    }

    /// A number, a name, a call such as `(size (main R))` or `(any C)`, `( expr )` or a
    /// pipeline that ends in a number in parentheses.
    fn atom(&mut self, x: &Syn) -> Result<Pipe, String> {
        if x.tuple().is_some() {
            let (p, t) = self.tuple_literal(x, None)?;
            return Err(format!("{} gives {t}, not a number: read a position with (tuple.index i ...)", show(&p)));
        }
        if let Some(p) = self.tuple_index(x)? {
            return Ok(p);
        }
        match &x.node {
            Node::Num(n) => Ok(Pipe::Num(*n)),
            Node::Name(n) => self.name_atom(n),
            Node::Paren(_) => self.inside(|e| e.paren_atom(x)),
            _ => Err(format!("expected an expression, found {}", self.tok(x.at))),
        }
    }

    fn name_atom(&mut self, n: &str) -> Result<Pipe, String> {
        if let Some(i) = self.param(n) {
            self.use_param(n, Ty::Num)?;
            return Ok(self.param_read(i, n));
        }
        if self.value_var(n) {
            return Ok(name_read(n.into()));
        }
        if let Some(t) = self.fn_var(n) {
            return match t {
                _ if !self.number_fn_name(n) => Err(format!("{n} holds {t}, which gives a list, not a number")),
                _ => Ok(Pipe::Var(Slot::Local(n.into(), Holds::Fn(t)))),
            };
        }
        if let Some(p) = self.number_value(n)? {
            return Ok(p);
        }
        if self.open_def(n) {
            let def = self.defs[n].def.clone().unwrap();
            self.used.push(n.into());
            if self.defs[n].params.is_empty() {
                return Ok(self.lone(Call::bare(&def), &def.sig));
            }
            let s = self.sig_named(n);
            if let Some(p) = self.bare_partial(n, s, false)? {
                return Ok(p);
            }
        }
        if self.number_def(n) && (self.defs[n].params.is_empty() || self.lacks_last(n)) {
            self.used.push(n.into());
            let def = self.defs[n].def.clone().unwrap();
            return Ok(Call::bare(&def));
        }
        if self.defs.get(n).is_some_and(|d| d.run) {
            return Err(format!("{n} gives a list, not a number: {}; an expression reads variables and number functions", self.sig_named(n)));
        }
        if let Some(t) = self.tuple_var(n) {
            return Err(format!("{n} holds {t}, not a number: read a position with (tuple.index i {n})"));
        }
        name_expr(n)
    }

    /// The function value the function `n` that gives a number is where it is written alone and
    /// cannot be applied: it lacks other parameters, or the step has no previous step's output,
    /// whose last parameter the previous step's output fills where there is one; `None` where
    /// it is applied, or `n` names no such function.
    fn number_value(&mut self, n: &str) -> Result<Option<Pipe>, String> {
        let (s, builtin) = match get(n) {
            Some(s) if (s.is_number() || s.gives_var()) && s.last.is_some() => (s, true),
            Some(_) => return Ok(None),
            None if self.number_def(n) => (self.sig_named(n), false),
            None => return Ok(None),
        };
        let lacks = match builtin {
            true => s.required(),
            false => !(self.defs[n].params.is_empty() || self.lacks_last(n)),
        };
        if self.input && !lacks || s.last.is_none() {
            return Ok(None);
        }
        let full = match builtin {
            true => s.full(),
            false => n.to_string(),
        };
        let args = s.params.iter().map(|_| Arg::Hole).collect();
        self.partial(&full, s, args, builtin).map(Some)
    }

    /// Parentheses in an expression: a function value applied to a list, a call of a number
    /// function, a pipeline that ends in a number, or an expression.
    fn paren_atom(&mut self, x: &Syn) -> Result<Pipe, String> {
        let pl = x.paren().expect("no tuple");
        let Some(st) = x.head_stage() else { return self.number_pipe(pl) };
        let head = &st.items[0];
        if let Some(k) = head.name() {
            let whole_value = |t: &Ty| matches!(t, Ty::Fn(..)) && !t.on_step_value();
            if st.items.len() > 1 {
                let f = match self.param(k) {
                    Some(i) => self.params[i].ty.clone().filter(whole_value).map(|t| (param_var(i, k.into()), t)),
                    None => self.fn_var(k).filter(whole_value).map(|t| (self.fn_read(k.into()), t)),
                };
                if let Some((f, t)) = f {
                    self.use_param(k, t.clone())?;
                    let mut c = Items::of(x);
                    let e = self.value_call(f, Some(t), &mut c)?;
                    if !matches!(&e, Pipe::Apply(a) if a.gives() == Ty::Num) {
                        return Err(format!("{} gives {}, not a number", show(&e), self.stage_ty(&e)));
                    }
                    return Ok(e);
                }
            }
            // `(pred t)`: a function value applied to a list.
            if (self.param(k).is_some_and(|i| self.params[i].ty.is_none()) || self.number_fn_name(k))
                && st.items.len() == 2
                && match &st.items[1].node {
                    Node::Name(g) => self.input_name(g, false),
                    Node::Paren(_) | Node::Tuple(_) => true,
                    _ => false,
                }
            {
                let (f, a) = match self.param(k) {
                    Some(i) => {
                        let a = match &self.params[i].ty {
                            Some(t) => t.params_of().0.first().map_or(Ty::Any, |a| (*a).clone()),
                            None => {
                                self.use_param(k, Ty::func(Ty::Var(ELEM), Ty::Num))?;
                                Ty::Var(ELEM)
                            }
                        };
                        self.count_param(k);
                        (param_var(i, k.into()), a)
                    }
                    None => (self.fn_read(k.into()), self.fn_var(k).and_then(|t| t.params_of().0.first().map(|a| (*a).clone())).unwrap_or(Ty::Any)),
                };
                let input = self.value_item(&st.items[1], &a)?;
                return Ok(number_seq(input, f));
            }
            if let Some(s) = get(k).filter(|s| (s.is_number() || s.gives_var() && s.last.is_some()) && (st.items.len() > 1 || !s.params.is_empty())) {
                let mut c = Items::of(x);
                let e = self.number_call(s, &mut c)?;
                self.close(&c)?;
                return Ok(e);
            }
            if self.open_def(k) && (st.items.len() > 1 || !self.defs[k].params.is_empty()) {
                let mut c = Items::of(x);
                let e = self.def_call(k, &mut c)?;
                self.close(&c)?;
                return Ok(e);
            }
            if self.number_def(k) && (st.items.len() > 1 || !self.defs[k].params.is_empty()) {
                let mut c = Items::of(x);
                let e = self.value_def_call(k, &mut c)?;
                self.close(&c)?;
                return Ok(e);
            }
            if st.items.len() > 1 && self.is_call(x) && !self.number_step_name(k) {
                return Err(match self.defs.get(k) {
                    Some(_) if self.param(k).is_none() => format!("{k} gives a list, not a number: {}; an expression reads variables and number functions", self.sig_named(k)),
                    _ => self.name_atom(k).err().unwrap_or_else(|| format!("expected ), found {}", self.tok(st.items[1].at))),
                });
            }
        }
        let e = self.expr(head)?;
        if let Some(y) = st.items.get(1) {
            return Err(format!("expected ), found {}", self.tok(y.at)));
        }
        Ok(e)
    }

    /// A pipeline that ends with a step that gives a number, in parentheses (`(lowbits |
    /// size)`).
    fn number_pipe(&mut self, pl: &Pipeline) -> Result<Pipe, String> {
        let (stages, tail) = self.stages(Stages::of(pl), Vec::new())?;
        let value = matches!(stages.last(), Some(Pipe::Var(Slot::Local(_, Holds::Value)) | Pipe::Index(..)));
        let p = seq_of(stages);
        match tail {
            Some(e) => Ok(number_seq(p, e)),
            None if value => Ok(p),
            None => Err(format!("({}) gives a list, not a number: end it with a step that gives a number, as in (a | size)", show(&p))),
        }
    }

    /// A call of the function `n` defined with parameters, after its name: a call of a
    /// `def` with the name arguments in place in its body, or an `@inline` body with all
    /// arguments in place.
    pub(crate) fn def_call(&mut self, n: &str, c: &mut Items) -> Result<Pipe, String> {
        let defs = self.defs;
        let d = &defs[n];
        let sig = self.sig_named(n);
        if sig.gives_nothing() {
            let all: Vec<Param> = sig.params.iter().chain(&sig.last).cloned().collect();
            let mut view = def_sig(n, &all[..(c.items.len() - c.k).min(all.len())]);
            view.last = None;
            let args = self.args(&view, c)?.into_iter().flat_map(|a| match a {
                Arg::Num(e) | Arg::Pipe(e) => vec![e],
                Arg::Pipes(ps) => ps,
                Arg::Hole => vec![],
            }).collect();
            return self.no_result(n, sig, args);
        }
        // `(main NAME)` reads NAME as a list variable, also one nothing binds, for the checks to
        // report.
        if let (Some(_), true, Some(Syn { node: Node::Name(g), .. })) = (&d.input, d.params.is_empty(), c.peek())
            && c.before_close()
            && !self.defs.contains_key(*g)
        {
            c.k += 1;
            self.list_name(g)?;
            self.used.push(n.to_string());
            return self.call_of(n, Vec::new(), Some(name_read(g.to_string())));
        }
        let takes_input = d.input.is_some() || d.def.as_ref().is_some_and(|d| d.input.is_some());
        if d.params.is_empty() && !self.last_next(c, takes_input) {
            return Err(format!("{n} takes {}: {sig}", sig.arity()));
        }
        let reading = &d.reading;
        self.open_args = d.def.is_some().then_some(true);
        let args = match d.params.is_empty() && takes_input {
            true => Vec::new(),
            false => self.args(reading, c).map_err(|e| e.replace(&reading.to_string(), &sig.to_string()).replace(&format!("{n} takes {}", reading.arity()), &format!("{n} takes {}", sig.arity())))?,
        };
        self.open_args = None;
        if args.iter().any(|a| matches!(a, Arg::Hole)) {
            return self.partial(n, &sig, args, false);
        }
        let input = self.last_arg(sig.last.as_ref().map(|l| &l.ty), c, !d.params.is_empty() || takes_input)?;
        if input.is_none() && !self.input && d.def.as_ref().is_some_and(|d| d.step() && d.value.is_none() && d.gives().is_none()) && !args.is_empty() {
            return self.partial(n, &sig, args, false);
        }
        self.used.push(n.to_string());
        if d.input.is_some() {
            return self.call_of(n, args, input);
        }
        let call = self.call_of(n, args, None)?;
        let step = d.def.as_ref().is_none_or(|d| d.step());
        match input {
            _ if d.def.as_ref().is_some_and(|d| d.value.is_some()) => Err(format!("{n} gives a number, not a list: {sig}; a step calls a function that gives a list")),
            Some(i) if step => {
                written_value(&i, n, sig)?;
                Ok(written_last(i, call))
            }
            Some(_) => Err(format!("{n} takes {}: {sig}", sig.arity())),
            None => Ok(call),
        }
    }

    /// The arguments of a call of the function `n` defined whose body gives a number or a
    /// text, after its name, and its last parameter when written; a last value parameter not
    /// written is filled by the previous step's output.
    fn value_def_call(&mut self, n: &str, c: &mut Items) -> Result<Pipe, String> {
        let defs = self.defs;
        let d = &defs[n];
        let sig = self.sig_named(n);
        let last_left = d.def.as_ref().is_some_and(|f| !f.step()) && d.params.last().is_some_and(|p| !matches!(p.ty, Ty::Fn(..))) && c.items.len() - c.k + 1 == d.params.len();
        let shorter;
        let reading = match last_left {
            true => {
                shorter = def_sig(n, &d.params[..d.params.len() - 1]);
                &shorter
            }
            false => &d.reading,
        };
        let args = self.args(reading, c).map_err(|e| e.replace(&reading.to_string(), &sig.to_string()).replace(&format!("{n} takes {}", reading.arity()), &format!("{n} takes {}", sig.arity())))?;
        let step = d.def.as_ref().is_none_or(|d| d.step());
        let input = match step {
            true => self.last_arg(sig.last.as_ref().map(|l| &l.ty), c, !d.params.is_empty())?,
            false => None,
        };
        if !self.input && sig.last.is_some() && if step { input.is_none() } else { last_left } {
            return self.partial(n, sig, args, false);
        }
        self.used.push(n.to_string());
        let Pipe::App(f, args) = self.call_of(n, args, None)? else { unreachable!("a function whose body is an expression is a def") };
        Ok(Pipe::App(f, args.iter().cloned().chain(input).collect()))
    }
}

/// What a call of `s` gives on a value of type `ty` fed to its last parameter: its result, or
/// for a result of the type variable that parameter is or holds the value's type.
fn given_result(s: &Sig, ty: &Ty) -> Ty {
    let last = s.last.as_ref().map(|i| match &i.ty {
        Ty::Opt(x) => (**x).clone(),
        t => t.clone(),
    });
    match (&s.result, last) {
        (Ty::Var(k), Some(Ty::Var(j))) if *k == j => ty.clone(),
        (r, _) => r.clone(),
    }
}

/// What the step `p` gives by the declaration of the function it calls, where that has no
/// type variables: a call, or steps that end in one.
fn declared_result(p: &Pipe) -> Option<Ty> {
    let t = match p {
        Pipe::App(Fun::Builtin(b), _) => b.sig.result.clone(),
        Pipe::App(Fun::Def(c), _) => c.def.result().clone(),
        Pipe::Seq(ps) => return ps.iter().rev().find(|q| !super::ast::passes_on(q)).and_then(declared_result),
        _ => return None,
    };
    (!t.has_vars()).then_some(t)
}

/// The type of the function value the step `p` gives: an application, a call of a `def` that
/// gives one, or steps that end in one.
pub(crate) fn gives_fn(p: &Pipe) -> Option<Ty> {
    let t = match p {
        Pipe::Apply(a) => a.gives(),
        Pipe::App(Fun::Def(c), _) => c.def.gives().cloned()?,
        Pipe::Seq(ps) => return ps.iter().rev().find(|q| !super::ast::passes_on(q)).and_then(gives_fn),
        _ => return None,
    };
    matches!(t, Ty::Fn(..)).then_some(t)
}

/// `gives_fn` with the types the check gave the function values partly applied.
pub(crate) fn shown_fn(p: &Pipe) -> Option<Ty> {
    match p {
        Pipe::Apply(a) => Some(a.shown_ty()).filter(|t| matches!(t, Ty::Fn(..))),
        Pipe::Seq(ps) => ps.iter().rev().find(|q| !super::ast::passes_on(q)).and_then(shown_fn),
        p => gives_fn(p),
    }
}

/// What the step `p`, which gives a function value, gives, for errors: `f1 got 2 of its 3
/// arguments, so it gives pipe->[term]`, `(mk 3) gives num->num`.
pub(crate) fn says_fn(p: &Pipe) -> String {
    match p {
        Pipe::Seq(ps) => ps.iter().rev().find(|q| !super::ast::passes_on(q)).map_or_else(String::new, says_fn),
        Pipe::Apply(a) if a.unfilled() => format!("{} gives {} here", a.name(), a.gives()),
        Pipe::Apply(a) if a.holes.len() > usize::from(a.takes_input) => format!("{} {}, so it gives {}", a.name(), a.got(), a.gives()),
        p => format!("{} gives {}", stage(p), gives_fn(p).map_or_else(String::new, |t| t.to_string())),
    }
}

/// Whether the number `e` is a function applied to the previous step's output: a built-in, a `def` or
/// a function variable, maybe the first operand of an operator.
fn named_number(e: &Pipe) -> bool {
    match e {
        Pipe::App(Fun::Builtin(b), _) => b.sig.is_number(),
        Pipe::App(Fun::Def(c), _) => c.def.value.is_some(),
        Pipe::Var(Slot::Local(_, Holds::Fn(_))) => true,
        _ => false,
    }
}

/// The error for the number `e` where a pipeline that gives a list is taken.
fn not_list(e: &Pipe) -> String {
    match e {
        Pipe::App(Fun::Builtin(b), _) if b.sig.is_number() => not_a_step(b.sig),
        Pipe::App(Fun::Builtin(b), _) if b.sig.is_text() => text_step(b.sig),
        Pipe::App(Fun::Def(c), _) if c.def.value.is_some() => format!("{} gives a number, not a list: {}; a step calls a function that gives a list", c.def.name, sig_of(&c.def)),
        Pipe::Var(Slot::Local(n, Holds::Fn(t))) => format!("{n} gives a number, not a list: it holds {t}; a step calls a function that gives a list"),
        Pipe::App(Fun::Op(..), args) if args.first().is_some_and(named_number) => not_list(&args[0]),
        Pipe::Num(n) => format!("expected a pass or (, found {}", show_expr(&Pipe::Num(*n), 7)),
        e => format!("{} gives a number, not a list: a pipeline that ends in a number goes where a number does, as in x = (a | size)", piped(e).unwrap_or_else(|| show_expr(e, 1))),
    }
}

/// The variable `n` names, where an assignment to it is allowed.
fn assignable(n: &str) -> Result<usize, String> {
    if let Some(i) = var_index(n) {
        return Ok(i);
    }
    Err(if let Some(s) = get(n).filter(|s| s.is_number()) {
        format!("{n} is computed from the list and cannot be assigned: {s}")
    } else if let Some(s) = get(n) {
        format!("{n} is a function and cannot be assigned: {s}")
    } else {
        super::warn::unknown(format!("unknown variable {n}"), n, super::vars::var_names())
    })
}

pub(crate) fn known_name(n: &str) -> bool {
    var_index(n).is_some() || get(n).is_some() || super::names::defined(n).is_ok_and(|f| super::vars::rust_index(&f).is_some())
}

/// `p` on the list value `input` instead of the previous step's output (`(f g)`, `g | f`).
pub(crate) fn explicit(input: Pipe, p: Pipe) -> Pipe {
    Pipe::Seq(vec![input, p])
}

/// The call `p` with its last parameter written as `input`. The other arguments read the
/// previous step's output, never `input`: where one of them reads it, `input` is kept as the
/// last argument; else the call is `input | p`, which is the same.
pub(crate) fn written_last(input: Pipe, p: Pipe) -> Pipe {
    let Pipe::App(f, args) = &p else { return explicit(input, p) };
    let params = match f {
        Fun::Builtin(b) if b.last_at(args).is_none() && b.sig.last.is_some() && b.sig.params.iter().all(|q| q.rep == Rep::One) => &b.sig.params,
        Fun::Def(c) if c.def.sig.last.as_ref().is_some_and(|i| !matches!(i.ty, Ty::Fn(..))) && args.len() == c.def.sig.params.len() => &c.def.sig.params,
        _ => return explicit(input, p),
    };
    // A call of a function of the group read together stays an argument, which the check
    // tells gives a value.
    let open = matches!(&input, Pipe::App(Fun::Def(c), _) if c.def.open);
    if !open && !super::check::reads_beside(args, params) {
        return explicit(input, p);
    }
    Pipe::App(f.clone(), args.iter().cloned().chain([input]).collect::<Vec<_>>().into())
}

/// An error where `p`, written as the last parameter of `f` (signature `s`), gives no value.
fn written_value(p: &Pipe, f: &str, s: &Sig) -> Result<(), String> {
    let takes = || s.last.as_ref().map_or_else(String::new, |i| i.to_string());
    if let Pipe::FnValue(g) = p
        && let Some(n) = super::ast::no_value_of(g)
    {
        return Err(format!("{n} is a function value only an any position takes, where {f} takes {}", takes()));
    }
    match super::ast::no_value_of(p) {
        Some(g) => Err(format!("{g} gives no value, where {f} takes {}", takes())),
        None => Ok(()),
    }
}

/// The error for a function that gives a text written as a step.
fn text_step(s: &Sig) -> String {
    format!("{} gives a text, not a list: {s}", s.name)
}

/// The error for a number function written as a step.
fn not_a_step(s: &Sig) -> String {
    format!("{} gives a number, not a list: {s}; a step calls a function that gives a list", s.name)
}

/// The step a name written alone is: a function called without arguments.
fn bare(n: &str) -> Result<Pipe, String> {
    if let Some(s) = get(n) {
        return match s {
            _ if s.is_number() => Err(not_a_step(s)),
            _ if s.is_text() => Err(text_step(s)),
            _ if s.from_text() => Err(format!("{n} takes a text: ({n} \"x + y\"); {s}")),
            _ if s.required() => Err(format!("{n} needs parentheses: ({n} ...); {s}")),
            _ => construct(n, Vec::new()).ok_or_else(|| unimplemented(s)),
        };
    }
    Err(match n {
        _ if n == "extern" => NO_EXTERN.into(),
        _ if var_index(n).is_some() => format!("{n} is a variable, not a step: assign it with {n} = VALUE, or read it in an expression"),
        _ => super::warn::unknown(format!("unknown pass {n}"), n, step_names()),
    })
}

/// The assignment `name = val`, a `--passes` item `name=val`.
pub fn parse_assign(name: &str, val: &str) -> Result<Pipe, String> {
    parse_assign_on(name, val, &super::source::prelude(), &TopNames { value: true, ..Default::default() }, &mut Vec::new())
}

/// `parse_assign` as a top-level item of a program: the names of `defs` and the local
/// variables of the statements before (`top`) are known, and the step has an input only
/// where one of them gave a value. The names of the functions it calls are added to `used`.
pub(crate) fn parse_assign_on(name: &str, val: &str, defs: &Defs, top: &TopNames, used: &mut Vec<String>) -> Result<Pipe, String> {
    let go = || {
        assignable(name)?;
        let toks = lex(val)?;
        let rhs = super::reader::value(&toks)?;
        let mut p = Elab::new(&toks, defs);
        p.values = top.values.clone();
        p.fns = top.fns.clone();
        p.input = top.value;
        p.top = true;
        let a = p.assign(name, &rhs)?;
        Ok::<_, String>((a, p.used))
    };
    let (a, names) = super::names::checked(go)?;
    used.extend(names);
    Ok(a)
}

/// The top-level statement `s` of a program: its steps, each with what it gives; `top` the
/// local variables the statements before bound, to which it adds its own.
/// `toks`: `s` lexed, or `None` to lex it here.
pub(crate) fn parse_statement(s: &str, toks: Option<&[Tok]>, defs: &Defs, top: &mut TopNames, used: &mut Vec<String>) -> Result<Vec<Top>, String> {
    let lexed;
    let toks = match toks {
        Some(t) => t,
        None => {
            lexed = lex(s)?;
            &lexed
        }
    };
    let go = || {
        let pl = super::reader::statement(toks)?;
        let mut p = Elab::new(toks, defs);
        p.values = top.values.clone();
        p.fns = top.fns.clone();
        p.input = top.value;
        p.top = true;
        let tops = p.statement(&pl)?;
        Ok::<_, String>((tops, p.used, p.values, p.fns))
    };
    let (tops, names, values, fns) = super::names::checked(go)?;
    used.extend(names);
    let value = top.value || tops.iter().any(|t| matches!(t.gives, Gives::List) && starts_with_value(&t.pipe));
    let (mut types, mut input) = (std::mem::take(&mut top.types), top.input.take().unwrap_or(Ty::Nothing));
    super::flow::top_types(&mut types, &mut input, &tops);
    let input = (input != Ty::Nothing).then_some(input);
    *top = TopNames { values, types, input, fns, value };
    Ok(tops)
}

/// Parses `s` in the pipeline language.
#[cfg(test)]
pub fn parse(s: &str) -> Result<Pipe, String> {
    parse_with(s, &super::source::prelude(), &mut Vec::new())
}

/// Parses `s`, where the names of `defs` stand for their pipelines; the names expanded are
/// added to `used`.
#[cfg(test)]
pub fn parse_with(s: &str, defs: &Defs, used: &mut Vec<String>) -> Result<Pipe, String> {
    parse_on(s, defs, used, Ty::list(Ty::term()))
}

/// `parse_with` for a pipeline whose input is `input`: a list, or one term.
#[cfg(test)]
pub(crate) fn parse_on(s: &str, defs: &Defs, used: &mut Vec<String>, input: Ty) -> Result<Pipe, String> {
    let go = || {
        let toks = lex(s)?;
        let pl = super::reader::statement(&toks)?;
        let mut p = Elab::new(&toks, defs);
        p.top = true;
        let pipe = p.pipe(Stages::of(&pl))?;
        super::flow::check_on(&pipe, &input)?;
        Ok::<_, String>((pipe, p.used))
    };
    let (pipe, names) = super::names::checked(go)?;
    used.extend(names);
    Ok(pipe)
}
