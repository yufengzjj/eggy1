//! Elaboration: the syntax tree (`syntax`) of a pipeline, a statement, an assignment or a
//! definition made into `ast::Pipe`. Names are resolved by what they name, and each position
//! is read by whether its type is a function type (`reading_of`, `tenon-lang/docs/evaluation.md`):
//! a value, a step, or a function value.

use super::ast::Lit;
use super::ast::{Apply, Cell, Choice, Fun, Head, Holds, On, Pipe, Slot, stage, starts_with_value};
use crate::host::builtins::names;
use crate::parse::names::{get, step as resolve};
use super::defs::{Call, Defs, Named, def_sig};
use super::infer::ParamUse;
use crate::parse::lexer::{NO_EXTERN, Token, lex, show_tok};
use crate::parse::reader::NO_ASSIGN;
use crate::sym::{Full, Name, Sym};
use crate::interp::run::{Gives, Top};
use crate::parse::syntax::{Lhs, Node, Pipeline, Stage, Syn};
use crate::types::tuples::Wanted;
use crate::types::{Param, Rep, Sig, Ty};
use crate::interp::vars::var_index;
use std::rc::Rc;
use std::sync::Arc;

const NO_IMPORT: &str = "(import \"PATH\") is a top-level item of a program, not a step";

/// An argument of a call, as its parameter's type reads it.
#[derive(Clone)]
pub(crate) enum Arg {
    Pipe(Pipe),
    Pipes(Vec<Pipe>),
    /// A parameter not written, which the function value of the call takes.
    Hole,
}

/// How an argument for a parameter of type `t` is read (`Choice`): a value, unless `t` is a
/// function type: a step on the value it is given where it takes one value and gives no
/// function, else a function value. A type variable is no function.
pub(crate) fn reading_of(t: &Ty) -> usize {
    match t {
        t if t.reads_given() => Choice::STEP,
        Ty::Fn(..) => Choice::WHOLE,
        _ => Choice::VALUE,
    }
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

    /// No arguments: the call of a name written alone.
    pub(crate) fn none() -> Items<'s> {
        Items { items: &[], k: 0, end: usize::MAX }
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
pub(crate) fn construct(b: Option<crate::host::builtins::BuiltinRef>, args: Vec<Arg>) -> Option<Pipe> {
    let b = b.filter(|b| !matches!(b.imp, crate::host::builtins::Impl::Missing))?;
    let mut out = Vec::with_capacity(args.len());
    for a in args {
        match a {
            Arg::Pipe(e) => out.push(e),
            Arg::Pipes(ps) => out.extend(ps),
            Arg::Hole => {}
        }
    }
    Some(Pipe::App(Fun::Builtin(b), out.into()))
}


/// The variable that stands for a type elaboration leaves to the check; `ELEM - k` are more
/// such variables, apart from it.
pub(crate) const ELEM: u32 = u32::MAX;

/// A value of a type the check gives (`ELEM`).
pub(crate) fn some_value() -> Ty {
    Ty::Var(ELEM)
}

/// A function of one parameter whose types the check gives.
pub(crate) fn some_fn() -> Ty {
    Ty::func(Ty::Var(ELEM), Ty::Var(ELEM - 1))
}

/// The value variable `n` read: its value.
pub(crate) fn list(n: Name) -> Pipe {
    Pipe::Var(Slot::Local(n, Holds::Value))
}

/// The name `n` written where a value is read: the global variable `n` where there is one,
/// else the value variable or parameter `n`.
pub(crate) fn name_read(n: Sym) -> Pipe {
    match var_index(n) {
        Some(i) => Pipe::global(i),
        None => list(n.into()),
    }
}

fn param_var(i: usize, n: Sym) -> Pipe {
    Pipe::Var(Slot::Param(i, n.into(), super::ast::Cell::new()))
}

fn unimplemented(s: &Sig) -> String {
    format!("{s} is declared but nothing implements it")
}

/// The expression a name that names no function stands for: a variable.
fn name_expr(n: Sym) -> Result<Pipe, String> {
    if let Some(i) = var_index(n) {
        Ok(Pipe::global(i))
    } else {
        let vars = crate::interp::vars::var_names();
        Err(super::warn::unknown(format!("unknown name {n}"), &n, names().chain(vars)))
    }
}


pub(crate) fn seq_of(mut stages: Vec<Pipe>) -> Pipe {
    if stages.len() == 1 { stages.pop().unwrap() } else { Pipe::Seq(stages.into()) }
}
/// The function variables bound so far and their types, in order; a name bound again is in it
/// again.
#[derive(Clone, Default)]
pub(crate) struct FnVars {
    list: Vec<(Sym, Ty)>,
    at: crate::hash::FastMap<Sym, Vec<usize>>,
}

impl PartialEq for FnVars {
    fn eq(&self, other: &Self) -> bool {
        self.list == other.list
    }
}

/// The names in scope while an item is read, which reading an argument starts from: the value
/// and function variables by how many there are and the number of the last one pushed
/// (`Elab::value_ids`), since they are only pushed and cut back.
#[derive(Clone)]
struct Scope {
    params: Vec<ParamUse>,
    values: (usize, u64),
    fns: (usize, u64),
    holes: Vec<Sym>,
}

/// What reading an item added to the scope it started from: the parameters and holes as they
/// are after it, and the value and function variables pushed, with their numbers.
#[derive(Clone)]
struct Added {
    params: Vec<ParamUse>,
    values: Vec<(Sym, u64)>,
    fns: Vec<((Sym, Ty), u64)>,
    holes: Vec<Sym>,
}

/// An argument read (`Elab::open_arg`), or the steps after a call of the group read with the
/// previous step's output (`Elab::stages_on`): the scope it started from and what it added to
/// it, the names it added to `used` (once each) and to `dropped`, and what it read.
struct ArgRead {
    from: Scope,
    to: Added,
    used: Vec<Sym>,
    dropped: Vec<Sym>,
    read: Result<Pipe, String>,
}

/// What reading an argument depends on besides the scope: the item, whether the call has the
/// previous step's output, and `has_previous`, `separate`, `top`, `body`, `open_args`,
/// `earlier_fns`.
type ArgKey = (usize, [bool; 6], usize);

/// What reading the steps after a call depends on besides the scope: the first of them, how many
/// there are, and `separate`, `top`, `body`, `open_args`, `earlier_fns`.
type RestKey = (usize, usize, [bool; 4], usize);

impl FnVars {
    pub(crate) fn push(&mut self, f: (Sym, Ty)) {
        self.at.entry(f.0).or_default().push(self.list.len());
        self.list.push(f);
    }

    pub(crate) fn truncate(&mut self, n: usize) {
        while self.list.len() > n {
            let (f, _) = self.list.pop().expect("a function variable");
            let at = self.at.get_mut(&f).expect("a function variable's places");
            at.pop();
            if at.is_empty() {
                self.at.remove(&f);
            }
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.list.len()
    }

    pub(crate) fn iter(&self) -> std::slice::Iter<'_, (Sym, Ty)> {
        self.list.iter()
    }

    /// The type of the last binding of `f` among the first `before`.
    pub(crate) fn latest(&self, f: Sym, before: usize) -> Option<&Ty> {
        let at = self.at.get(&f)?;
        let k = at.partition_point(|&i| i < before);
        k.checked_sub(1).map(|k| &self.list[at[k]].1)
    }
}

impl IntoIterator for FnVars {
    type Item = (Sym, Ty);
    type IntoIter = std::vec::IntoIter<(Sym, Ty)>;
    fn into_iter(self) -> Self::IntoIter {
        self.list.into_iter()
    }
}

pub(crate) struct Elab<'a> {
    pub(crate) toks: &'a [Token<'a>],
    /// The text `toks` are lexed from.
    pub(crate) src: &'a str,
    pub(crate) defs: &'a Defs,
    /// The names of `defs` expanded.
    pub(crate) used: Vec<Sym>,
    pub(crate) params: Vec<ParamUse>,
    /// The value variables bound so far in the text, which a name reads as its value; the
    /// check gives each its type.
    pub(crate) values: crate::hash::ListSet<Sym>,
    /// The function variables bound so far in the text (`f:num->num = inc`) and their types.
    pub(crate) fns: FnVars,
    /// How many of `fns` the top-level items before bound, which a later item replaces only
    /// with a function value of the same type.
    pub(crate) earlier_fns: usize,
    /// The parameters without a type written alone in a position of a tuple, whose type the
    /// tuple's takes once the parameter's other uses give it.
    pub(crate) holes: Vec<Sym>,
    /// The step read has a previous output: not at the top level of a program before a step gives a
    /// value. A function that gives a number written alone is applied to it only then.
    pub(crate) has_previous: bool,
    /// The steps of a `@junction` or `@convert` body read for its signature: an `@inline` call's
    /// steps stay one step.
    pub(crate) separate: bool,
    /// Reading the top level of a statement, outside parentheses.
    pub(crate) top: bool,
    /// Reading the body of a function that runs on its own, which starts with no previous
    /// step's output.
    pub(crate) body: bool,
    /// The arguments of the call read next may leave parameters to the function value it
    /// gives (`Arg::Hole`).
    pub(crate) open_args: bool,
    /// The names the assignments of the item read bind, anywhere in it: a name that names
    /// nothing else is a local variable only where one of them binds it.
    pub(crate) assigned: Vec<Sym>,
    /// The value variables the branches of a `case` read so far bound and then left: the step
    /// the case is in binds them in the run (`stage`).
    pub(crate) dropped: Vec<Sym>,
    /// What the steps read so far give.
    pub(crate) kinds: super::check::Previous,
    /// The arguments of calls of the group read together read so far, by `ArgKey`: an argument
    /// read again from the same scope (a reading of the argument around it) takes them.
    args_read: crate::hash::FastMap<ArgKey, Vec<ArgRead>>,
    /// The steps after calls of the group read with the previous step's output, by `RestKey`:
    /// read again from the same scope (the reading of the call before them), they are the same
    /// node.
    rests_read: crate::hash::FastMap<RestKey, Vec<ArgRead>>,
    /// A number for each of the last `value_ids.len()` of `values` and `fn_ids.len()` of `fns`,
    /// from `pushes`: those this reading pushed, which a reading of an item cuts back.
    value_ids: Vec<u64>,
    fn_ids: Vec<u64>,
    pushes: u64,
}

/// The local variables the top-level statements of a program bound so far, which the later
/// ones read.
#[derive(Clone, Default)]
pub(crate) struct TopNames {
    values: crate::hash::ListSet<Sym>,
    /// The types of the value variables by the check of the statements before.
    pub(crate) types: Vec<(Name, Ty)>,
    /// The type of the value the statements before give; `None` before one gives one.
    pub(crate) previous: Option<Ty>,
    fns: FnVars,
    /// A statement gave a value, which the later ones are given.
    pub(crate) value: bool,
    /// The sequence the statements are steps of (`Top::seq`).
    pub(crate) seq: usize,
}

impl TopNames {
    /// The start of the sequence `seq`: no local variables and no previous output.
    pub(crate) fn start(seq: usize) -> TopNames {
        TopNames { seq, ..TopNames::default() }
    }

    /// Whether `n` is a value variable of the statements so far.
    pub(crate) fn has_value(&self, n: Sym) -> bool {
        self.values.has(&n)
    }

    /// The local variables of the statements so far, each with whether it is a function variable.
    pub(crate) fn names(&self) -> Vec<(Sym, bool)> {
        let values = self.values.iter().map(|n| (*n, false));
        values.chain(self.fns.iter().map(|(n, _)| (*n, true))).collect()
    }

    /// The type of the function variable `n` of the statements so far.
    pub(crate) fn fn_type(&self, n: Sym) -> Option<&Ty> {
        self.fns.latest(n, usize::MAX)
    }
}

impl<'a> Elab<'a> {
    pub(crate) fn new(toks: &'a [Token<'a>], src: &'a str, defs: &'a Defs) -> Elab<'a> {
        Elab {
            toks,
            src,
            defs,
            used: Vec::new(),
            params: Vec::new(),
            values: Default::default(),
            fns: FnVars::default(),
            earlier_fns: 0,
            holes: Vec::new(),
            has_previous: true,
            separate: false,
            top: false,
            body: false,
            open_args: false,
            assigned: Vec::new(),
            dropped: Vec::new(),
            kinds: Default::default(),
            args_read: Default::default(),
            rests_read: Default::default(),
            value_ids: Vec::new(),
            fn_ids: Vec::new(),
            pushes: 0,
        }
    }

    /// An error where `n`, read as a local variable, names nothing: no parameter, variable or
    /// function, and no assignment of the item binds it.
    pub(crate) fn known_local(&self, n: Sym) -> Result<(), String> {
        let named = self.param(n).is_some() || self.value_var(n) || self.fn_var(n).is_some() || self.local_kind(n).is_some() || !self.unknown(n);
        if named || self.assigned_here(n) {
            return Ok(());
        }
        let mut known: Vec<&str> = names().chain(crate::interp::vars::var_names()).collect();
        known.extend(self.params.iter().map(|p| p.name.as_str()));
        known.extend(self.values.iter().map(|v| v.as_str()).chain(self.fns.iter().map(|(f, _)| f.as_str())));
        Err(super::warn::unknown(format!("unknown name {n}"), &n, known))
    }

    /// Whether an assignment of the item read binds `n`.
    fn assigned_here(&self, n: Sym) -> bool {
        self.assigned.contains(&n)
    }

    /// Where the item `x` is written.
    pub(crate) fn at(&self, x: &Syn) -> super::ast::At {
        self.src.get(x.start as usize..x.end as usize).map_or_else(Default::default, |w| super::ast::At::of(crate::parse::source::written(w)))
    }

    /// Where the pipeline `pl` is written, from its first item to its last.
    pub(crate) fn pipeline_at(&self, pl: &Pipeline) -> super::ast::At {
        let first = pl.stages.first().and_then(|s| s.items.first());
        let last = pl.stages.last().and_then(|s| s.items.last());
        match (first, last) {
            (Some(a), Some(b)) => self.src.get(a.start as usize..b.end as usize).map_or_else(Default::default, |w| super::ast::At::of(crate::parse::source::written(w))),
            _ => Default::default(),
        }
    }

    pub(crate) fn tok(&self, i: usize) -> String {
        show_tok(self.toks.get(i).map(|t| &t.tok))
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
        let r = crate::interp::eval::deep(|| f(self));
        self.top = top;
        r
    }

    /// Whether `n` is a value: a parameter of a value type, a value variable bound before in
    /// the text that names nothing else, or a global variable.
    pub(crate) fn names_value(&self, n: Sym) -> bool {
        match self.param(n) {
            Some(i) => self.params[i].ty.as_ref().is_some_and(Ty::is_argument),
            None => self.values.has(&n) && !self.defs.contains_key(n) && !known_name(n) && resolve(n).is_none() || var_index(n).is_some(),
        }
    }

    /// Whether `n` is a value variable bound before in the text, or a global variable that
    /// holds no number.
    pub(crate) fn value_var(&self, n: Sym) -> bool {
        self.values.has(&n) || var_index(n).is_some()
    }

    fn explicit_name(&self, n: Sym, loose: bool) -> bool {
        self.names_value(n) || self.param(n).is_some_and(|i| self.params[i].ty.is_none()) || loose && self.param(n).is_none() && self.unknown(n)
    }

    /// Whether `n` is a function put in place that takes only its last parameter (`main`),
    /// which `explicit_arg` reads as an explicit value.
    fn takes_only_last(&self, n: Sym) -> bool {
        self.param(n).is_none() && self.defs.get(n).is_some_and(|d| d.last.is_some() && d.params.is_empty())
    }

    /// An explicit value next in a call: a value's name, a step in parentheses (run on the
    /// previous step's output unless it starts with a value), or with `loose` a name that names
    /// nothing else, read as a value variable where an assignment of the item binds it, else an
    /// unknown name (`known_local`); `None` (nothing read) otherwise.
    fn explicit_arg(&mut self, c: &mut Items) -> Result<Option<Pipe>, String> {
        self.explicit_arg_of(c, true)
    }

    fn explicit_arg_of(&mut self, c: &mut Items, loose: bool) -> Result<Option<Pipe>, String> {
        let Some(x) = c.peek() else { return Ok(None) };
        match &x.node {
            Node::Name(n) if self.takes_only_last(*n) => {
                c.k += 1;
                self.used.push(*n);
                self.call_of(*n, Vec::new(), None).map(Some)
            }
            Node::Name(n) if self.explicit_name(*n, loose) => {
                c.k += 1;
                self.known_local(*n)?;
                self.use_param(*n, some_value())?;
                Ok(Some(name_read(*n)))
            }
            Node::Paren(_) | Node::Tuple(_) => {
                c.k += 1;
                self.stage(x).map(Some)
            }
            _ => Ok(None),
        }
    }

    /// The last parameter, of type `ty`, written next in `c`: a value argument (`value_item`);
    /// a name that names nothing only with `loose`, read as a local variable where an assignment
    /// of the item binds it. `None` (nothing read) where nothing is written.
    fn last_arg(&mut self, ty: Option<&Ty>, c: &mut Items, loose: bool) -> Result<Option<Pipe>, String> {
        let (Some(ty), Some(x)) = (ty, c.peek()) else { return Ok(None) };
        match &x.node {
            Node::Name(n) if self.param(*n).is_none() && self.takes_only_last(*n) => self.explicit_arg_of(c, loose),
            Node::Name(n) if self.param(*n).is_none() && self.unknown(*n) && !(loose && self.local_kind(*n).is_none()) && !self.value_var(*n) => Ok(None),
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
            Some(Node::Name(n)) => self.param(*n).is_some() || self.value_var(*n) || !self.unknown(*n) || loose && self.local_kind(*n).is_none(),
            Some(_) => true,
        }
    }

    /// Whether an explicit value is next in `c`, as `explicit_arg` reads it.
    fn explicit_next(&self, c: &Items, loose: bool) -> bool {
        match c.peek().map(|x| &x.node) {
            Some(Node::Name(n)) => self.explicit_name(*n, loose) || self.takes_only_last(*n),
            Some(Node::Paren(_) | Node::Tuple(_)) => true,
            _ => false,
        }
    }

    /// Whether `n` names no variable, function, definition or word of the language.
    pub(crate) fn unknown(&self, n: Sym) -> bool {
        !(self.defs.contains_key(n) || known_name(n) || resolve(n).is_some() || ["def", "extern", "case", "type"].contains(&n.as_str()))
    }

    /// The type of the function variable `n` bound before in the text.
    pub(crate) fn fn_var(&self, n: Sym) -> Option<Ty> {
        self.fns.latest(n, usize::MAX).cloned()
    }

    /// The function the next item, a name alone, stands for where a function of type `want` is wanted:
    /// a parameter not typed otherwise, which gets that type unless annotated, or a function
    /// variable; `None` (nothing read) for another name. `whose` names the parameter the
    /// argument is for.
    fn function_name(&mut self, x: &Syn, want: &Ty, whose: &dyn Fn() -> String) -> Result<Option<Pipe>, String> {
        let Some(n) = x.name() else { return Ok(None) };
        if let Some(i) = self.param(n) {
            match &self.params[i].ty {
                Some(t) if !matches!(t, Ty::Fn(..)) => return Ok(None),
                Some(_) => self.use_param(n, want.clone())?,
                None => self.step_param(n)?,
            }
            return Ok(Some(param_var(i, n)));
        }
        let Some(t) = self.fn_var(n) else { return Ok(None) };
        if !t.fits(want) {
            return Err(format!("{}; {n} is {t}", whose()));
        }
        Ok(Some(Pipe::Var(Slot::Local(n.into(), Holds::Fn(t, Cell::new())))))
    }

    /// The parameter `n` at `i` read: its value where its type is known to be no function,
    /// else its argument.
    pub(crate) fn param_read(&self, i: usize, n: Sym) -> Pipe {
        match &self.params[i].ty {
            Some(t) if !matches!(t, Ty::Fn(..)) => name_read(n),
            _ => param_var(i, n),
        }
    }

    /// An error for `x` where it is the name of an `@inline` function alone that takes arguments
    /// or the previous step's output, taken as a function value by `place`: a macro is put in
    /// place where it is written and has no value.
    pub(crate) fn no_macro_value(&self, x: &Syn, place: impl FnOnce() -> String) -> Result<(), String> {
        let Some(n) = x.name() else { return Ok(()) };
        let function = |d: &Named| !d.run && (!d.params.is_empty() || d.def.as_ref().is_some_and(|f| f.step() || f.last.is_some()));
        if self.param(n).is_some() || self.fn_var(n).is_some() || self.value_var(n) || !self.defs.get(n).is_some_and(function) {
            return Ok(());
        }
        Err(macro_value(&n, &place()))
    }

    /// The function variable `n` read.
    pub(crate) fn fn_read(&self, n: Sym) -> Pipe {
        let t = self.fn_var(n).expect("a function variable");
        Pipe::Var(Slot::Local(n.into(), Holds::Fn(t, Cell::new())))
    }

    /// The type of the function a stage is: a built-in function without its last parameter, a
    /// parameter, a function variable, else a function of one parameter whose types the check gives.
    pub(crate) fn stage_ty(&self, p: &Pipe) -> Ty {
        self.known_stage_ty(p).unwrap_or_else(some_fn)
    }

    /// `stage_ty` where the stage tells it; `None` for one whose type only the check gives.
    pub(crate) fn known_stage_ty(&self, p: &Pipe) -> Option<Ty> {
        if let Some(t) = gives_fn(p) {
            return Some(t);
        }
        match p {
            Pipe::App(Fun::Builtin(b), _) => b.sig.last.as_ref().map(|i| Ty::func(i.ty.clone(), b.sig.result.clone())),
            Pipe::Var(Slot::Param(i, _, _)) => self.params[*i].ty.clone(),
            Pipe::Var(Slot::Local(_, Holds::Fn(t, _))) => Some(t.clone()),
            Pipe::App(Fun::Def(c), _) if c.def.step() && !c.def.expr && c.def.gives().is_none() => Some(Ty::func(c.def.in_ty().clone(), c.def.result().clone())),
            Pipe::Apply(a) => Some(a.gives()),
            _ => None,
        }
    }

    /// The function value of `call`, the function `f` (signature `s`) applied to `args` read
    /// by its parameters, some left (`Arg::Hole`): the previous step's output fills the last where the
    /// step has one.
    pub(crate) fn partial(&mut self, f: Option<Sym>, s: &Sig, args: Vec<Arg>) -> Result<Pipe, String> {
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
        let last = s.last.clone().expect("a function with parameters left takes a last parameter");
        let in_args = f.is_some_and(|f| self.defs[f].def.as_ref().is_some_and(|d| !d.step()));
        if in_args {
            full.push(Arg::Pipe(Pipe::Var(Slot::Given(holes.len()))));
        }
        holes.push(last);
        let (call, shown) = match f {
            None => {
                let b = crate::parse::names::builtin_of(s.full_name()).unwrap();
                let shown: Vec<Pipe> = written.into_iter().flat_map(|a| match a {
                    Arg::Pipe(e) => vec![e],
                    Arg::Pipes(ps) => ps,
                    Arg::Hole => vec![],
                }).collect();
                (construct(Some(b.clone()), full).ok_or_else(|| unimplemented(s))?, Pipe::App(Fun::Builtin(b), shown.into()))
            }
            Some(f) => {
                self.used.push(f);
                let call = self.call_of(f, full, None)?;
                let Pipe::App(fun, all) = &call else { return Err(format!("{f} needs parentheses: ({f} ...); {s}")) };
                let shown: Vec<Pipe> = all.iter().filter(|q| !matches!(q, Pipe::Var(Slot::Given(_)))).cloned().collect();
                let shown = Pipe::App(fun.clone(), shown.into());
                (call, shown)
            }
        };
        let arity = s.params.len() + 1;
        let on_set = !in_args;
        Ok(Pipe::Apply(Arc::new(Apply { head: Head::Call { call, written: shown, arity, on_set }, holes, takes_previous: self.has_previous, result: s.result.clone(), feed: Default::default(), at: Default::default() })))
    }

    /// The function `f` (signature `s`) written alone with every parameter left: its function
    /// value, the previous step's output filling the last where the step has one; `None` where a
    /// parameter cannot be left (one written any number of times).
    fn bare_partial(&mut self, f: Option<Sym>, s: &Sig) -> Result<Option<Pipe>, String> {
        let mut args = Vec::new();
        for p in &s.params {
            args.push(match (&p.ty, p.rep) {
                (_, Rep::Many) => return Ok(None),
                _ => Arg::Hole,
            });
        }
        if s.last.is_none() || s.gives_nothing() {
            return Ok(None);
        }
        self.partial(f, s, args).map(Some)
    }

    /// The function value `f` of type `ty` written alone where a step is: applied to the
    /// previous step's output where there is one.
    fn value_alone(&self, f: Pipe, ty: &Ty) -> Pipe {
        let (ps, r) = ty.params_of();
        let holes = ps.iter().map(|t| Param { name: Sym::EMPTY, ty: (*t).clone(), rep: Rep::One, tail: false, literal: false }).collect();
        Pipe::Apply(Arc::new(Apply { head: Head::Value(f, Vec::new()), holes, takes_previous: self.has_previous, result: r.clone(), feed: Default::default(), at: Default::default() }))
    }

    /// The function value `f` applied to the arguments in `c`, read by `ty`'s parameters, or
    /// for a parameter without a type by how each is written; the previous step's output fills the
    /// last parameter left.
    fn value_call(&mut self, f: Pipe, ty: Option<Ty>, c: &mut Items) -> Result<Pipe, String> {
        let Some(ty) = ty else {
            let mut args = Vec::new();
            while let Some(x) = c.next() {
                args.push(self.untyped_arg(x)?);
            }
            return Ok(Pipe::Apply(Arc::new(Apply { head: Head::Value(f, args), holes: Vec::new(), takes_previous: false, result: some_value(), feed: Default::default(), at: Default::default() })));
        };
        let (ps, r) = ty.params_of();
        let mut args = Vec::new();
        let mut i = 0;
        while i < ps.len() && !c.at_close() {
            let t = ps[i].clone();
            let whose = || format!("{} takes {t}; it is {ty}", super::ast::show(&f));
            let x = c.next().expect("an argument before the )");
            let outer = self.has_previous;
            let q = self.arg_read(x, outer, &t, reading_of(&t), &whose);
            self.has_previous = outer;
            let q = q?;
            args.push((q, t));
            i += 1;
        }
        if !c.at_close() {
            return Err(format!("{} takes {} argument{}: it is {ty}", super::ast::show(&f), ps.len(), if ps.len() == 1 { "" } else { "s" }));
        }
        let holes: Vec<Param> = ps[i..].iter().map(|t| Param { name: Sym::EMPTY, ty: (*t).clone(), rep: Rep::One, tail: false, literal: false }).collect();
        let takes_previous = self.has_previous && !holes.is_empty();
        Ok(Pipe::Apply(Arc::new(Apply { head: Head::Value(f, args), holes, takes_previous, result: r.clone(), feed: Default::default(), at: Default::default() })))
    }

    /// An argument of a parameter without a type called as a function, by how it is written:
    /// a number, a text, a tuple, a value's name, or a step.
    fn untyped_arg(&mut self, x: &Syn) -> Result<(Pipe, Ty), String> {
        let (p, t) = self.untyped_arg_in(x)?;
        Ok((p.placed(self.at(x)), t))
    }

    fn untyped_arg_in(&mut self, x: &Syn) -> Result<(Pipe, Ty), String> {
        Ok(match &x.node {
            Node::Tuple(_) => self.tuple_literal(x, Wanted::Nothing)?,
            _ if self.value_step(x) => {
                let e = self.expr(x)?;
                let t = written_ty(&e).unwrap_or_else(some_value);
                (e, t)
            }
            Node::Name(n) if self.names_value(*n) => {
                let t = self.param(*n).and_then(|i| self.params[i].ty.clone()).unwrap_or_else(some_value);
                self.use_param(*n, some_value())?;
                (name_read(*n), t)
            }
            _ => {
                let outer = std::mem::replace(&mut self.has_previous, true);
                let q = self.stage(x);
                self.has_previous = outer;
                let q = q?;
                let t = match &q {
                    Pipe::Apply(a) if a.takes_previous => some_fn(),
                    q => written_ty(q).unwrap_or_else(|| self.stage_ty(q)),
                };
                (q, t)
            }
        })
    }

    /// The type of the previous output the expression `e` reads where it is not written: the one
    /// the first call that reads it takes, one the check gives where a step reads it, `None` where
    /// it reads none.
    pub(crate) fn previous_ty(&self, e: &Pipe) -> Option<Ty> {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.previous_ty(e));
        }
        let previous = |t: &Ty| match t {
            Ty::Fn(a, _) => Some((**a).clone()),
            _ => None,
        };
        let steps = |p: &Pipe| (!starts_with_value(p)).then(some_value);
        match e {
            Pipe::App(Fun::Builtin(b), args) => match b.last_at(args) {
                Some(k) if matches!(&args[k], Pipe::Seq(_)) => steps(&args[k]),
                Some(k) => self.previous_ty(&args[k]),
                None => {
                    let own = b.sig.last.as_ref().map(|i| i.ty.clone());
                    args.iter().fold(own, |acc, a| acc.or_else(|| self.previous_ty(a)))
                }
            },
            Pipe::Seq(_) => steps(e),
            Pipe::App(Fun::Def(c), args) => {
                let own = match args.get(c.def.params.len()) {
                    Some(p) => steps(p),
                    None if c.def.step() => Some(super::defs::sig_of(&c.def).last.map_or_else(some_value, |i| i.ty)),
                    None => None,
                };
                args.iter().zip(&c.def.params).filter(|(_, p)| !matches!(p.ty, Ty::Fn(..))).fold(own, |acc, (a, _)| acc.or_else(|| self.previous_ty(a)))
            }
            Pipe::Var(Slot::Param(i, _, _)) => self.params.get(*i).and_then(|p| p.ty.as_ref()).and_then(previous),
            Pipe::Var(Slot::Local(_, Holds::Fn(t, _))) => previous(t),
            _ => None,
        }
    }

    /// The signature of the function `n` defined.
    pub(crate) fn sig_named(&self, n: Sym) -> &'a Sig {
        let defs: &'a Defs = self.defs;
        &defs[n].sig
    }

    /// The signature of the function `n` names when it lacks at most its last parameter written
    /// alone: a built-in or a `def` (one that gives a number without parameters); `None` for
    /// another name.
    pub(crate) fn bare_fn(&self, n: Sym) -> Option<bool> {
        if self.param(n).is_some() || self.value_var(n) || self.fn_var(n).is_some() {
            return None;
        }
        if let Some(s) = get(n) {
            return (!s.is_op() && !s.required()).then_some(s.last.is_none());
        }
        if !self.defs.contains_key(n) {
            return None;
        }
        let s = self.sig_named(n);
        (!s.required()).then_some(s.last.is_none())
    }

    /// Whether the function `n` defined is an operator expression that takes only its last
    /// parameter, a value, which a call without it takes from the previous step's output.
    pub(crate) fn lacks_last(&self, n: Sym) -> bool {
        self.defs.get(n).and_then(|d| d.def.as_ref()).is_some_and(|d| d.expr && !d.step() && matches!(&d.params[..], [p] if !matches!(p.ty, Ty::Fn(..))))
    }

    /// The function `n` names written as a value, without arguments: a function variable, or a
    /// built-in or defined function that gives elements; `None` for another name.
    fn function_value(&mut self, n: Sym) -> Option<Pipe> {
        if self.fn_var(n).is_some() {
            return Some(self.fn_read(n));
        }
        if let Some(b) = crate::parse::names::builtin(n).filter(|b| !b.sig.is_op()) {
            return Some(Pipe::FnValue(Arc::new(Pipe::App(Fun::Builtin(b), Vec::new().into()))));
        }
        let d = self.defs.get(n)?;
        let def = d.def.clone()?;
        self.used.push(n);
        Some(Pipe::FnValue(Arc::new(Call::bare(&def))))
    }

    /// An error where `n` cannot be a new local variable: a parameter, or the name of a
    /// variable of `VARS`, a function, a definition or a word of the language.
    pub(crate) fn local_name(&self, n: Sym) -> Result<(), String> {
        if n.contains('.') {
            return Err(format!("a local name has no '.': {n}"));
        }
        if self.param(n).is_some() {
            return Err(format!("parameter {n} cannot be assigned"));
        }
        if self.defs.contains_key(n) {
            return Err(format!("{n} is a function defined by def and cannot be assigned"));
        }
        if known_name(n) || resolve(n).is_some() || super::defs::RESERVED.contains(&n.as_str()) {
            return Err(assignable(n).err().unwrap_or_else(|| format!("{n} cannot be assigned")));
        }
        Ok(())
    }

    /// What kind of local variable `n` is bound as so far in the text.
    pub(crate) fn local_kind(&self, n: Sym) -> Option<&'static str> {
        self.other_kind(n, "")
    }

    /// What kind of local variable other than `kind` `n` is bound as so far in the text.
    fn other_kind(&self, n: Sym, kind: &str) -> Option<&'static str> {
        let kinds = [
            ("value", self.values.has(&n)),
            ("function", self.fn_var(n).is_some()),
        ];
        kinds.into_iter().find(|(k, has)| *has && *k != kind).map(|(k, _)| k)
    }

    /// `n = f`: the function value `f` of type `ty` bound to the local variable `n`.
    fn bind_fn(&mut self, n: Sym, f: Pipe, ty: Ty) -> Result<Pipe, String> {
        if let Some(k) = self.other_kind(n, "function") {
            return Err(format!("{n} is a {k} variable, so it cannot hold a function value"));
        }
        self.local_name(n)?;
        if let Some(was) = self.fns.latest(n, self.earlier_fns)
            && *was != ty
        {
            return Err(replaced_kind(&n, &Holds::Fn(was.clone(), Cell::new()).what(), &Holds::Fn(ty, Cell::new()).what()));
        }
        self.push_fn((n, ty.clone()));
        Ok(Pipe::Bind(Slot::Local(n.into(), Holds::Fn(ty, Cell::new())), f.into(), Cell::new()))
    }

    /// `n = p`: the value of `p` bound to the value variable `n`.
    pub(crate) fn bind(&mut self, n: Sym, p: Pipe) -> Result<Pipe, String> {
        if let Some(k) = self.other_kind(n, "value") {
            return Err(format!("{n} is a {k} variable, so it cannot hold the value {} gives", stage(&p)));
        }
        self.local_name(n)?;
        if !self.value_var(n) {
            self.push_value(n);
        }
        Ok(Pipe::Bind(Slot::Local(n.into(), Holds::Value), p.into(), Default::default()))
    }

    /// `n` written where a value variable is: an error for a function or tuple variable or a
    /// global variable.
    pub(crate) fn value_use(&mut self, n: Sym) -> Result<(), String> {
        if self.param(n).is_some() {
            return self.use_param(n, some_value());
        }
        if let Some(k) = self.other_kind(n, "value") {
            return Err(format!("{n} is a {k} variable, so it cannot name a list"));
        }
        Ok(())
    }

    /// The call of the function `n` defined with `args` read by its parameters, and for one
    /// put in place that starts from its last parameter, `last` when written (`(main r)`), else
    /// the previous step's output (`main`).
    pub(crate) fn call_of(&self, n: Sym, args: Vec<Arg>, last: Option<Pipe>) -> Result<Pipe, String> {
        let d = &self.defs[n];
        let args: Vec<Pipe> = args
            .into_iter()
            .map(|a| match a {
                Arg::Pipe(p) => p,
                _ => unreachable!("a parameter of a def is a function or a value"),
            })
            .collect();
        match &d.def {
            Some(def) => {
                let call = Pipe::App(Fun::Def(Arc::new(Call::new(def, &args)?)), args.into());
                Ok(match last {
                    Some(i) => written_last(i, call),
                    None => call,
                })
            }
            None => unreachable!("every name a definition defines has its function"),
        }
    }

    /// A pipeline, which gives what its last step gives.
    pub(crate) fn pipe(&mut self, ss: Stages) -> Result<Pipe, String> {
        Ok(seq_of(self.stages(ss, Vec::new())?))
    }

    /// A pipeline in parentheses, which gives what its last step gives.
    fn paren_pipe(&mut self, pl: &Pipeline) -> Result<Pipe, String> {
        Ok(seq_of(self.inside(|e| e.stages(Stages::of(pl), Vec::new()))?))
    }
    /// The stages of a pipeline whose first `stages` are elaborated already.
    pub(crate) fn stages(&mut self, ss: Stages, stages: Vec<Pipe>) -> Result<Vec<Pipe>, String> {
        let outer = self.has_previous;
        self.has_previous |= stages.iter().any(starts_with_value);
        let r = self.stages_on(ss, stages, false);
        self.has_previous = outer;
        r
    }

    /// The steps `rest` after a call of the group read with the previous step's output, as one
    /// node: the steps from the second on are the node read for them before from the same scope,
    /// where the call before them was the first to maybe give a value (`stages_on`).
    fn rest_with_previous(&mut self, rest: Stages) -> Result<Pipe, String> {
        let key = self.rest_key(rest);
        let r = self.noted(|e| {
            let outer = e.has_previous;
            e.has_previous = true;
            let r = e.stages_on(rest, Vec::new(), true);
            e.has_previous = outer;
            Ok(seq_of(r?))
        });
        let read = r.read.clone();
        self.rests_read.entry(key).or_default().push(r);
        read
    }

    fn rest_key(&self, ss: Stages) -> RestKey {
        (ss.first.as_ptr() as usize, ss.len(), [self.separate, self.top, self.body, self.open_args], self.earlier_fns)
    }

    /// The stages `ss` after `stages`; where `shares`, read with the previous step's output, the
    /// steps from one on that were read so before (`rest_with_previous`) are that node.
    fn stages_on(&mut self, ss: Stages, mut stages: Vec<Pipe>, shares: bool) -> Result<Vec<Pipe>, String> {
        for i in 0..ss.len() {
            if shares
                && let Some(r) = self.rests_read.get(&self.rest_key(ss.from(i))).and_then(|rs| rs.iter().find(|r| self.in_scope(&r.from)))
            {
                let r = (r.to.clone(), r.used.clone(), r.dropped.clone(), r.read.clone());
                stages.push(self.read_again(r)?);
                return Ok(stages);
            }
            let s = ss.at(i);
            let x = &s[0];
            let flat = match &x.node {
                Node::Name(n) => self.defs.get(*n).is_some_and(|d| d.flat && d.params.is_empty()),
                Node::Paren(_) => x.head_name().is_some_and(|n| self.defs.get(n).is_some_and(|d| d.flat && !d.params.is_empty())),
                _ => false,
            };
            let p = match self.value_step(x) {
                true => self.expr(x)?,
                false => self.stage(x)?,
            };
            self.one_item(s)?;
            let had = self.has_previous;
            if !had {
                self.has_previous = starts_with_value(&p) || self.kinds.kind(&p) != crate::interp::eval::StepKind::Nothing;
            }
            // Whether the steps after a call of a function of the group read together have the
            // previous step's output is whether it gives a value, which the check tells.
            if !had && i + 1 < ss.len() && matches!(&p, Pipe::App(Fun::Def(c), _) if c.def.open) {
                stages.push(p);
                let rest = ss.from(i + 1);
                let q = self.readings(On::Previous, 2, &mut |e: &mut Self, k| match k {
                    Choice::PREVIOUS => crate::interp::eval::deep(|| e.rest_with_previous(rest)),
                    _ => {
                        e.has_previous = false;
                        Ok(seq_of(crate::interp::eval::deep(|| e.stages(rest, Vec::new()))?))
                    }
                })?;
                stages.push(q);
                return Ok(stages);
            }
            match p {
                p @ Pipe::Seq(_) if flat && !self.separate => stages.extend(p.into_steps()),
                p => stages.push(p),
            }
        }
        Ok(stages)
    }

    /// Whether the item `x` is a value written out rather than a call or a name: a literal, or an
    /// operator applied (`n + 1`, `!c`).
    pub(crate) fn value_step(&self, x: &Syn) -> bool {
        matches!(&x.node, Node::Num(_) | Node::Str(_) | Node::Ops(_) | Node::Applied { .. })
    }

    /// Whether the step `x` gives no value: an assignment, or a call of a function without a
    /// result (`print`, `assert`, a `def` whose body gives none).
    pub(crate) fn no_value(&self, x: &Syn) -> bool {
        let silent = |n: Sym| self.param(n).is_none() && !self.value_var(n) && self.fn_var(n).is_none() && get(n).map(|s| s.gives_nothing()).or_else(|| self.defs.get(n).map(|d| d.sig.gives_nothing())).unwrap_or(false);
        match &x.node {
            Node::Assign(Lhs::Name(n) | Lhs::Typed(n, _), _) => self.param(*n).is_none(),
            Node::Assign(Lhs::Names(_), _) => true,
            Node::Name(n) => silent(*n),
            Node::Paren(_) => x.head_name().is_some_and(silent),
            _ => false,
        }
    }

    /// One step.
    pub(crate) fn stage(&mut self, x: &Syn) -> Result<Pipe, String> {
        Ok(self.stage_in(x)?.placed(self.at(x)))
    }

    fn stage_in(&mut self, x: &Syn) -> Result<Pipe, String> {
        match &x.node {
            Node::Assign(Lhs::Name(n), rhs) => return self.assign(*n, rhs),
            Node::Assign(Lhs::Typed(n, t), rhs) => return self.typed_bind(*n, t, rhs),
            Node::Assign(Lhs::Names(ns), rhs) => return self.unpack(ns, rhs),
            _ => {}
        }
        let mark = self.dropped.len();
        let p = self.stage_of(x)?;
        let left: Vec<Sym> = self.dropped.drain(mark..).collect();
        for n in left {
            if !self.value_var(n) && self.param(n).is_none() {
                self.push_value(n);
            }
        }
        Ok(p)
    }
    fn stage_of(&mut self, x: &Syn) -> Result<Pipe, String> {
        if x.tuple().is_some() {
            return Ok(self.tuple_literal(x, Wanted::Nothing)?.0);
        }
        if x.name().is_some_and(|n| self.tuple_var(n).is_some()) {
            return self.tuple_subject(x);
        }
        match &x.node {
            Node::Name(n) => self.name_step(*n),
            Node::Paren(_) => self.inside(|e| e.paren_step(x)),
            Node::Typed(n, t) => Err(format!("expected = after {n}:{}: a type is written after a name where it binds a variable", t.text())),
            _ => Err(format!("expected a name or (, found {}", self.tok(x.at))),
        }
    }

    fn name_step(&mut self, n: Sym) -> Result<Pipe, String> {
        if self.names_value(n) {
            self.use_param(n, some_value())?;
            return Ok(name_read(n));
        }
        if self.param(n).is_none() && self.fn_var(n).is_none() && self.unknown(n) && self.assigned_here(n) {
            self.value_use(n)?;
            return Ok(name_read(n));
        }
        if self.param(n).is_none()
            && let Some(t) = self.fn_var(n)
        {
            return Ok(self.value_alone(Pipe::Var(Slot::Local(n.into(), Holds::Fn(t.clone(), Cell::new()))), &t));
        }
        if let Some(i) = self.param(n) {
            if let Some(t) = self.params[i].ty.clone().filter(|t| matches!(t, Ty::Fn(..)) && !t.reads_given()) {
                self.use_param(n, t.clone())?;
                return Ok(self.value_alone(param_var(i, n), &t));
            }
            self.step_param(n)?;
            return Ok(param_var(i, n));
        }
        if self.defs.get(n).is_some_and(|d| d.last.is_some() && d.params.is_empty()) {
            self.used.push(n);
            let p = self.call_of(n, Vec::new(), None)?;
            return Ok(self.lone(p, &self.sig_named(n)));
        }
        if let Some(d) = self.defs.get(n).filter(|d| d.sig.gives_nothing()) {
            let s = d.sig.clone();
            return self.no_result(Some(n), &s, Vec::new());
        }
        if let Some(d) = self.defs.get(n) {
            if !d.params.is_empty() {
                let s = self.sig_named(n);
                if d.def.as_ref().is_some_and(|f| f.inline) && !self.has_previous {
                    return Err(macro_value(&n, "it is written alone with no previous step's output"));
                }
                if d.def.is_some()
                    && let Some(p) = self.bare_partial(Some(n), s)?
                {
                    return Ok(p);
                }
                return Err(format!("{n} needs parentheses: ({n} ...); {s}"));
            }
            let step = d.def.as_ref().is_none_or(|d| d.step());
            let p = match d.def.as_ref().is_some_and(|d| d.inline && d.last.is_some()) {
                true => self.call_of(n, Vec::new(), None)?,
                false => d.pipe().with_fresh_cell(),
            };
            self.used.push(n);
            return Ok(if step { self.lone(p, &self.sig_named(n)) } else { p });
        }
        if let Some(s) = get(n).filter(|s| s.gives_nothing()) {
            return self.no_result(Some(n), &s, Vec::new());
        }
        if let Some(s) = get(n).filter(|s| !s.is_op()) {
            if s.required() {
                return match self.bare_partial(None, &s)? {
                    Some(p) => Ok(p),
                    None => self.call(&s, &mut Items::none()),
                };
            }
            if !s.required() {
                let p = bare(n)?;
                return Ok(self.lone(p, &s));
            }
        }
        bare(n)
    }

    /// A call of the built-in `n` (signature `s`) without a result with the arguments `args`
    /// written: the previous step's output fills its last parameter where it is not written (a
    /// `TYPE...` one where none is written); without a previous step's output, or where it
    /// still lacks others, its function value.
    fn no_result(&mut self, n: Option<Sym>, s: &Sig, args: Vec<Pipe>) -> Result<Pipe, String> {
        let builtin = match n {
            Some(n) => crate::parse::names::builtin(n),
            None => crate::parse::names::builtin_of(s.full_name()),
        };
        let call = |e: &mut Self, args: Vec<Pipe>| match (&builtin, n) {
            (Some(b), _) => Ok(Pipe::App(Fun::Builtin(b.clone()), args.into())),
            (None, n) => {
                let n = n.expect("the name of a function defined");
                e.used.push(n);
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
        if !self.has_previous && args.is_empty() {
            let f = call(self, Vec::new())?;
            return Ok(Pipe::FnValue(Arc::new(f)));
        }
        if left == 1 && self.has_previous {
            return call(self, args);
        }
        let mut view = s.clone();
        view.params = all;
        view.last = view.params.pop();
        let written = args.len();
        let args = args.into_iter().map(Arg::Pipe).chain((written..view.params.len()).map(|_| Arg::Hole)).collect();
        let f = if builtin.is_some() { None } else { n };
        self.partial(f, &view, args)
    }

    /// The step `p`, a function `s` that takes only its last parameter: where the step has no
    /// previous output, its function value.
    fn lone(&self, p: Pipe, s: &Sig) -> Pipe {
        match (&s.last, self.has_previous) {
            (Some(i), false) if !s.gives_nothing() => {
                let written = p.clone();
                Pipe::Apply(Arc::new(Apply { head: Head::Call { call: p, written, arity: 1, on_set: true }, holes: vec![i.clone()], takes_previous: false, result: s.result.clone(), feed: Default::default(), at: Default::default() }))
            }
            _ => p,
        }
    }

    /// A step in parentheses: a call, or a pipeline.
    fn paren_step(&mut self, x: &Syn) -> Result<Pipe, String> {
        let Some(st) = x.head_stage() else { return self.paren_pipe(x.paren().expect("no tuple")) };
        let head = &st.items[0];
        let mut c = Items::of(x);
        let n = match &head.node {
            Node::Assign(Lhs::Name(_), _) => return self.pipe(Stages::of(x.paren().unwrap())),
            Node::Name(n) if *n == "case" => return self.case_form(x),
            Node::Name(n) => *n,
            _ => return self.paren_pipe(x.paren().unwrap()),
        };
        let p = match () {
            _ if self.defs.get(n).is_some_and(|d| !d.params.is_empty() || d.run || d.last.is_some()) => self.def_call(n, &mut c)?,
            _ if self.param(n).is_none() && self.fn_var(n).is_some_and(|t| !(t.on_step_value() && st.items.len() == 2 && self.explicit_next(&c, false))) => {
                let t = self.fn_var(n).unwrap();
                self.value_call(self.fn_read(n), Some(t), &mut c)?
            }
            _ if self.param(n).is_some_and(|i| self.params[i].ty.as_ref().is_some_and(|t| matches!(t, Ty::Fn(..)) && !(t.on_step_value() && st.items.len() == 2 && self.explicit_next(&c, false)))) => {
                let i = self.param(n).unwrap();
                let t = self.params[i].ty.clone().unwrap();
                self.use_param(n, t.clone())?;
                self.value_call(param_var(i, n), Some(t), &mut c)?
            }
            _ if self.param(n).is_some_and(|i| self.params[i].ty.is_none()) && !(st.items.len() == 2 && self.explicit_next(&c, false)) => {
                self.count_param(n);
                self.called_param(n);
                let i = self.param(n).unwrap();
                self.value_call(param_var(i, n), None, &mut c)?
            }
            _ if self.param(n).is_none() && self.fn_var(n).is_some_and(|t| t.on_step_value()) => {
                let Some(value) = self.explicit_arg(&mut c)? else { return Err(format!("{n} takes one value: ({n} x)")) };
                applied(self.fn_read(n), value)
            }
            _ if self.param(n).is_some() => {
                let Some(value) = self.explicit_arg(&mut c)? else { return Err(format!("parameter {n} takes one value: ({n} x)")) };
                self.step_param(n)?;
                applied(param_var(self.param(n).unwrap(), n), value)
            }
            _ if n == "import" => return Err(NO_IMPORT.into()),
            _ if var_index(n).is_some() => return Err(format!("{n} is a global variable, which holds a value and takes no arguments: write {n} alone")),
            _ if self.param(n).is_none() && self.value_var(n) => {
                return Err(format!("{n} is a value variable, which takes no arguments: write {n} alone; a variable holds a function where its type is written ({n}:TYPE)"));
            }
            _ => match get(n) {
                Some(s) => self.call(&s, &mut c)?,
                None => return self.paren_pipe(x.paren().unwrap()),
            },
        };
        if !c.at_close()
            && let Some(e) = self.too_many(n)
        {
            return Err(e);
        }
        self.close(&c)?;
        Ok(p)
    }

    /// The error of a call of the function `n` with more arguments than it takes, by their count;
    /// `None` where `n` is a parameter or a variable.
    fn too_many(&self, n: Sym) -> Option<String> {
        if self.param(n).is_some() || self.fn_var(n).is_some() || self.value_var(n) {
            return None;
        }
        if self.defs.contains_key(n) {
            return Some(format!("{n} takes {}: {}", self.sig_named(n).arity(), self.shown_sig(n)));
        }
        get(n).map(|s| format!("{} takes {}: {s}", s.name, s.arity()))
    }

    /// The signature of the function `n` defined as errors write it, with its constraints.
    fn shown_sig(&self, n: Sym) -> std::borrow::Cow<'a, Sig> {
        let sig = self.sig_named(n);
        match self.defs[n].def.as_ref().map(|f| f.wheres.get()).filter(|w| !w.is_empty()) {
            Some(wheres) => std::borrow::Cow::Owned(Sig { wheres, ..sig.clone() }),
            None => std::borrow::Cow::Borrowed(sig),
        }
    }


    /// A top-level statement: its steps, each with what it gives.
    fn statement(&mut self, pl: &Pipeline) -> Result<Vec<Top>, String> {
        let ss = Stages::of(pl);
        let x = &ss.at(0)[0];
        if let (Node::Name(n), 1, 1) = (&x.node, ss.len(), ss.at(0).len())
            && self.fn_var(*n).is_some()
        {
            return Ok(vec![Top { pipe: std::sync::Arc::new(self.fn_read(*n)), gives: Gives::Fn, defines: false, run: true, seq: 0, joins: false, recorded: Default::default() }]);
        }
        Ok(self.stages(ss, Vec::new())?.into_iter().map(Top::step).collect())
    }

    /// Whether the parentheses `x` are a call: their first item names a function.
    fn is_call(&self, x: &Syn) -> bool {
        let Some(st) = x.head_stage() else { return false };
        let Some(n) = st.items[0].name() else { return false };
        self.param(n).is_some() || self.fn_var(n).is_some() || get(n).is_some_and(|s| !s.is_op()) || self.defs.contains_key(n)
    }

    /// The right side of `n = ...`, read once: for a global variable a value argument of the
    /// variable's type, else a step whose value the variable holds, of the type the check gives
    /// it. Where a name fits both (a parameter `r`), the kind of variable decides.
    fn assign(&mut self, n: Sym, rhs: &Syn) -> Result<Pipe, String> {
        if let Some(d) = self.defs.get(n).filter(|d| d.run) {
            return Err(format!("{n} is a function and cannot be assigned: {}", d.sig));
        }
        if self.param(n).is_some() {
            return Err(format!("parameter {n} cannot be assigned"));
        }
        let global = var_index(n);
        let shown = global.map_or_else(|| n.to_string(), |i| crate::interp::vars::var(i).shown());
        let p = match global {
            Some(i) => self.value_item(rhs, &crate::interp::vars::type_of(i).unwrap_or(Ty::Var(ELEM)))?,
            None => self.rhs(rhs)?,
        };
        if let Some(t) = gives_fn(&p).filter(|_| matches!(last_step(&p), Pipe::Apply(_))) {
            return Err(format!("{} gives {t}, a function value: a variable holds one where its type is written, as in {shown}:{t} = ...", stage(&p)));
        }
        match global {
            Some(_) => Ok(Pipe::assign(assignable(n)?, p)),
            None => self.bind(n, p),
        }
    }

    /// The value the item `x` gives, as the right side of an assignment to a local variable
    /// reads it: a tuple, a value written out, or a step.
    fn rhs(&mut self, x: &Syn) -> Result<Pipe, String> {
        Ok(self.rhs_in(x)?.placed(self.at(x)))
    }

    fn rhs_in(&mut self, x: &Syn) -> Result<Pipe, String> {
        Ok(match () {
            _ if self.written_tuple(x) => self.tuple_term(x, Wanted::Nothing)?.0,
            _ if self.value_step(x) => self.expr(x)?,
            _ => self.rhs_step(x)?,
        })
    }

    /// The argument `x` of a value parameter of type `want`: one item, read as the right side
    /// of an assignment; a parameter written alone is its value.
    pub(crate) fn value_item(&mut self, x: &Syn, want: &Ty) -> Result<Pipe, String> {
        Ok(self.value_item_in(x, want)?.placed(self.at(x)))
    }

    fn value_item_in(&mut self, x: &Syn, want: &Ty) -> Result<Pipe, String> {
        if matches!(x.node, Node::Assign(..)) {
            return Err(NO_ASSIGN.into());
        }
        if let Some(n) = x.name()
            && let Some(i) = self.param(n)
            && !self.params[i].ty.as_ref().is_some_and(|t| matches!(t, Ty::Fn(..)))
        {
            match want {
                _ if want.has_vars() => self.count_param(n),
                _ => self.use_param(n, want.clone())?,
            }
            return Ok(name_read(n));
        }
        if want.positions().is_some() && self.written_tuple(x) {
            let (e, ty) = self.tuple_term(x, Wanted::Type(want))?;
            self.fill_holes(&e, &ty, want);
            return Ok(e);
        }
        if let Some(n) = x.name()
            && self.param(n).is_none()
            && let Some(t) = self.fn_var(n)
        {
            return Ok(Pipe::Var(Slot::Local(n.into(), Holds::Fn(t, Cell::new()))));
        }
        self.rhs(x)
    }

    /// The right side of an assignment that is no value written out: a pipeline in parentheses,
    /// a value variable alone, or one step.
    pub(crate) fn rhs_step(&mut self, x: &Syn) -> Result<Pipe, String> {
        if let Some(pl) = x.paren().filter(|_| !self.is_call(x) && x.head_name().is_none_or(|n| n != "case")) {
            return self.paren_pipe(pl);
        }
        if let Node::Name(u) = &x.node
            && self.var_alone(*u)
        {
            self.known_local(*u)?;
            self.value_use(*u)?;
            return Ok(name_read(*u));
        }
        self.stage(x)
    }

    /// Whether the name `n` alone on the right side of an assignment is a value variable: a
    /// name that is no variable, function or definition, or a parameter not used as a function.
    fn var_alone(&self, n: Sym) -> bool {
        match self.param(n) {
            Some(i) => !self.params[i].function && !self.params[i].ty.as_ref().is_some_and(|t| matches!(t, Ty::Fn(..))),
            None => self.fn_var(n).is_none() && !(self.defs.contains_key(n) || known_name(n) || resolve(n).is_some() || ["def", "extern", "case", "type"].contains(&n.as_str())),
        }
    }

    /// `n:t = f`: the variable `n` bound to the function `f` of that type.
    fn typed_bind(&mut self, n: Sym, t: &crate::parse::syntax::TypeToks, rhs: &Syn) -> Result<Pipe, String> {
        let ty = Ty::read(t).ok().filter(Ty::is_function).ok_or_else(|| format!("{n}:{} = ...: a function variable takes a function type, as in num->num or text->text", t.text()))?;
        self.no_macro_value(rhs, || format!("the function variable {n}"))?;
        let outer = std::mem::replace(&mut self.has_previous, true);
        let f = self.fn_rhs(n, &ty, rhs);
        self.has_previous = outer;
        let f = f?;
        self.bind_fn(n, f, ty)
    }

    /// The right side `x` of `n:t = ...`, a function of type `ty`.
    pub(crate) fn fn_rhs(&mut self, n: Sym, ty: &Ty, x: &Syn) -> Result<Pipe, String> {
        if !ty.reads_given() {
            let outer = std::mem::replace(&mut self.has_previous, false);
            let q = self.stage(x);
            self.has_previous = outer;
            let q = q?;
            if let Some(t) = written_ty(&q) {
                return Err(format!("{n} holds {ty}; {} gives {t}, not a function value", stage(&q)));
            }
            let have = self.stage_ty(&q);
            if !have.fits(ty) {
                return Err(format!("{n} holds {ty}; {} is {have}", stage(&q)));
            }
            return Ok(q);
        }
        if self.value_step(x) {
            return self.expr(x);
        }
        let q = self.stage(x)?;
        if let Pipe::Var(Slot::Param(i, m, _)) = &q
            && self.params[*i].ty.is_none()
        {
            self.use_param(m.base, ty.clone())?;
        }
        let have = match &q {
            Pipe::Apply(a) if a.takes_previous => None,
            q => self.known_stage_ty(q),
        };
        if let Some(have) = have.filter(|have| !have.fits(ty)) {
            return Err(format!("{n} holds {ty}; {} is {have}", stage(&q)));
        }
        Ok(q)
    }

    /// The arguments of a call of the built-in `s` after its name, as its parameters
    /// read them.
    fn call(&mut self, s: &Sig, c: &mut Items) -> Result<Pipe, String> {
        if s.gives_nothing() {
            let mut view = s.clone();
            let written = c.items.len() - c.k;
            if written < view.params.len() && view.params.iter().all(|p| p.rep == Rep::One) {
                view.params.truncate(written);
            }
            let args = self.args(&view, c)?;
            let args = args.into_iter().flat_map(|a| match a {
                Arg::Pipe(e) => vec![e],
                Arg::Pipes(ps) => ps,
                Arg::Hole => vec![],
            }).collect();
            return self.no_result(None, s, args);
        }
        self.open_args = s.last.is_some() && !s.gives_nothing();
        let args = self.args(s, c)?;
        if args.iter().any(|a| matches!(a, Arg::Hole)) {
            return self.partial(None, s, args);
        }
        let last = self.last_arg(s.last.as_ref().map(|l| &l.ty), c, true)?;
        if last.is_none() && !self.has_previous && !s.gives_nothing() && s.last.is_some() {
            return self.partial(None, s, args);
        }
        let p = construct(crate::parse::names::builtin_of(s.full_name()), args).ok_or_else(|| unimplemented(s))?;
        Ok(match last {
            Some(i) => written_last(i, p),
            None => p,
        })
    }

    /// The arguments of a call of `s` after its name: an expression argument (a number, a
    /// name, `!` and an argument, or one in parentheses), a name, or one item per pipeline.
    pub(crate) fn args(&mut self, s: &Sig, c: &mut Items) -> Result<Vec<Arg>, String> {
        let outer = self.has_previous;
        let r = self.args_on(s, outer, c);
        self.has_previous = outer;
        r
    }

    fn args_on(&mut self, s: &Sig, has_previous: bool, c: &mut Items) -> Result<Vec<Arg>, String> {
        let holes = std::mem::take(&mut self.open_args);
        let f = s.name.as_str();
        // An `@inline` function's function parameter is put in place, not given a value.
        let named = self.defs.get_full(s.full_name());
        let into_macro = named.is_some_and(|d| !d.run);
        let open = named.and_then(|d| d.def.as_ref()).is_some_and(|d| d.open);
        let arity = || format!("{f} takes {}: {s}", s.arity());
        let mut args = Vec::new();
        let each = s.each().map(|_| s.params.len() - 1);
        for (i, p) in s.params.iter().enumerate() {
            let k = reading_of(&p.ty);
            self.has_previous = k != Choice::WHOLE && (has_previous || k == Choice::STEP);
            if holes && c.at_close() && p.rep == Rep::One {
                args.push(Arg::Hole);
                continue;
            }
            let whose = || format!("{f} takes {p}: {s}");
            if open && matches!(p.ty, Ty::Var(_))
                && let Some(x) = c.next()
            {
                args.push(Arg::Pipe(self.open_arg(x, has_previous, &p.ty)?));
                continue;
            }
            if matches!(p.ty, Ty::Fn(..)) && !into_macro {
                for x in c.items[c.k..].iter().take(if p.rep == Rep::Many { usize::MAX } else { 1 }) {
                    self.no_macro_value(x, &whose)?;
                }
            }
            args.push(match (&p.ty, p.rep) {
                _ if each == Some(i) => {
                    let mut xs = Vec::new();
                    while !c.at_close() {
                        xs.push(self.each_arg(c)?);
                    }
                    Arg::Pipes(xs)
                }
                (_, Rep::Many) if k != Choice::VALUE => {
                    let mut out = Vec::new();
                    while let Some(x) = c.next() {
                        out.push(self.arg_read(x, has_previous, &p.ty, k, &whose)?);
                    }
                    Arg::Pipes(out)
                }
                (t, _) => match c.next() {
                    Some(x) => Arg::Pipe(self.arg_read(x, has_previous, t, k, &whose)?),
                    None => return Err(arity()),
                },
            });
        }
        if !c.at_close() && !(s.last.is_some() && self.last_next(c, true)) {
            return Err(arity());
        }
        Ok(args)
    }

    /// The argument `x` for a parameter (declared `ty`) of a function of the group read
    /// together whose head leaves its type open: its readings as a value, a step on the value
    /// a function is given and a function value (`ast::Choice`), on the previous step's output
    /// where `has_previous`.
    fn open_arg(&mut self, x: &Syn, has_previous: bool, ty: &Ty) -> Result<Pipe, String> {
        let key = (x as *const Syn as usize, [has_previous, self.has_previous, self.separate, self.top, self.body, self.open_args], self.earlier_fns);
        if let Some(r) = self.args_read.get(&key).and_then(|rs| rs.iter().find(|r| self.in_scope(&r.from))) {
            let r = (r.to.clone(), r.used.clone(), r.dropped.clone(), r.read.clone());
            return self.read_again(r);
        }
        let r = self.noted(|e| e.open_arg_read(x, has_previous, ty));
        let read = r.read.clone();
        self.args_read.entry(key).or_default().push(r);
        read
    }

    /// `read` from the scope now, with what it adds to `used` and `dropped` and to the scope.
    fn noted(&mut self, read: impl FnOnce(&mut Self) -> Result<Pipe, String>) -> ArgRead {
        let from = self.scope();
        let (used, dropped) = (self.used.len(), self.dropped.len());
        let read = read(self);
        let mut seen = rustc_hash::FxHashSet::default();
        let added: Vec<Sym> = self.used.drain(used..).filter(|n| seen.insert(*n)).collect();
        self.used.extend_from_slice(&added);
        ArgRead { to: self.added(&from), from, used: added, dropped: self.dropped[dropped..].to_vec(), read }
    }

    /// What an `ArgRead` read, taken again from the scope it started from: what it added, what
    /// it read.
    fn read_again(&mut self, (to, used, dropped, read): (Added, Vec<Sym>, Vec<Sym>, Result<Pipe, String>)) -> Result<Pipe, String> {
        self.used.extend_from_slice(&used);
        self.dropped.extend_from_slice(&dropped);
        (self.params, self.holes) = (to.params, to.holes);
        for (n, id) in to.values {
            self.values.push(n);
            self.value_ids.push(id);
        }
        for (f, id) in to.fns {
            self.fns.push(f);
            self.fn_ids.push(id);
        }
        read
    }

    fn scope(&self) -> Scope {
        Scope { params: self.params.clone(), values: self.marks().0, fns: self.marks().1, holes: self.holes.clone() }
    }

    /// How many value and function variables there are and the number of the last of each.
    fn marks(&self) -> ((usize, u64), (usize, u64)) {
        let last = |ids: &[u64]| ids.last().copied().unwrap_or(0);
        ((self.values.len(), last(&self.value_ids)), (self.fns.len(), last(&self.fn_ids)))
    }

    fn in_scope(&self, s: &Scope) -> bool {
        (s.values, s.fns) == self.marks() && s.params == self.params && s.holes == self.holes
    }

    /// What was added to the scope since `from`, which it holds as its start.
    fn added(&self, from: &Scope) -> Added {
        let ids = |n: usize, ids: &[u64], from: usize| ids[ids.len() - (n - from)..].to_vec();
        let values = self.values.as_slice()[from.values.0..].iter().copied().zip(ids(self.values.len(), &self.value_ids, from.values.0)).collect();
        let fns = self.fns.iter().skip(from.fns.0).cloned().zip(ids(self.fns.len(), &self.fn_ids, from.fns.0)).collect();
        Added { params: self.params.clone(), values, fns, holes: self.holes.clone() }
    }

    fn push_value(&mut self, n: Sym) {
        self.pushes += 1;
        self.values.push(n);
        self.value_ids.push(self.pushes);
    }

    fn push_fn(&mut self, f: (Sym, Ty)) {
        self.pushes += 1;
        self.fns.push(f);
        self.fn_ids.push(self.pushes);
    }

    /// The value and function variables cut back to the first `values` and `fns`, at least as
    /// many as there were before this reading pushed any.
    fn cut(&mut self, values: usize, fns: usize) {
        let keep = |ids: &mut Vec<u64>, n: usize, to: usize| ids.truncate(ids.len() - (n - to));
        keep(&mut self.value_ids, self.values.len(), values);
        keep(&mut self.fn_ids, self.fns.len(), fns);
        self.values.truncate(values);
        self.fns.truncate(fns);
    }

    fn open_arg_read(&mut self, x: &Syn, has_previous: bool, ty: &Ty) -> Result<Pipe, String> {
        self.readings(On::Arg, 3, &mut |e: &mut Self, k| {
            e.has_previous = match k {
                Choice::VALUE => has_previous,
                Choice::STEP => true,
                _ => false,
            };
            if let Some(n) = x.name() {
                if let Some(i) = e.param(n) {
                    e.count_param(n);
                    return Ok(if k == Choice::VALUE { e.param_read(i, n) } else { param_var(i, n) });
                }
                if k != Choice::VALUE && e.fn_var(n).is_some() {
                    return Ok(e.fn_read(n));
                }
            }
            if k == Choice::VALUE && x.tuple().is_some() {
                return Ok(e.tuple_literal(x, Wanted::Open)?.0);
            }
            e.reading(x, ty, k)
        })
    }

    /// The argument `x` for a parameter of type `ty`, read by `k`, which that type picks
    /// (`reading_of`), on the previous step's output where `has_previous`; `whose` names the
    /// parameter. A parameter or function variable written alone where a function is taken is
    /// that function.
    pub(crate) fn arg_read(&mut self, x: &Syn, has_previous: bool, ty: &Ty, k: usize, whose: &dyn Fn() -> String) -> Result<Pipe, String> {
        self.has_previous = match k {
            Choice::VALUE => has_previous,
            Choice::STEP => true,
            _ => false,
        };
        if k != Choice::VALUE
            && let Some(q) = self.function_name(x, ty, whose)?
        {
            return Ok(q);
        }
        self.reading(x, ty, k)
    }

    /// The item `x` read as `k` says: a value for a parameter of type `ty`, a step on the value
    /// a function is given, or a function value.
    pub(crate) fn reading(&mut self, x: &Syn, ty: &Ty, k: usize) -> Result<Pipe, String> {
        match k {
            Choice::VALUE => self.value_item(x, ty),
            Choice::STEP if [Some(x), x.paren().and_then(|p| p.single())].into_iter().flatten().any(|y| matches!(&y.node, Node::Assign(Lhs::Name(n), _) if get(*n).is_some() || self.defs.contains_key(*n))) => Err(NO_ASSIGN.into()),
            Choice::STEP => self.inside(|e| e.item_steps(x)),
            _ => self.stage(x),
        }
    }

    /// The item `x` read as a pipeline of one step.
    pub(crate) fn item_steps(&mut self, x: &Syn) -> Result<Pipe, String> {
        Ok(seq_of(self.stages(Stages { first: std::slice::from_ref(x), rest: &[] }, Vec::new())?))
    }

    /// The item read in each of the `n` ways `read` reads it, as a `Choice` on `on` the
    /// check picks from: each from the state before; a parameter's uses kept where every
    /// reading read gives them alike, as the check of the one picked tells the rest. An error
    /// where no reading reads.
    pub(crate) fn readings(&mut self, on: On, n: usize, read: &mut dyn FnMut(&mut Self, usize) -> Result<Pipe, String>) -> Result<Pipe, String> {
        let from = self.scope();
        let (params, holes) = (self.params.clone(), self.holes.clone());
        let (has_previous, top, open_args) = (self.has_previous, self.top, self.open_args);
        let mark = self.dropped.len();
        let mut dropped = Vec::new();
        let mut out = Vec::with_capacity(n);
        let mut read_by = Vec::new();
        for k in 0..n {
            self.cut(from.values.0, from.fns.0);
            (self.params, self.holes) = (params.clone(), holes.clone());
            (self.has_previous, self.top, self.open_args) = (has_previous, top, open_args);
            let r = read(self, k);
            let left = self.dropped.drain(mark..);
            if r.is_ok() {
                dropped.extend(left);
                let added = self.added(&from);
                read_by.push((added.params, added.values, added.fns, added.holes));
            }
            out.push(r);
        }
        self.dropped.extend(dropped);
        (self.has_previous, self.top, self.open_args) = (has_previous, top, open_args);
        self.cut(from.values.0, from.fns.0);
        (self.params, self.holes) = (params, holes);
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
            for (v, _) in vs {
                if !self.values.has(&v) {
                    self.push_value(v);
                }
            }
            for (f, _) in fs {
                if self.fns.latest(f.0, usize::MAX).is_none() {
                    self.push_fn(f);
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
    /// An argument of a type of its own (`Sig::each`): a string literal, a value's name, a
    /// function value, or an expression. A function written alone that lacks at most its last
    /// parameter is applied where it can be (the step has a previous output, or the function takes
    /// none), else it is a function value.
    fn each_arg(&mut self, c: &mut Items) -> Result<Pipe, String> {
        let Some(x) = c.next() else { return Err(format!("expected an expression, found {}", self.tok(c.end))) };
        Ok(self.each_arg_of(x)?.placed(self.at(x)))
    }

    fn each_arg_of(&mut self, x: &Syn) -> Result<Pipe, String> {
        // A macro that takes arguments is a function value alone, with or without a previous
        // output.
        if !self.has_previous || x.name().is_some_and(|n| self.param(n).is_none() && self.defs.get(n).is_some_and(|d| !d.run && !d.params.is_empty()) && !self.lacks_last(n)) {
            self.no_macro_value(x, || "a value is printed".into())?;
        }
        if self.written_tuple(x) {
            return Ok(self.tuple_term(x, Wanted::Nothing)?.0);
        }
        if x.paren().is_some() {
            return self.stage(x);
        }
        let n = match &x.node {
            Node::Name(n) => *n,
            _ => return self.expr(x),
        };
        if self.names_value(n) {
            self.use_param(n, some_value())?;
            return Ok(name_read(n));
        }
        if self.param(n).is_none() && !self.value_var(n) {
            if self.bare_fn(n).is_some_and(|no_last| self.has_previous || no_last) {
                return self.name_step(n);
            }
            if let Some(f) = self.function_value(n) {
                return Ok(f);
            }
        }
        self.operand(x, &Ty::Var(ELEM))
    }

    /// The value `x` written out (`value_step`): a literal, or a call written with an operator;
    /// else the item read as a value of a type the check gives.
    pub(crate) fn expr(&mut self, x: &Syn) -> Result<Pipe, String> {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.expr(x));
        }
        Ok(self.expr_in(x)?.placed(self.at(x)))
    }

    fn expr_in(&mut self, x: &Syn) -> Result<Pipe, String> {
        Ok(match &x.node {
            Node::Ops(parts) => return self.expr(&*arranged(parts, self.toks, &|at| crate::parse::reader::item_text(self.toks, self.src, at))?),
            Node::Applied { sym, prefix: false, operands } => self.infix(*sym, operands)?,
            Node::Applied { sym, prefix: true, operands } => self.infix(crate::parse::lexer::prefix_sym(*sym), operands)?,
            Node::Num(n) => Pipe::Lit(number(n)?),
            Node::Str(t) => Pipe::Lit(string(t)?),
            Node::Assign(..) => return Err(NO_ASSIGN.into()),
            _ => return self.operand(x, &Ty::Var(ELEM)),
        })
    }

    /// The call of the function the operator `o` names, with the operands `xs`, each read as
    /// its parameter's type reads an argument.
    fn infix(&mut self, o: Sym, xs: &[Rc<Syn>]) -> Result<Pipe, String> {
        let defs = self.defs;
        let w = crate::parse::lexer::written_name(o.as_str());
        if let Some(d) = defs.get(o) {
            let s = &d.reading;
            if xs.len() != d.params.len() {
                return Err(format!("{w} takes {}: {s}", s.arity()));
            }
            let outer = self.has_previous;
            let mut args = Vec::with_capacity(xs.len());
            for (x, p) in xs.iter().zip(&d.params) {
                let a = match reading_of(&p.ty) {
                    Choice::VALUE => self.operand(x, &Ty::Var(ELEM)),
                    k => self.arg_read(x, outer, &p.ty, k, &|| format!("{w} takes {p}: {s}")),
                };
                self.has_previous = outer;
                args.push(Arg::Pipe(a?));
            }
            self.used.push(o);
            return self.call_of(o, args, None);
        }
        let b = crate::parse::names::builtin(o).ok_or_else(|| format!("unknown name {w}"))?;
        let mut args = Vec::with_capacity(xs.len());
        if xs.len() != b.sig.params.len() {
            return Err(format!("{w} takes {}: {}", b.sig.arity(), b.sig));
        }
        for (i, x) in xs.iter().enumerate() {
            let p = b.sig.param(i).ok_or_else(|| format!("{w} takes {}: {}", b.sig.arity(), b.sig))?;
            args.push(self.operand(x, &p.ty)?);
        }
        Ok(Pipe::App(Fun::Builtin(b), args.into()))
    }

    /// An operand of a call written with an operator for a value parameter of type `want`.
    fn operand(&mut self, x: &Syn, want: &Ty) -> Result<Pipe, String> {
        if let Node::Name(n) = &x.node {
            if let Some(t) = self.tuple_var(*n) {
                return Err(format!("{n} holds {t}, a tuple: read its positions with (a, b) = {n}"));
            }
            if self.param(*n).is_none() && self.fn_var(*n).is_none() && !self.value_var(*n) && self.unknown(*n) && !self.assigned_here(*n) {
                return name_expr(*n);
            }
        }
        self.value_item(x, want)
    }

    /// A call of the function `n` defined with parameters, after its name: a call of a
    /// `def` with the name arguments in place in its body, or an `@inline` body with all
    /// arguments in place.
    pub(crate) fn def_call(&mut self, n: Sym, c: &mut Items) -> Result<Pipe, String> {
        let defs = self.defs;
        let d = &defs[n];
        let sig = self.sig_named(n);
        let shown = self.shown_sig(n);
        if sig.gives_nothing() {
            let all: Vec<Param> = sig.params.iter().chain(&sig.last).cloned().collect();
            let mut view = def_sig(n, &all[..(c.items.len() - c.k).min(all.len())]);
            view.last = None;
            let args = self.args(&view, c)?.into_iter().flat_map(|a| match a {
                Arg::Pipe(e) => vec![e],
                Arg::Pipes(ps) => ps,
                Arg::Hole => vec![],
            }).collect();
            return self.no_result(Some(n), sig, args);
        }
        // `(main NAME)` reads NAME as a value variable, also one bound only after it, for the
        // checks to report.
        if let (Some(_), true, Some(Syn { node: Node::Name(g), .. })) = (&d.last, d.params.is_empty(), c.peek())
            && c.before_close()
            && !self.defs.contains_key(*g)
        {
            c.k += 1;
            self.known_local(*g)?;
            self.value_use(*g)?;
            self.used.push(n);
            return self.call_of(n, Vec::new(), Some(name_read(*g)));
        }
        let takes_previous = d.last.is_some() || d.def.as_ref().is_some_and(|d| d.last.is_some());
        if d.params.is_empty() && !self.last_next(c, takes_previous) {
            return Err(format!("{n} takes {}: {shown}", sig.arity()));
        }
        let reading = &d.reading;
        self.open_args = d.def.is_some();
        let args = match d.params.is_empty() && takes_previous {
            true => Vec::new(),
            false => self.args(reading, c).map_err(|e| e.replace(&reading.to_string(), &shown.to_string()).replace(&format!("{n} takes {}", reading.arity()), &format!("{n} takes {}", sig.arity())))?,
        };
        self.open_args = false;
        let mut args = args;
        // Only the last parameter left, with a previous step's output: the call takes it.
        if self.has_previous && d.def.as_ref().is_some_and(|f| !f.step()) && args.iter().position(|a| matches!(a, Arg::Hole)) == Some(args.len() - 1) {
            args.pop();
            self.used.push(n);
            return self.call_of(n, args, None);
        }
        if args.iter().any(|a| matches!(a, Arg::Hole)) {
            return self.partial(Some(n), sig, args);
        }
        let last = self.last_arg(sig.last.as_ref().map(|l| &l.ty), c, !d.params.is_empty() || takes_previous)?;
        if last.is_none() && !self.has_previous && d.def.as_ref().is_some_and(|d| d.step()) && !args.is_empty() {
            return self.partial(Some(n), sig, args);
        }
        self.used.push(n);
        if d.last.is_some() {
            return self.call_of(n, args, last);
        }
        let call = self.call_of(n, args, None)?;
        let step = d.def.as_ref().is_none_or(|d| d.step());
        match last {
            Some(i) if step => Ok(written_last(i, call)),
            Some(_) => Err(format!("{n} takes {}: {shown}", sig.arity())),
            None => Ok(call),
        }
    }
}

/// The literal the number `n` is, as the `(literal integer ...)` and `(literal float ...)` items
/// seen here bind it; one with a suffix that its function refuses is an error here.
fn number(n: &crate::parse::lexer::Number<'_>) -> Result<Lit, String> {
    use crate::parse::names::{Binds, LitKind};
    let form = n.form();
    let kind = n.suffix().map_or(LitKind::Number(form), |x| LitKind::Suffix(form, x));
    let bound = crate::parse::names::with(|s| s.literal_binding(kind, n.written).map(|b| b.map(|b| b.binds.clone())))?;
    match (bound, n.value(), n.float()) {
        (Some(Binds::Numbers(_, ty)), Some(v), _) => Ok(Lit::Word(crate::host::registry::in_width(&ty, v), ty, crate::parse::source::written(n.written))),
        (Some(Binds::Numbers(_, ty)), _, Some(x)) => Ok(Lit::Float(x, ty, crate::parse::source::written(n.written))),
        (Some(Binds::Suffix(_, _, f, ty)), ..) => match crate::interp::exec::convert_now(f, n.digits()) {
            Some(Err(e)) => Err(format!("{}: {}", n.written, e.message())),
            _ => Ok(converted(n.digits(), f, ty, n.written)),
        },
        (_, None, None) => Err(format!("unknown literal suffix {} in {}", n.suffix().unwrap_or_default(), n.written)),
        _ => Err(format!("no (literal {} ...) is visible: {} has no type", form.word(), n.written)),
    }
}

/// The literal the string written `w` (quotes included) is, as the `(literal string ...)` item
/// seen here binds it.
fn string(w: &str) -> Result<Lit, String> {
    match crate::parse::names::with(|s| s.literal_binding(crate::parse::names::LitKind::Str, w).map(|b| b.map(|b| b.binds.clone())))? {
        Some(crate::parse::names::Binds::Strings(ty, f)) => Ok(converted(&crate::parse::lexer::string_text(w), f, ty, w)),
        _ => Err(format!("no (literal string ...) is visible: {w} has no type")),
    }
}

/// The literal written `written` that the function `f` converts from `text` to a value of `ty`
/// when the program starts.
fn converted(text: &str, f: Full, ty: crate::types::Ty, written: &str) -> Lit {
    let id = crate::interp::vars::literal_id(text, f, &ty);
    Lit::Conv(id, ty, crate::parse::source::written(written))
}

/// The type of the value `p` gives where its writing gives it: a literal of the type declared
/// for it, a call written with an operator of the result its declaration gives, where that is
/// no type variable; `None` for anything else.
pub(crate) fn written_ty(p: &Pipe) -> Option<Ty> {
    match p {
        Pipe::Lit(l) => Some(l.ty().clone()),
        Pipe::App(Fun::Builtin(b), _) if b.sig.is_op() && !b.sig.result.has_vars() => Some(b.sig.result.clone()),
        Pipe::App(Fun::Def(c), _) if c.def.sig.is_op() && !c.def.sig.result.has_vars() => Some(c.def.sig.result.clone()),
        _ => None,
    }
}

/// The last step of `p` that gives a value, or `p`.
fn last_step(p: &Pipe) -> &Pipe {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| last_step(p));
    }
    match p {
        Pipe::Seq(ps) => ps.iter().rev().find(|q| !super::ast::passes_on(q)).map_or(p, last_step),
        p => p,
    }
}

/// The type of the function value the step `p` gives: an application, a call of a `def` that
/// gives one, or steps that end in one.
pub(crate) fn gives_fn(p: &Pipe) -> Option<Ty> {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| gives_fn(p));
    }
    let t = match p {
        Pipe::Apply(a) => a.gives(),
        Pipe::App(Fun::Def(c), _) => c.def.gives().cloned()?,
        Pipe::Seq(ps) => return ps.iter().rev().find(|q| !super::ast::passes_on(q)).and_then(gives_fn),
        _ => return None,
    };
    matches!(t, Ty::Fn(..)).then_some(t)
}

/// What the step `p`, which gives a function value, gives, for errors: `f1 got 2 of its 3
/// arguments, so it gives pipe->[term]`, `(mk 3) gives num->num`.
pub(crate) fn says_fn(p: &Pipe) -> String {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| says_fn(p));
    }
    match p {
        Pipe::Seq(ps) => ps.iter().rev().find(|q| !super::ast::passes_on(q)).map_or_else(String::new, says_fn),
        Pipe::Apply(a) if a.unfilled() => format!("{} gives {} here", a.name(), a.gives()),
        Pipe::Apply(a) if a.holes.len() > usize::from(a.filled()) => format!("{} {}, so it gives {}", a.name(), a.got(), a.gives()),
        p => format!("{} gives {}", stage(p), gives_fn(p).map_or_else(String::new, |t| t.to_string())),
    }
}

/// The variable `n` names, where an assignment to it is allowed.
fn assignable(n: Sym) -> Result<usize, String> {
    if let Some(i) = var_index(n) {
        return Ok(i);
    }
    Err(if let Some(s) = get(n) {
        format!("{n} is a function and cannot be assigned: {s}")
    } else {
        super::warn::unknown(format!("unknown variable {n}"), &n, crate::interp::vars::var_names())
    })
}

pub(crate) fn known_name(n: Sym) -> bool {
    var_index(n).is_some() || get(n).is_some()
}

/// The function value `f` applied to `value`, written as its argument (`(f x)`).
fn applied(f: Pipe, value: Pipe) -> Pipe {
    let head = Head::Value(f, vec![(value, some_value())]);
    let (holes, feed) = (Vec::new(), Default::default());
    Pipe::Apply(Arc::new(Apply { head, holes, takes_previous: false, result: some_value(), feed, at: Default::default() }))
}

/// `p` on `value` instead of the previous step's output (`(f g)`, `g |> f`).
pub(crate) fn explicit(value: Pipe, p: Pipe) -> Pipe {
    Pipe::Seq([value, p].into())
}

/// The call `p` with its last parameter written as `last`, as an argument after the others,
/// which read the previous step's output, never `last`; `last |> p` where the function takes
/// no last parameter after a fixed number of others. An `@inline` call keeps `last |> p` where
/// no other argument reads the previous step's output, which its body is put in place on.
pub(crate) fn written_last(last: Pipe, p: Pipe) -> Pipe {
    let Pipe::App(f, args) = &p else { return explicit(last, p) };
    let fits = match f {
        Fun::Builtin(b) => b.last_at(args).is_none() && b.sig.last.is_some() && b.sig.params.iter().all(|q| q.rep == Rep::One) && args.len() == b.sig.params.len(),
        Fun::Def(c) if c.def.inline => super::check::reads_beside(args, &c.def.sig.params) && c.def.sig.last.as_ref().is_some_and(|i| !matches!(i.ty, Ty::Fn(..))) && args.len() == c.def.sig.params.len(),
        Fun::Def(c) => c.def.sig.last.as_ref().is_some_and(|i| !matches!(i.ty, Ty::Fn(..))) && args.len() == c.def.sig.params.len(),
    };
    match (fits, f) {
        (true, _) => Pipe::App(f.clone(), args.iter().cloned().chain([last]).collect::<Vec<_>>().into()),
        (false, Fun::Def(c)) if c.def.inline && c.def.last.is_some() => {
            explicit(last, Pipe::App(Fun::Def(Arc::new(c.last_written())), args.clone()))
        }
        (false, _) => explicit(last, p),
    }
}

/// The step a name written alone is: a function called without arguments.
fn bare(n: Sym) -> Result<Pipe, String> {
    if let Some(s) = get(n) {
        return match s {
            _ if s.required() => Err(format!("{n} needs parentheses: ({n} ...); {s}")),
            _ => construct(crate::parse::names::builtin(n), Vec::new()).ok_or_else(|| unimplemented(&s)),
        };
    }
    Err(match n {
        _ if n == "extern" => NO_EXTERN.into(),
        _ if var_index(n).is_some() => format!("{n} is a variable, not a step: assign it with {n} = VALUE, or read it in an expression"),
        _ => {
            let mut names: Vec<&str> = crate::parse::names::with(|s| s.tags.keys().map(|k| k.name.as_str()).collect());
            names.extend(crate::host::builtins::names());
            super::warn::unknown(format!("unknown name {n}"), &n, names)
        }
    })
}

/// The assignment `name = val` as a top-level item of a program: the names of `defs` and the local
/// variables of the statements before (`top`) are known, and the step has a previous output
/// only where one of them gave a value. The names of the functions it calls are added to `used`.
pub(crate) fn parse_assign_on(name: Sym, val: &str, defs: &Defs, top: &TopNames, used: &mut Vec<Sym>) -> Result<Pipe, String> {
    let go = || {
        assignable(name)?;
        let toks = lex(val)?;
        let rhs = crate::parse::reader::value(&toks, val)?;
        let mut p = Elab::new(&toks, val, defs);
        rhs.assigned(&mut p.assigned);
        p.values = top.values.clone();
        p.fns = top.fns.clone();
        p.earlier_fns = top.fns.len();
        p.has_previous = top.value;
        p.top = true;
        let a = p.assign(name, &rhs)?;
        Ok::<_, String>((a, p.used))
    };
    let (a, names) = crate::parse::names::checked(go)?;
    used.extend(names);
    Ok(a)
}

/// The top-level statement `s` of a program: its steps, each with what it gives; `top` the
/// local variables the statements before bound, to which it adds its own.
/// `toks`: `s` lexed, or `None` to lex it here.
pub(crate) fn parse_statement(s: &str, toks: Option<&[Token<'_>]>, defs: &Defs, top: &mut TopNames, used: &mut Vec<Sym>) -> Result<Vec<Top>, String> {
    let lexed;
    let toks = match toks {
        Some(t) => t,
        None => {
            lexed = lex(s)?;
            &lexed
        }
    };
    let go = || {
        let pl = crate::parse::reader::statement(toks, s)?;
        let mut p = Elab::new(toks, s, defs);
        pl.assigned(&mut p.assigned);
        p.values = top.values.clone();
        p.fns = top.fns.clone();
        p.earlier_fns = top.fns.len();
        p.has_previous = top.value;
        p.top = true;
        let tops = p.statement(&pl)?;
        Ok::<_, String>((tops, p.used, p.values, p.fns))
    };
    let (mut tops, names, values, fns) = crate::parse::names::checked(go)?;
    tops.iter_mut().for_each(|t| t.seq = top.seq);
    used.extend(names);
    let value = top.value || tops.iter().any(|t| matches!(t.gives, Gives::Value) && starts_with_value(&t.pipe));
    let (mut types, mut previous) = (std::mem::take(&mut top.types), top.previous.take().unwrap_or(Ty::Nothing));
    super::select::scope(defs.roles(), || super::flow::top_types(&mut types, &mut previous, &tops));
    let previous = (previous != Ty::Nothing).then_some(previous);
    *top = TopNames { values, types, previous, fns, value, seq: top.seq };
    Ok(tops)
}

/// The error where a top-level item defines `n`, which an earlier one defines as `was`, as `now`.
pub(crate) fn replaced_kind(n: &str, was: &str, now: &str) -> String {
    format!("{n} is defined before as {was}; a later definition replaces it only with the same kind of value, not {now}")
}

/// The error for the `@inline` function `n` taken as a function value by `place`.
fn macro_value(n: &str, place: &str) -> String {
    format!("{n} is @inline, a macro put in place where it is written, which is no function value: {place}; write the steps it stands for, or define {n} without @inline")
}

/// The operands and operators `parts` arranged into calls by the `(infix ...)` and
/// `(prefix ...)` declarations the item read sees: a higher level binds tighter, `left` and
/// `right` group a row of one level from that side, `none` takes no row, and a prefix operator
/// takes the infix ones above its level into its operand (`!a < b` is `!(a < b)` for `!` at 3
/// and `<` at 4).
fn arranged<'t>(parts: &[crate::parse::syntax::OpPart<'t>], toks: &[Token<'_>], before: &dyn Fn(usize) -> String) -> Result<Rc<Syn<'t>>, String> {
    let mut at = 0;
    let e = arrange(parts, toks, &mut at, 0, before)?;
    Ok(e)
}

/// The fixity of the operator written `sym` where the item read stands, an error where none is
/// declared there.
fn fixity_of(sym: Sym, prefix: bool) -> Result<crate::parse::names::Fixity, String> {
    let kind = if prefix { "prefix" } else { "infix" };
    crate::parse::names::with(|s| s.fixity_here(sym, prefix))?.ok_or_else(|| format!("{sym} is no {kind} operator here: no visible ({kind} ...) declares it"))
}

fn arrange<'t>(parts: &[crate::parse::syntax::OpPart<'t>], toks: &[Token<'_>], at: &mut usize, min: u8, before: &dyn Fn(usize) -> String) -> Result<Rc<Syn<'t>>, String> {
    use crate::parse::names::Assoc;
    use crate::parse::syntax::OpPart;
    let mut lhs = match &parts[*at] {
        OpPart::Operand(x) => {
            *at += 1;
            x.clone()
        }
        OpPart::Prefix { sym, at: t, loose } => {
            if let Some(b) = loose
                && crate::parse::names::with(|s| s.fixity_here(*sym, false)).ok().flatten().is_some()
            {
                let before = before(*b);
                let operand = parts.get(*at + 1).map_or_else(String::new, |p| match p {
                    OpPart::Operand(x) => x.text(),
                    _ => "...".into(),
                });
                return Err(format!("{before} {sym}{operand}: write {before} {sym} {operand} or {before} ({sym}{operand})"));
            }
            let f = fixity_of(*sym, true)?;
            *at += 1;
            let x = crate::interp::eval::deep(|| arrange(parts, toks, at, f.level + 1, before))?;
            let (start, end) = (toks[*t].start, x.end);
            Rc::new(Syn { node: Node::Applied { sym: *sym, prefix: true, operands: vec![x] }, at: *t, start, end })
        }
        OpPart::Infix { .. } => unreachable!("an infix operator after an operand"),
    };
    while let Some(OpPart::Infix { sym, at: t }) = parts.get(*at) {
        let f = fixity_of(*sym, false)?;
        if f.level < min {
            break;
        }
        *at += 1;
        let next = match f.assoc {
            Assoc::Right => f.level,
            _ => f.level + 1,
        };
        let rhs = crate::interp::eval::deep(|| arrange(parts, toks, at, next, before))?;
        if f.assoc == Assoc::None
            && let Some(OpPart::Infix { sym: o, .. }) = parts.get(*at)
            && fixity_of(*o, false)?.level == f.level
        {
            let third = match parts.get(*at + 1) {
                Some(OpPart::Operand(x)) => x.text(),
                _ => "...".into(),
            };
            return Err(format!("{} {sym} {} {o} {third}: {sym} does not chain; write parentheses", lhs.text(), rhs.text()));
        }
        let (start, end) = (lhs.start, rhs.end);
        lhs = Rc::new(Syn { node: Node::Applied { sym: *sym, prefix: false, operands: vec![lhs, rhs] }, at: *t, start, end });
    }
    Ok(lhs)
}
