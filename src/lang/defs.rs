//! Definitions: `(def ...)`, the functions they define, the types of their
//! parameters inferred from the body, and their calls with the arguments put in place.

use super::ast::{Fun, Holds, Pipe, Slot, WIDTH, piped, pretty_at, show, show_expr, starts_with_value, value_ty};
use super::elab::{Elab, Items, Stages, group, number_seq, seq_of};
use super::names::{get, step as resolve};

use super::infer::ParamUse;
use super::lexer::{Tok, lex};
use super::syntax::{DefItem, Head, Node};
use super::tuples::fill;
use super::types::{Param, Rep, Sig, Ty};
use super::vars::var_index;
use std::sync::Arc;

/// A function `(def (NAME PARAM ...) body)` defined in `--passes` or `mba.pipe`.
#[derive(Debug, PartialEq)]
pub struct Def {
    pub name: String,
    /// The module it is defined in.
    pub module: String,
    /// The parameters, their types inferred from the body or written.
    pub params: Vec<super::types::Param>,
    /// The body.
    pub body: std::sync::Arc<Pipe>,
    /// `(def @inline ...)`: a call runs in the caller's run, its steps in the caller's
    /// sequence.
    pub inline: bool,
    pub flat: bool,
    /// The last parameter when it is the group the body starts from (`(def (f p g) g | ...)`),
    /// bound to the step's group; `None` where the body runs on the input as it is (the input
    /// left implicit) or reads no group input.
    pub input: Option<String>,
    /// A call takes the step's input: the body does not start with a value, or starts from
    /// `input`, or is an expression that reads the input.
    pub step: bool,
    /// The body when it gives a number or a text: a call gives that value (`body` is then a
    /// `filter` of it, for the checks).
    pub value: Option<Pipe>,
    /// What `value` gives: `num` or `text`.
    pub value_ty: Ty,
    /// `value` runs steps (`lowbits | size`), so a call is a run of its own.
    pub steps: bool,
    /// The input `value` reads where it is not written, so that a call takes it implicitly
    /// (`(def (under k) size <= k)`).
    pub implicit: Option<super::types::Ty>,
    /// The type of the tuple or the function value the body gives (`body` then is that tuple,
    /// a call that gives the function value or a pipeline that ends in one); `None` for a
    /// function that gives a group or a number.
    pub gives: Option<super::types::Ty>,
    /// `@timed`: a call past the time limit is skipped and gives its input.
    pub timed: bool,
    /// The body gives one term or none (`main`), as `index` does.
    pub picks: bool,
    /// The position in `Passes::defs`, which a later definition of the name takes over; a call
    /// of one that is not `inline` runs the definition there when it runs.
    pub slot: Option<usize>,
}

impl Def {
    /// `MODULE.NAME`.
    pub fn full(&self) -> String {
        super::names::full(&self.module, &self.name)
    }

    /// Whether its full name is `f`.
    pub fn is(&self, f: &str) -> bool {
        super::names::is_full(f, &self.module, &self.name)
    }

    /// The name as the parse under way writes it (`names::shown`).
    pub fn shown(&self) -> String {
        super::names::shown(&self.module, &self.name)
    }

    /// Whether a call runs the definition at `slot` when it runs, not the one it was read with.
    pub fn late(&self) -> bool {
        self.slot.is_some() && !self.inline
    }

    /// Whether a run of its body alone is a call: no parameters, no input, candidates.
    pub fn bare(&self) -> bool {
        self.params.is_empty() && self.input.is_none() && self.value.is_none() && self.gives.is_none()
    }

    /// Whether a call has its own copy of the body: an `inline` one with a group or term
    /// parameter or an input, which it binds under names of its own in the caller's run.
    pub fn has_names(&self) -> bool {
        self.inline && (self.params.iter().any(|p| matches!(p.ty, Ty::Group | Ty::Term)) || self.input.is_some())
    }

    /// The group variables bound when the body starts: the group parameters and the input.
    pub fn bound(&self) -> Vec<String> {
        let groups = self.params.iter().filter(|p| matches!(p.ty, super::types::Ty::Group | super::types::Ty::Term | super::types::Ty::Tuple(_))).map(|p| p.name.clone());
        groups.chain(self.input.clone()).collect()
    }
}

/// The `Def` an `App` calls, and its body with the name arguments in place of the name
/// parameters. The `App`'s arguments are one per parameter, as its type reads it: a name as
/// `Pipe::Name`, a group variable of the caller (passed by value) as its read, a pipeline,
/// or an expression evaluated once at the call on the caller's candidates.
#[derive(Debug)]
pub struct Call {
    pub def: std::sync::Arc<Def>,
    pub body: std::sync::Arc<Pipe>,
    /// For an `@inline` call whose run is the same with its arguments put in place of its
    /// parameters (`direct`): that body, which runs in the caller's run without a frame. The
    /// checks, warnings and printing read `body` and the arguments as written.
    pub direct: Option<std::sync::Arc<Pipe>>,
}

/// The body is made from the function and the arguments (an `@inline` one with an input
/// binds it under a name of its own for each call); the `App` compares the arguments. A late
/// call runs the definition at its place.
impl PartialEq for Call {
    fn eq(&self, o: &Call) -> bool {
        match self.def.late() && o.def.late() {
            true => self.def.slot == o.def.slot && self.def.name == o.def.name && self.def.module == o.def.module,
            false => self.def == o.def,
        }
    }
}

impl Call {
    /// The call as the definition at its place in `defs` makes it, `args` its arguments.
    pub fn latest(self: &Arc<Call>, args: &[Pipe], defs: &[Arc<Def>]) -> Arc<Call> {
        let d = self.latest_def(defs);
        if Arc::ptr_eq(d, &self.def) {
            return self.clone();
        }
        Arc::new(Call::new(d, args).unwrap_or_else(|e| unreachable!("a definition with the same signature takes the same names: {e}")))
    }

    /// The call of `def` with `args`.
    pub fn new(def: &Arc<Def>, args: &[Pipe]) -> Result<Call, String> {
        Ok(Call { def: def.clone(), body: instance(def, args)?, direct: direct(def, args) })
    }

    /// The definition the call runs: the one at its place in `defs`.
    pub fn latest_def<'d>(&'d self, defs: &'d [Arc<Def>]) -> &'d Arc<Def> {
        match self.def.slot.filter(|_| !self.def.inline).and_then(|i| defs.get(i)) {
            Some(d) if d.name == self.def.name && d.module == self.def.module => d,
            _ => &self.def,
        }
    }

    /// The call of `def` without arguments.
    pub fn bare(def: &std::sync::Arc<Def>) -> Pipe {
        Pipe::App(Fun::Def(std::sync::Arc::new(Call { def: def.clone(), body: def.body.clone(), direct: direct(def, &[]) })), Vec::new().into())
    }
}

/// What a name `(def ...)` defined stands for.
#[derive(Clone)]
pub struct Named {
    /// The call of the function without arguments.
    pub pipe: Pipe,
    pub flat: bool,
    /// Defined by `(def (NAME ...) p)`: a function called as a run of its own.
    pub run: bool,
    /// The parameters, their types inferred from the body.
    pub params: Vec<Param>,
    /// The function `(def (NAME ...) p)` defines.
    pub def: Option<Arc<Def>>,
    /// For an `@inline` function put in place whose body starts from its last parameter, a
    /// group: that parameter, which a call gives or leaves to the step's input (`main`).
    pub input: Option<String>,
    /// The signature of the function.
    pub sig: Sig,
    /// The signature its arguments are read by: every parameter, then a group input.
    pub reading: Sig,
}

impl Named {
    /// What the name of the function `def` stands for: the call `pipe` of it without
    /// arguments, its parameters `params` and its `input` put in place.
    pub fn of(pipe: Pipe, run: bool, params: Vec<Param>, def: Arc<Def>, input: Option<String>) -> Named {
        let mut sig = sig_of(&def);
        if input.is_some() && pipe.picks() {
            sig.result = Ty::MaybeTerm;
        }
        let mut reading = def_sig(&def.name, &params);
        reading.module = def.module.clone();
        Named { pipe, flat: false, run, params, def: Some(def), input, sig, reading }
    }
}

/// The functions `def` defined, by full name; a name written is looked up by what it stands
/// for (`names::resolve`).
#[derive(Clone, Default)]
pub struct Defs(super::host::FastMap<String, Named>);

impl Defs {
    /// The function the name `w` stands for.
    pub fn get(&self, w: &str) -> Option<&Named> {
        self.0.get(&*super::names::resolve(w)?)
    }

    /// Whether the name `w` stands for a function defined.
    pub fn contains_key(&self, w: &str) -> bool {
        self.get(w).is_some()
    }

    /// The function of the full name `f`.
    pub fn get_full(&self, f: &str) -> Option<&Named> {
        self.0.get(f)
    }

    /// Defines the function of the full name `f`, in its module of the parse under way.
    pub fn insert(&mut self, f: String, n: Named) {
        let (m, s) = super::names::split(&f);
        super::names::define(m, s);
        self.0.insert(f, n);
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

impl std::ops::Index<&str> for Defs {
    type Output = Named;

    /// The function the name `w` stands for, which must be defined.
    fn index(&self, w: &str) -> &Named {
        self.get(w).unwrap_or_else(|| panic!("{w} is not defined"))
    }
}

/// How a definition item defines its name.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum DefKind {
    /// `(def @inline (NAME) p)`: a call runs in the caller's run.
    Inline,
    /// `(def (NAME) p)`: a call is a run of its own.
    Run,
}

/// A definition item read by `parse_definition`.
pub struct Definition {
    pub name: String,
    pub module: String,
    pub kind: DefKind,
    pub params: Vec<Param>,
    pub pipe: Pipe,
    pub flat: bool,
    /// The last parameter when it is the group input, not among `params`.
    pub input: Option<String>,
    /// A call takes the step's input.
    pub step: bool,
    /// The body when it gives a number or a text.
    pub value: Option<Pipe>,
    /// What `value` gives.
    pub value_ty: Ty,
    /// The input a body that gives a number reads where it is not written (`size <= k`), so
    /// that the function takes it implicitly.
    pub implicit: Option<Ty>,
    /// The type of the tuple or the function value the body gives.
    pub gives: Option<Ty>,
    /// `@timed`.
    pub timed: bool,
    /// The body gives one term or none.
    pub picks: bool,
    /// Warnings of reading it.
    pub notes: Vec<String>,
}

/// The signature of the function `d` defined: its parameters and its input (`g` where the
/// input is implicit, none for a value the body gives without one), its result the type of the
/// value the body gives.
pub fn sig_of(d: &Def) -> Sig {
    let mut sig = def_sig(&d.name, &d.params);
    sig.module = d.module.clone();
    if let Some(g) = &d.input {
        sig.input.as_mut().unwrap().name = g.clone();
    } else if !d.step && (!d.params.is_empty() || d.value.is_some()) {
        sig.input = sig.params.pop();
    }
    sig.timed = d.timed;
    if d.value.is_some() {
        sig.result = d.value_ty.clone();
    }
    if let Some(t) = &d.gives {
        sig.result = t.clone();
    }
    if d.picks {
        sig.result = Ty::MaybeTerm;
    }
    if let Some(t) = &d.implicit {
        let name = d.input.clone().unwrap_or_else(|| if *t == Ty::Term { "t".into() } else { "g".into() });
        sig.input = Some(Param { name, ty: t.clone(), rep: Rep::One });
    }
    sig
}

/// Parses a definition item: `(def @inline (NAME) p)`, a function whose call runs in the
/// caller's run, or `(def (NAME) p)`, a function called as a run of its own;
/// the names of `defs` it uses are added to `used`. A `def` may define a function `defs` has
/// again; the caller checks the signatures agree.
pub fn parse_definition(s: &str, defs: &Defs, used: &mut Vec<String>) -> Result<Definition, String> {
    definition(s, None, defs, used)
}

/// The function a `(def ...)` item declares by its head alone, at `slot`, for the calls read
/// before its body: one that gives a group, as a step. `None` for an `@inline`
/// one and one with a parameter without a type.
pub(crate) fn declared(h: &Head, slot: usize) -> Option<Def> {
    if h.kind != DefKind::Run || h.types.iter().any(|t| t.is_none() || *t == Some(Ty::Term)) {
        return None;
    }
    let params: Vec<Param> = h.params.iter().zip(&h.types).map(|(n, t)| Param { name: n.clone(), ty: t.clone().unwrap(), rep: Rep::One }).collect();
    let (module, name) = super::names::split(&h.name);
    Some(Def { name: name.to_string(), module: module.to_string(), params, body: Arc::new(Pipe::id()), inline: false, flat: false, input: None, step: true, steps: false, value: None, value_ty: Ty::Num, implicit: None, gives: None, timed: h.timed, picks: false, slot: Some(slot) })
}

/// The definition item `s`, lexed as `toks` or here when `None`; the names of `defs` it uses
/// are added to `used`. A `def` may define a function `defs` has again; the caller checks the
/// signatures agree.
pub(crate) fn definition(s: &str, toks: Option<&[Tok]>, defs: &Defs, used: &mut Vec<String>) -> Result<Definition, String> {
    let go = || {
        let lexed;
        let toks = match toks {
            Some(t) => t,
            None => {
                lexed = lex(s)?;
                &lexed
            }
        };
        let item = super::reader::definition(toks, s)?;
        elaborate(&item, toks, defs, used)
    };
    super::names::checked(go)
}

impl<'a> Elab<'a> {
    /// A call of the `def` `n` in parentheses, its arguments in `c`, and nothing after them.
    pub(crate) fn def_call_in(&mut self, n: &str, c: &mut Items) -> Result<Pipe, String> {
        let p = self.inside(|e| e.def_call(n, c))?;
        self.close(c)?;
        Ok(p)
    }
}

fn elaborate(item: &DefItem, toks: &[Tok], defs: &Defs, used: &mut Vec<String>) -> Result<Definition, String> {
    let Head { kind, name, params, types, timed } = &item.head;
    let (kind, name, timed) = (*kind, name.clone(), *timed);
    let head: String = std::iter::once(name.as_str()).chain(params.iter().map(String::as_str)).collect::<Vec<_>>().join(" ");
    let what = match kind {
        DefKind::Inline => format!("def @inline ({head})"),
        DefKind::Run => format!("def ({head})"),
    };
    let full = super::names::defined(&name).map_err(|e| format!("{what}: {e}"))?;
    let function = super::builtins::get(&full);
    if function.is_some_and(|s| !s.is_number()) || super::builtins::resolve(&full).is_some() || super::names::is_form(&full) || name == "extern" || name == "def" {
        return Err(format!("{what}: the name of a pass or form"));
    }
    if super::vars::position(&full).is_some_and(super::vars::is_defined) || function.is_some() || name == "inf" {
        return Err(format!("{what}: the name of a variable or function"));
    }
    match defs.get_full(&full) {
        Some(d) if d.run != (kind == DefKind::Run) => return Err(format!("{what}: {name} is already defined as a function {}; a later definition replaces it only with the same attributes", if d.run { "that runs on its own" } else { "@inline" })),
        _ => {}
    }
    for (i, n) in params.iter().enumerate() {
        if n.contains('.') {
            return Err(format!("{what}: a local name has no '.': {n}"));
        }
        let taken = var_index(n).is_some() || get(n).is_some() || resolve(n).is_some() || defs.contains_key(n);
        if taken || ["inf", "def", "extern"].contains(&n.as_str()) {
            return Err(format!("{what}: parameter {n} is the name of a variable, function or definition"));
        }
        if *n == name || params[..i].contains(n) {
            return Err(format!("{what}: parameter {n} is written twice"));
        }
    }
    let mut p = Elab::new(toks, defs);
    p.params = params.iter().zip(types).map(|(name, ty)| ParamUse { name: name.clone(), annotated: ty.is_some(), ty: ty.clone(), uses: 0 }).collect();
    // A definition of a function that gives a group again reads a pipeline of them.
    let candidates = defs.get_full(&full).and_then(|d| d.def.as_ref()).is_some_and(|d| d.value.is_none());
    let ss = Stages::of(&item.body);
    let x = &ss.at(0)[0];
    let single = ss.len() == 1 && ss.at(0).len() == 1;
    let read = (|| -> Result<_, String> {
        let indexed = match single {
            true => p.tuple_index(x)?,
            false => None,
        };
        let (value, indexed) = match indexed {
            Some((e, Ty::Num)) if !candidates => (Some(e), None),
            Some(i) => (None, Some(i)),
            None if !candidates && single && p.text_item(x) => (Some(p.text_value(x)?), None),
            None if !candidates && single && p.value_body(x) => (Some(p.expr(x)?), None),
            None => (None, None),
        };
        if let Some(v) = value.as_ref().filter(|_| kind == DefKind::Inline) {
            return Err(format!("{what}: a function that gives {} is a run of its own, so it cannot be @inline", if p.is_text(v) { "a text" } else { "a number" }));
        }
        let implicit = value.as_ref().and_then(|e| p.input_ty(e));
        let lead = value.is_none() && ss.at(0).len() == 1 && matches!((&x.node, p.params.last()), (Node::Name(n), Some(u)) if *n == u.name && matches!(u.ty, None | Some(Ty::Term | Ty::Group)));
        let (pipe, flat, tail, lead) = match (value.as_ref(), indexed) {
            (Some(_), _) => (Pipe::id(), false, None, None),
            (None, Some((e, t))) => (p.index_step(e, t)?, false, None, None),
            _ => match () {
            () if lead => {
                let g = x.name().unwrap().to_string();
                p.count_param(&g);
                let first = vec![group(g.clone())];
                let (stages, tail) = if ss.len() == 1 { (first, None) } else { p.stages(ss.from(1), first)? };
                if let (true, Some(e)) = (candidates, &tail) {
                    return Err(format!("{} | {} gives a number, not a group: a pipeline that ends in a number goes where a number does, as in x = (a | size)", super::ast::show(&seq_of(stages)), super::ast::show_expr(e, 1)));
                }
                let flat = !candidates && kind != DefKind::Run && stages.len() > 1;
                (seq_of(stages), flat, tail, Some(g))
            }
            () if candidates => (p.pipe(ss)?, false, None, None),
            () => {
                let (stages, tail) = p.stages(ss, Vec::new())?;
                let flat = kind != DefKind::Run && stages.len() > 1;
                (seq_of(stages), flat, tail, None)
            }
            },
        };
        let whole = tail.as_ref().map(|e| number_seq(pipe.clone(), e.clone()));
        let body = match (&value, &whole) {
            (Some(v), _) => (None, Some(v)),
            (None, Some(w)) => (None, Some(w)),
            (None, None) => (Some(&pipe), None),
        };
        super::infer::solve(&mut p.params, &what, &name, body.0, body.1, implicit == Some(Ty::Term), lead.as_deref())?;
        Ok((pipe, flat, tail, lead, value, implicit))
    })();
    // A parameter written alone in a position of a tuple gives the tuple its type, which its
    // other uses infer.
    let holes = std::mem::take(&mut p.holes);
    if let Some(n) = holes.iter().find(|n| p.param(n).is_none_or(|i| p.params[i].ty.is_none())) {
        return Err(format!("{what}: cannot infer the type of {n} in {name}: write {n}:TYPE"));
    }
    let (mut pipe, flat, mut tail, lead, mut value, implicit) = read?;
    if !holes.is_empty() {
        let mut bound = Vec::new();
        pipe = fill(&pipe, &p.params, &mut bound);
        tail = tail.map(|e| fill(&e, &p.params, &mut bound));
        value = value.map(|e| fill(&e, &p.params, &mut bound));
        if let Some(ty) = value_ty(&pipe) {
            check_tuple(&ty)?;
        }
    }
    let tuple = value_ty(&pipe).filter(|t| t.positions().is_some()).or_else(|| super::elab::gives_fn(&pipe)).filter(|_| value.is_none() && tail.is_none());
    if let Some(t) = tuple.as_ref().filter(|_| kind != DefKind::Run) {
        let gives = if t.positions().is_some() { "a tuple" } else { "a function value" };
        return Err(format!("{what}: a function that gives {gives} is a run of its own, so it cannot be @inline"));
    }
    let implicit = match &tuple {
        Some(_) => p.tuple_reads(&pipe).then_some(Ty::Group),
        None => implicit,
    };
    let value_param = |q: &Pipe| matches!(q, Pipe::Var(Slot::Param(i, _)) if matches!(p.params[*i].ty, Some(Ty::Num | Ty::Text)));
    let starts = starts_with_value(&pipe) || value_param(&pipe) || matches!(&pipe, Pipe::Seq(ps) if ps.first().is_some_and(value_param));
    // The last parameter is the input where it is a group the body starts from or reads.
    let input = match p.params.last() {
        Some(u) if (value.is_some() || tuple.is_some() || starts) && u.ty == Some(Ty::Group) || lead.is_some() => Some(u.name.clone()),
        _ => None,
    };
    let implicit = match p.params.last().and_then(|u| u.ty.clone()) {
        Some(Ty::Term) if lead.is_some() => Some(Ty::Term),
        _ => implicit.filter(|_| input.is_none()),
    };
    let step = input.is_some() || value.is_none() && tuple.is_none() && !starts || implicit.is_some();
    if let Some(e) = tail {
        if kind != DefKind::Run {
            return Err(format!("{what}: a function that gives {} is a run of its own, so it cannot be @inline", if p.is_text(&e) { "a text" } else { "a number" }));
        }
        value = Some(number_seq(std::mem::replace(&mut pipe, Pipe::id()), e));
    }
    let vty = if value.as_ref().is_some_and(|e| p.is_text(e)) { Ty::Text } else { Ty::Num };
    // A call skipped past the time limit gives what it takes: its group input, or the tuple
    // its last parameter takes.
    let takes_tuple = tuple.as_ref().is_some_and(|t| t.positions().is_some()) && p.params.last().and_then(|u| u.ty.as_ref()) == tuple.as_ref();
    if timed && (value.is_some() || tuple.is_some() && !takes_tuple) {
        return Err(format!("{what}: @timed is for a function that gives what it takes, which a call past the time limit gives instead: a group, or the tuple its last parameter takes"));
    }
    let mut params = std::mem::take(&mut p.params);
    if input.is_some() {
        params.pop();
    }
    if kind == DefKind::Inline && params.iter().any(|u| u.ty.as_ref().is_some_and(|t| t.positions().is_some())) {
        return Err(format!("{what}: a tuple parameter is for a def that runs, not @inline"));
    }
    let params: Vec<Param> = params.into_iter().map(|u| Param { name: u.name, ty: u.ty.expect("solve gives every parameter its type"), rep: Rep::One }).collect();
    let gives = super::flow::body_of(&params, input.as_deref(), implicit.as_ref(), value.as_ref(), &pipe).map_err(|e| format!("{name}: {e}"))?;
    let picks = kind == DefKind::Inline && value.is_none() && tuple.is_none() && gives == Some(super::flow::Flow::One);
    used.extend(p.used);
    let (module, name) = super::names::split(&full);
    let (module, name) = (module.to_string(), name.to_string());
    Ok(Definition { name, module, kind, params, pipe, flat, input, step, value, value_ty: vty, implicit, gives: tuple, timed, picks, notes: Vec::new() })
}

/// An error for a tuple type with a position that holds no value a tuple holds.
fn check_tuple(t: &Ty) -> Result<(), String> {
    match t.positions() {
        Some(ts) => {
            ts.iter().try_for_each(check_tuple)?;
            Ty::tuple(ts.to_vec()).map(|_| ())
        }
        None => Ok(()),
    }
}

impl<'a> Elab<'a> {
    /// Whether the body of a definition that is the one item `x` is an expression: it gives
    /// a number where it is a step, or is `inf`.
    fn value_body(&self, x: &super::syntax::Syn) -> bool {
        x.name() == Some("inf") || self.number_item(x)
    }
}

/// The signature of a function `(def (NAME PARAM ...) p)`: its parameters, then the
/// candidates.
pub fn def_sig(name: &str, params: &[Param]) -> Sig {
    Sig {
        name: name.into(),
        module: String::new(),
        params: params.to_vec(),
        input: Some(Param { name: "g".into(), ty: Ty::Group, rep: Rep::One }),
        result: Ty::Group,
        timed: false,
        doc: String::new(),
    }
}

fn def_head(d: &Def) -> String {
    // Numbers and names are known from where they are written; the other types are printed so
    // that the text reads back as the same function.
    let params = d.params.iter().map(|p| match &p.ty {
        Ty::Num | Ty::Text => p.name.clone(),
        t => format!("{}:{t}", p.name),
    });
    let input = d.input.as_ref().map(|g| format!("{g}:{}", d.implicit.clone().unwrap_or(Ty::Group)));
    let head = std::iter::once(super::names::shown_defined(&d.module, &d.name)).chain(params).chain(input).collect::<Vec<_>>().join(" ");
    let attrs = [(d.inline, "@inline "), (d.timed, "@timed ")];
    let attrs: String = attrs.iter().filter(|(on, _)| *on).map(|(_, a)| *a).collect();
    format!("{attrs}({head})")
}

/// `(def (NAME PARAM ...) body)` on one line.
pub fn show_def(d: &Def) -> String {
    format!("(def {} {})", def_head(d), def_body(d, show(&d.body)))
}

/// `show_def` over several lines when it is wider than `WIDTH`.
pub fn pretty_def(d: &Def) -> String {
    let one = show_def(d);
    if one.len() <= WIDTH {
        return one;
    }
    format!("(def {}\n  {})", def_head(d), def_body(d, pretty_at(&d.body, 2)))
}

/// The body `s` of `d` as written: an `@inline` sequence that is not flat in parentheses.
fn def_body(d: &Def, s: String) -> String {
    match &d.value {
        Some(e) => return piped(e).unwrap_or_else(|| show_expr(e, 1)),
        None => {}
    }
    match &*d.body {
        Pipe::Seq(ps) if d.inline && !d.flat && ps.len() > 1 => format!("({s})"),
        _ => s,
    }
}

/// The body of a call of an `@inline` function with its pipeline arguments in place, as the
/// checks of group variables and assignments see it.
pub fn expand<'c>(c: &'c Call, args: &[Pipe]) -> std::borrow::Cow<'c, Pipe> {
    let pipes = args.iter().zip(&c.def.params).map(|(a, p)| p.ty.is_step().then_some(a)).collect();
    let s = Subst { owned: Vec::new(), pipes, runs: false };
    match s.changed(&c.body).expect("no name to put in place") {
        Some(p) => std::borrow::Cow::Owned(p),
        None => std::borrow::Cow::Borrowed(&c.body),
    }
}

/// The body of a call of `def` with `args`: for an `@inline` one with group or term
/// parameters or an input, its own copy that binds them first.
pub(crate) fn instance(def: &Def, args: &[Pipe]) -> Result<Arc<Pipe>, String> {
    if !def.has_names() {
        return Ok(def.body.clone());
    }
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let fresh = |g: &str| format!("{g}#{}", NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed));
    let mut s = Subst { owned: Vec::new(), pipes: vec![None; def.params.len()], runs: true };
    // An `@inline` call shares the caller's group variables, so its input and group arguments
    // are copied under names of its own there.
    let mut binds = Vec::new();
    if let Some(g) = &def.input {
        let n = fresh(g);
        s.owned.push((g.clone(), n.clone()));
        binds.push(Pipe::Bind(Slot::Local(n, Holds::Group), Arc::new(Pipe::id())));
    }
    for (p, a) in def.params.iter().zip(args).filter(|(p, _)| matches!(p.ty, Ty::Group | Ty::Term)) {
        let n = fresh(&p.name);
        s.owned.push((p.name.clone(), n.clone()));
        let value = match p.ty {
            Ty::Term => Pipe::Seq(vec![a.clone(), Pipe::app("group.index", vec![Pipe::Num(0)])]),
            _ => a.clone(),
        };
        binds.push(Pipe::Bind(Slot::Local(n, Holds::Group), Arc::new(value)));
    }
    let body = s.pipe(&def.body)?;
    Ok(Arc::new(match body {
        Pipe::Seq(ps) => Pipe::Seq(binds.into_iter().chain(ps).collect()),
        b => Pipe::Seq(binds.into_iter().chain([b]).collect()),
    }))
}

/// What a copy of a body puts in place: group variables renamed, and by parameter position
/// the pipeline arguments (`expand`). `runs`: the copy runs, so it is made whole, each term at
/// an address of its own (memo keys hold the addresses of function arguments), and its calls
/// get their `direct` bodies; else it is only read by the checks.
pub(crate) struct Subst<'s> {
    owned: Vec<(String, String)>,
    pipes: Vec<Option<&'s Pipe>>,
    runs: bool,
}

impl<'s> Subst<'s> {
    fn renamed(&self, n: &str) -> Option<&String> {
        self.owned.iter().find(|(p, _)| p == n).map(|(_, a)| a)
    }

    fn name(&self, n: &str) -> String {
        self.renamed(n).map_or(n, |a| a).to_string()
    }

    /// Whether the copy of `p` puts anything in place.
    fn touches(&self, p: &Pipe) -> bool {
        let one = |q: &Pipe| self.touches(q);
        match p {
            Pipe::Name(n) | Pipe::Var(Slot::Local(n, Holds::Group)) => self.renamed(n).is_some(),
            Pipe::Var(Slot::Param(i, _)) => self.pipes.get(*i).copied().flatten().is_some(),
            Pipe::App(Fun::Def(c), args) if args.len() < c.def.params.len() => false,
            Pipe::App(_, ps) => ps.iter().any(one),
            Pipe::Seq(ps) => ps.iter().any(one),
            Pipe::Tuple(ps) => ps.iter().any(|(q, _)| one(q)),
            Pipe::Unpack(slots, q) => slots.iter().any(|x| matches!(x, Slot::Local(n, Holds::Group) if self.renamed(n).is_some())) || one(q),
            Pipe::Bind(Slot::Local(n, Holds::Group), q) => self.renamed(n).is_some() || one(q),
            Pipe::Index(q, _) | Pipe::Bind(_, q) | Pipe::FnValue(q) => one(q),
            Pipe::Apply(a) => match &a.head {
                super::ast::Head::Call { call, written, .. } => one(call) || one(written),
                super::ast::Head::Value(h, args) => one(h) || args.iter().any(|(q, _)| one(q)),
            },
            Pipe::Num(_) | Pipe::Text(_) | Pipe::Var(_) => false,
        }
    }

    /// The copy of `p` for the checks: `None` where it is `p`, else `p` with the parts that
    /// change made anew and the others shared.
    fn changed(&self, p: &Pipe) -> Result<Option<Pipe>, String> {
        Ok(match self.touches(p) {
            false => None,
            true => Some(self.pipe(p)?),
        })
    }

    pub(crate) fn pipe(&self, p: &Pipe) -> Result<Pipe, String> {
        if !self.runs && !self.touches(p) {
            return Ok(p.clone());
        }
        let all = |ps: &[Pipe]| ps.iter().map(|q| self.pipe(q)).collect::<Result<Vec<_>, String>>();
        Ok(match p {
            Pipe::Name(n) => Pipe::Name(self.name(n)),
            Pipe::Var(Slot::Local(n, Holds::Group)) => group(self.name(n)),
            Pipe::Var(Slot::Param(i, _)) => self.pipes.get(*i).copied().flatten().map_or_else(|| p.clone(), Pipe::clone),
            Pipe::App(f @ (Fun::Builtin(_) | Fun::Op(..)), args) => Pipe::App(f.clone(), all(args)?.into()),
            Pipe::App(Fun::Def(c), args) if args.len() < c.def.params.len() => p.clone(),
            Pipe::App(Fun::Def(c), args) => self.call(c, args)?,
            Pipe::Seq(ps) => Pipe::Seq(all(ps)?),
            Pipe::Tuple(ps) => Pipe::Tuple(ps.iter().map(|(q, t)| Ok((self.pipe(q)?, t.clone()))).collect::<Result<Vec<_>, String>>()?.into()),
            Pipe::Index(q, i) => Pipe::Index(Arc::new(self.pipe(q)?), *i),
            Pipe::Unpack(slots, q) => {
                let slots = slots.iter().map(|x| match x {
                    Slot::Local(n, Holds::Group) => Slot::Local(self.name(n), Holds::Group),
                    x => x.clone(),
                });
                Pipe::Unpack(slots.collect(), Arc::new(self.pipe(q)?))
            }
            Pipe::Bind(Slot::Local(n, Holds::Group), q) => Pipe::Bind(Slot::Local(self.name(n), Holds::Group), Arc::new(self.pipe(q)?)),
            Pipe::Bind(x, q) => Pipe::Bind(x.clone(), Arc::new(self.pipe(q)?)),
            Pipe::FnValue(q) => Pipe::FnValue(Arc::new(self.pipe(q)?)),
            Pipe::Apply(a) => Pipe::Apply(Arc::new(a.map(|q| self.pipe(q))?)),
            Pipe::Num(_) | Pipe::Text(_) | Pipe::Var(_) => p.clone(),
        })
    }

    fn call(&self, c: &Call, given: &[Pipe]) -> Result<Pipe, String> {
        let args = given.iter().map(|a| self.pipe(a)).collect::<Result<Vec<_>, String>>()?;
        let changed = args.iter().zip(given).any(|(a, b)| self.touches(b) && a != b);
        let body = if c.def.has_names() || changed { instance(&c.def, &args)? } else { c.body.clone() };
        let direct = match changed {
            true if self.runs => direct(&c.def, &args),
            true => None,
            false => c.direct.clone(),
        };
        Ok(Pipe::App(Fun::Def(Arc::new(Call { def: c.def.clone(), body, direct })), args.into()))
    }
}

/// The body of the `@inline` call of `def` with `args` with each argument in place of its
/// parameter, where running it in the caller's run is the same as the call: numbers and texts
/// written as literals, variables that only assignments change and none in the body or an
/// argument does, group variables that neither the body nor an argument binds or names,
/// pipelines that are not function values or arguments given to one, and the input only where
/// the body starts from it and reads it nowhere else. `None` otherwise.
fn direct(def: &Def, args: &[Pipe]) -> Option<Arc<Pipe>> {
    if !def.inline || args.len() != def.params.len() {
        return None;
    }
    let assigned = |i: usize| std::iter::once(&*def.body).chain(args).any(|q| any(q, true, &mut |b| matches!(b, Pipe::Bind(Slot::Global(j), _) if *j == i)));
    let mut s = Subst { owned: Vec::new(), pipes: vec![None; args.len()], runs: true };
    for (i, (p, a)) in def.params.iter().zip(args).enumerate() {
        match (&p.ty, a) {
            (Ty::Num, Pipe::Num(_)) | (Ty::Text, Pipe::Text(_)) => s.pipes[i] = Some(a),
            (Ty::Num, Pipe::Var(Slot::Global(j))) if !matches!(super::vars::kind(*j), super::vars::VarKind::Budget | super::vars::VarKind::Deadline) && !assigned(*j) => s.pipes[i] = Some(a),
            (Ty::Group, Pipe::Var(Slot::Local(r, Holds::Group))) => {
                if names(&def.body, r, *r != p.name) || args.iter().any(|q| names(q, r, false)) {
                    return None;
                }
                s.owned.push((p.name.clone(), r.clone()));
            }
            (t, a) if (t.is_step() || matches!(t, Ty::Fn(..))) && !matches!(a, Pipe::Apply(_) | Pipe::FnValue(_)) && !any(a, true, &mut |q| matches!(q, Pipe::Var(Slot::Given(_)))) => s.pipes[i] = Some(a),
            _ => return None,
        }
    }
    if any(&def.body, false, &mut |q| matches!(q, Pipe::Var(Slot::Param(i, _)) if s.pipes[*i].is_none())) {
        return None;
    }
    let body = match &def.input {
        None => (*def.body).clone(),
        Some(g) => {
            let Pipe::Seq(ps) = &*def.body else { return None };
            let rest = match ps.split_first() {
                Some((Pipe::Var(Slot::Local(n, Holds::Group)), rest)) if n == g && !rest.iter().any(|q| names(q, g, true)) => rest,
                _ => return None,
            };
            match rest {
                [q] if !matches!(q, Pipe::Seq(_)) => q.clone(),
                rest => Pipe::Seq(rest.to_vec()),
            }
        }
    };
    s.pipe(&body).ok().map(Arc::new)
}

/// Whether `p` names the local variable `n`: reads it (`reads`), or else only binds it.
fn names(p: &Pipe, n: &str, reads: bool) -> bool {
    let named = |m: &String| m == n;
    any(p, true, &mut |q| match q {
        Pipe::Bind(Slot::Local(m, _), _) | Pipe::Name(m) => named(m),
        Pipe::Unpack(slots, _) => slots.iter().any(|x| matches!(x, Slot::Local(m, _) if named(m))),
        Pipe::Var(Slot::Local(m, _)) => reads && named(m),
        _ => false,
    })
}

/// Whether `f` holds for `p` or a term inside it; with `bodies` also inside the bodies of the
/// `@inline` calls, which run in the same run.
fn any(p: &Pipe, bodies: bool, f: &mut dyn FnMut(&Pipe) -> bool) -> bool {
    if f(p) {
        return true;
    }
    match p {
        Pipe::App(fun, args) => {
            any_of(args.iter(), bodies, f)
                || match fun {
                    Fun::Def(c) if bodies && c.def.inline => any(&c.body, bodies, f),
                    _ => false,
                }
        }
        Pipe::Seq(ps) => any_of(ps.iter(), bodies, f),
        Pipe::Tuple(ps) => any_of(ps.iter().map(|(q, _)| q), bodies, f),
        Pipe::Bind(_, q) | Pipe::Index(q, _) | Pipe::Unpack(_, q) | Pipe::FnValue(q) => any(q, bodies, f),
        Pipe::Apply(a) => match &a.head {
            super::ast::Head::Call { call, .. } => any(call, bodies, f),
            super::ast::Head::Value(h, args) => any_of(std::iter::once(h).chain(args.iter().map(|(q, _)| q)), bodies, f),
        },
        Pipe::Num(_) | Pipe::Name(_) | Pipe::Text(_) | Pipe::Var(_) => false,
    }
}

fn any_of<'p>(mut ps: impl Iterator<Item = &'p Pipe>, bodies: bool, f: &mut dyn FnMut(&Pipe) -> bool) -> bool {
    ps.any(|q| any(q, bodies, f))
}

/// Whether the expression `e` runs steps: a pipeline other than a group value inside it.
pub fn has_steps(e: &Pipe) -> bool {
    let group = |p: &Pipe| matches!(p, Pipe::Var(Slot::Local(_, Holds::Group)));
    match e {
        Pipe::Seq(ps) => !matches!(&ps[..ps.len() - 1], [g] if group(g)) || has_steps(&ps[ps.len() - 1]),
        Pipe::App(f, args) => args.iter().enumerate().any(|(i, a)| match f.param_ty(args, i) {
            Some(t) if !t.is_step() => has_steps(a),
            _ if a.picks() => has_steps(a),
            _ => !group(a),
        }),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::passes::Passes;

    #[test]
    fn a_def_call_is_an_application() {
        let p = Passes::parse("(def (f n:num) n + 1) (def (g p:group->group) p | rewrite) prepass=(if (f 2) (g tfunc) id)").unwrap();
        let Pipe::App(Fun::Builtin(b), args) = &p.prepass() else { panic!("{:?}", p.prepass()) };
        assert_eq!(b.name, "if");
        let Some((f, [two])) = args[0].call() else { panic!("{:?}", args[0]) };
        assert_eq!((f.def.name.as_str(), two), ("f", &Pipe::Num(2)));
        let Some((g, [tfunc])) = args[1].call() else { panic!("{:?}", args[1]) };
        assert_eq!((g.def.name.as_str(), show(tfunc).as_str()), ("g", "tfunc"));
        assert_eq!(show(&p.prepass()), "(if (f 2) (g tfunc) id)");
    }

    #[test]
    fn inline_calls_run_in_place_where_that_is_the_same() {
        let p = Passes::parse("(def @inline (k n p:group->group) (if (n > 1) p id)) (def @inline (two r:group p:group->group) p | (union id r)) prepass=(r = id) | (filter (size < (size (main r)))) | (k 2 rewrite) | (k rewrites rewrite) | (two r rewrite) | (two r (r = id)) | main").unwrap();
        let mut shown = Vec::new();
        any(&p.prepass(), false, &mut |q| {
            if let Some((c, _)) = q.call().filter(|(c, _)| c.def.inline) {
                shown.push(format!("{}: {}", c.def.name, c.direct.as_deref().map_or("-".into(), show)));
            }
            false
        });
        assert_eq!(shown, ["main: (group.index 0)", "k: (if (2 > 1) rewrite id)", "k: -", "two: rewrite | (union id r)", "two: -", "main: (group.index 0)"]);
        assert_eq!(show(&p.prepass()), "r = id | (filter (size < (size (main r)))) | (k 2 rewrite) | (k rewrites rewrite) | (two r rewrite) | (two r (r = id)) | main", "printed as written");
    }

    #[test]
    fn a_definition_read_alone_checks_what_its_steps_take() {
        let e = parse_definition("(def (f k:num) (if (size <= k) lowbits id))", &Defs::default(), &mut Vec::new()).err().unwrap();
        assert!(e.starts_with("f: size takes t:term and gives num; its input here is a group"), "{e}");
    }
}
