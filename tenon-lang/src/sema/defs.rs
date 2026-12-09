//! Definitions: `(def ...)`, the functions they define, the types of their
//! parameters inferred from the body, and their calls with the arguments put in place.

use super::ast::{Fun, Holds, Pipe, Slot, WIDTH, pretty_at, show, starts_with_value, value_ty};
use super::elab::{Elab, Stages, list, seq_of};
use crate::parse::names::{get, step as resolve};

use super::infer::ParamUse;
use crate::parse::lexer::{Token, lex};
use crate::sym::{Full, Name, Sym};
use crate::parse::syntax::{DefItem, Head, Node};
use crate::types::tuples::fill;
use crate::types::{Param, Rep, Sig, Ty};
use crate::interp::vars::var_index;
use std::sync::Arc;

/// A function `(def (NAME PARAM ...) body)` defined in a program or a library.
#[derive(Debug, PartialEq)]
pub struct Def {
    pub name: Sym,
    /// The module it is defined in.
    pub module: Sym,
    /// The parameters written, the last parameter the body starts from aside, their types inferred
    /// from the body or written.
    pub params: Vec<crate::types::Param>,
    /// The body.
    pub body: std::sync::Arc<Pipe>,
    /// The body as a pipeline on the value it is given: without the last parameter it starts from
    /// where it reads it nowhere else, else `body`.
    pub pipeline: std::sync::Arc<Pipe>,
    /// `(def @inline ...)`: a call runs in the caller's run, its steps in the caller's
    /// sequence.
    pub inline: bool,
    pub flat: bool,
    /// The last parameter when it is the value the body starts from (`(def (f p g) g |> ...)`),
    /// bound to the step's value; `None` where the body runs on that value as it is (the last
    /// parameter left implicit) or reads none.
    pub last: Option<Sym>,
    /// The body is a value written out (`n + 1`, `size <= k`), read where its call is.
    pub expr: bool,
    /// The `@convert` what the body gives takes to be the result an earlier definition of the
    /// name gives.
    pub out: Option<Arc<super::ast::RoleCall>>,
    /// The signature, which the rest of what a call needs follows from.
    pub sig: Sig,
    /// The position in `Compiled::defs`, which a later definition of the name takes over; a call
    /// of one that is not `inline` runs the definition there when it runs.
    pub slot: Option<usize>,
    /// For an `@inline` one, the types its head writes for its parameters, the last one last.
    pub written: Vec<Option<Ty>>,
    /// Declared for the calls of the bodies of a group read together, before their check: the
    /// types its head leaves open are the check's to give (`declared`).
    pub open: bool,
    /// Its constraints, which the source it is in settles.
    pub wheres: crate::types::traits::WhereCell,
    /// A method of an implementation, not a name of its module.
    pub method: bool,
    /// For a `@junction` or `@convert` one, its role and its signature inferred from its body.
    pub role: Option<RoleSig>,
    /// The types the check records on its body.
    pub(crate) recorded: super::infer::Recorded,
    /// What a function argument that is a call of it alone tells itself apart by (`fun::serial`).
    pub(crate) serial: crate::host::fun::Serial,
    pub(crate) count: crate::interp::live::Counted,
    /// What a call is given, found where it is first needed.
    pub(crate) frame: Lazy<crate::ir::rules::DefFrame>,
}

/// The role of an `@inline` def written `@junction` or `@convert`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    Junction,
    Convert,
}

impl Role {
    pub fn attr(self) -> &'static str {
        match self {
            Role::Junction => "@junction",
            Role::Convert => "@convert",
        }
    }

    pub(crate) fn arity(self) -> usize {
        match self {
            Role::Junction => 2,
            Role::Convert => 1,
        }
    }

    /// The parameters it takes, for errors.
    pub(crate) fn shape(self) -> &'static str {
        match self {
            Role::Junction => {
                "a @junction def takes two parameters, the step, a function, and then the value \
                 that flows to it: (NAME step x)"
            }
            Role::Convert => "a @convert def takes one parameter, the value it converts: (NAME x)",
        }
    }
}

/// The role of a `@junction` or `@convert` def and the signature its body gives, checked as
/// that of a def that runs on its own with no data flow between its steps.
#[derive(Clone, Debug, PartialEq)]
pub struct RoleSig {
    pub role: Role,
    pub sig: Sig,
    pub wheres: crate::types::traits::WhereCell,
    /// The item as written, on one line: the body read prints `(step x)` as `x |> step`, which
    /// a junction body cannot have.
    pub text: Arc<str>,
    /// The function its body is, checked on its own, which a run calls where it is chosen.
    pub run: Arc<Def>,
    /// Its calls need implementations, which its constraints may then hold.
    pub needs: bool,
    /// How a run calls it where its constraints need no dictionaries, made once.
    pub shared: Shared,
}

/// A `RoleSig::shared`, which comparisons and copies of the definition do not look at; weak,
/// since the call holds the definition.
#[derive(Debug, Default)]
pub struct Shared(pub std::sync::Mutex<std::sync::Weak<super::ast::RoleCall>>);

impl Clone for Shared {
    fn clone(&self) -> Shared {
        Shared(std::sync::Mutex::new(self.0.lock().unwrap_or_else(|e| e.into_inner()).clone()))
    }
}

impl PartialEq for Shared {
    fn eq(&self, _: &Shared) -> bool {
        true
    }
}

impl RoleSig {
    /// The types it is chosen by: the value that flows and the step for a `@junction`, the type
    /// it converts from and the one it gives for a `@convert`.
    pub(crate) fn pattern(&self) -> (Ty, Ty) {
        let from = self.sig.last.as_ref().map_or(Ty::Nothing, |p| p.ty.clone());
        match self.role {
            Role::Junction => (from, self.sig.params.first().map_or(Ty::Nothing, |p| p.ty.clone())),
            Role::Convert => (from, self.sig.result.clone()),
        }
    }

    pub(crate) fn sig(&self) -> Sig {
        Sig { wheres: self.wheres.get(), ..self.sig.clone() }
    }
}

impl Def {
    /// The function the definition item `d` defines with the body `body` at `slot`.
    pub fn of(d: &Definition, body: Arc<Pipe>, slot: Option<usize>) -> Def {
        let inline = d.kind == DefKind::Inline;
        let pipeline = without_last(d.last, &body).unwrap_or_else(|| body.clone());
        Def {
            name: d.name, module: d.module, params: d.params.clone(), body,
            pipeline, inline, flat: inline, last: d.last, expr: d.expr, out: d.out.clone(),
            sig: Sig { settles: crate::types::Settles(Some(d.wheres.clone())), ..make_sig(d) }, slot, written: if inline { d.written.clone() } else { Vec::new() },
            open: false, wheres: d.wheres.clone(), method: false, role: d.role.clone(), recorded: d.recorded.clone(),
            serial: crate::host::fun::Serial::new(), count: crate::interp::live::Counted::new(crate::interp::live::Kind::Def),
            frame: Default::default(),
        }
    }

    /// The place of the function `name` of `module` kept in the program until its definition
    /// is read.
    pub fn placeholder(name: Sym, module: Sym) -> Def {
        let body = Arc::new(super::ast::given_value());
        let sig = Sig { name, module, params: Vec::new(), last: None, result: Ty::Nothing, pure: false, doc: crate::types::no_doc(), wheres: Vec::new(), settles: Default::default() };
        Def {
            name, module, params: Vec::new(), body: body.clone(),
            pipeline: body, inline: false, flat: false, last: None, expr: false,
            out: None, sig, slot: None, written: Vec::new(), open: false,
            wheres: Default::default(), method: false, role: None, recorded: Default::default(),
            serial: crate::host::fun::Serial::new(), count: crate::interp::live::Counted::new(crate::interp::live::Kind::Def),
            frame: Default::default(),
        }
    }

    /// The same function with its body as `settled` puts it.
    pub(crate) fn settled(&self, settled: &Settled) -> Result<Def, String> {
        let body = Arc::new(settled.pipe(&self.body)?);
        let pipeline = without_last(self.last, &body).unwrap_or_else(|| body.clone());
        Ok(Def {
            name: self.name, module: self.module, params: self.params.clone(), body,
            pipeline, inline: self.inline, flat: self.flat, last: self.last,
            expr: self.expr, out: self.out.clone(), sig: self.sig.clone(), slot: self.slot,
            written: self.written.clone(), open: false, wheres: self.wheres.clone(),
            method: self.method, role: self.role.clone(), recorded: self.recorded.clone(),
            serial: crate::host::fun::Serial::new(), count: crate::interp::live::Counted::new(crate::interp::live::Kind::Def),
            frame: Default::default(),
        })
    }

    /// What a call is given.
    #[inline]
    pub(crate) fn frame(&self) -> &crate::ir::rules::DefFrame {
        self.frame.0.get_or_init(|| crate::ir::rules::DefFrame::of(self))
    }

    /// `MODULE.NAME`.
    pub fn full(&self) -> Full {
        Full::new(self.module, self.name)
    }

    /// Whether its full name is `f`, written `M.n`.
    pub fn is(&self, f: &str) -> bool {
        crate::parse::names::qualified(f).is_some_and(|(m, n)| self.module == m && self.name == n)
    }

    /// Whether its full name is `f`.
    pub(crate) fn is_full(&self, f: Full) -> bool {
        self.module == f.module && self.name == f.name
    }

    /// The name as the parse under way writes it (`names::shown`).
    pub fn shown(&self) -> String {
        crate::parse::names::shown(self.module, self.name)
    }

    /// Whether a call takes the step's value: its signature's last parameter is no parameter
    /// written.
    pub fn step(&self) -> bool {
        self.sig.last.is_some() && self.sig.params.len() == self.params.len()
    }

    /// The type of the step's value the body of a function that gives a number, a text, a
    /// tuple or a function value reads where a call leaves it out (`(def (under k) size <= k)`).
    pub fn implicit(&self) -> Option<&Ty> {
        let reads = (self.expr || self.gives().is_some()) && self.step();
        self.sig.last.as_ref().filter(|_| reads).map(|i| &i.ty)
    }

    /// The type of the tuple or the function value the body gives; `None` for a function that
    /// gives any other value.
    pub fn gives(&self) -> Option<&Ty> {
        Some(&self.sig.result).filter(|t| matches!(t, Ty::Tuple(_) | Ty::Fn(..)))
    }

    /// Whether the body of an `@inline` function gives one element or none (`main`), as
    /// `index` does.
    pub fn picks(&self) -> bool {
        self.inline && !self.expr && self.gives().is_none() && self.body.picks()
    }

    /// The type of the step's value a call takes (`Ty::Nothing` for none).
    pub fn in_ty(&self) -> &Ty {
        match &self.sig.last {
            Some(i) if self.step() => &i.ty,
            _ => &crate::types::NOTHING,
        }
    }

    /// The type of what a call gives.
    pub fn result(&self) -> &Ty {
        &self.sig.result
    }

    /// Whether a call runs the definition at `slot` when it runs, not the one it was read with.
    pub fn late(&self) -> bool {
        self.slot.is_some() && !self.inline
    }

    /// Whether a run of `pipeline` alone is a call: no parameters, a last parameter only the start
    /// of the body reads.
    pub fn bare(&self) -> bool {
        self.params.is_empty() && !self.expr && self.gives().is_none() && (self.last.is_none() || !Arc::ptr_eq(&self.pipeline, &self.body))
    }

    /// Whether a call has its own copy of the body: an `inline` one with a value parameter
    /// or a last parameter, which it binds under names of its own in the caller's run.
    pub fn has_names(&self) -> bool {
        self.inline && (self.params.iter().any(|p| !matches!(p.ty, Ty::Fn(..))) || self.last.is_some())
    }

    /// The variables bound when the body starts: the value parameters and the last parameter.
    pub fn bound(&self) -> Vec<Sym> {
        let values = self.params.iter().filter(|p| !matches!(p.ty, Ty::Fn(..))).map(|p| p.name);
        values.chain(self.last).collect()
    }
}

/// The `Def` an `App` calls, and the body a call runs. The `App`'s arguments are one per
/// parameter: a value evaluated once at the call on the previous step's output, or a function.
#[derive(Debug)]
pub struct Call {
    pub def: std::sync::Arc<Def>,
    /// For an `@inline` call, its own copy of the body with cells of its own, which the check
    /// of the call checks as the body put in place (`flow`); else the definition's body.
    pub own: std::sync::Arc<Pipe>,
    /// What a call runs: for an `@inline` one with value parameters or a last parameter, `own`
    /// binding them first under names of its own (sharing its cells), else `own`.
    pub body: std::sync::Arc<Pipe>,
    /// For an `@inline` call, the types the check of its body there gives: its parameters,
    /// the value its body starts on and its result, as a tuple.
    pub types: super::ast::TyCell,
    /// For an `@inline` call whose run is the same with its arguments put in place of its
    /// parameters (`direct`): that body, which runs in the caller's run without a frame; made
    /// once the check has written the cells it reads.
    direct: std::sync::OnceLock<Option<std::sync::Arc<Pipe>>>,
    /// For a call of an `@inline` function named by an operator: `own` with its parameters
    /// named by its operands, which the check reads.
    pub(crate) operands: std::sync::OnceLock<std::sync::Arc<super::ast::Operands>>,
    /// For an `@inline` call with a last parameter, whether it was written as its last
    /// argument, `(main r)`, not as the step before it, `r |> main`; only how it prints.
    pub last_written: bool,
}

/// The body is made from the function and the arguments (an `@inline` one with a last
/// parameter binds it under a name of its own for each call); the `App` compares the arguments. A
/// late call runs the definition at its place.
impl PartialEq for Call {
    fn eq(&self, o: &Call) -> bool {
        match self.def.late() && o.def.late() {
            true => self.def.slot == o.def.slot && self.def.name == o.def.name && self.def.module == o.def.module,
            false => self.def == o.def,
        }
    }
}

impl Call {
    /// The call of `def` with `args`; an `@inline` one with a copy of the body of its own.
    pub fn new(def: &Arc<Def>, args: &[Pipe]) -> Result<Call, String> {
        let own = match def.inline {
            true => Arc::new(Subst::fresh().pipe(&def.body)?),
            false => def.body.clone(),
        };
        Ok(Call { def: def.clone(), body: instance(def, &own, args)?, own, types: Default::default(), direct: Default::default(), operands: Default::default(), last_written: false })
    }

    /// The same call, its last parameter written as its last argument.
    pub fn last_written(&self) -> Call {
        Call { def: self.def.clone(), own: self.own.clone(), body: self.body.clone(), types: self.types.clone(), direct: Default::default(), operands: Default::default(), last_written: true }
    }

    /// The same call, checked, with the arguments `args` read at the run.
    pub fn with_args(&self, args: &[Pipe]) -> Result<Call, String> {
        Ok(Call { def: self.def.clone(), own: self.own.clone(), body: instance(&self.def, &self.own, args)?, types: self.types.clone(), direct: Default::default(), operands: Default::default(), last_written: self.last_written })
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
        let c = Call::new(def, &[]).unwrap_or_else(|e| unreachable!("a call without arguments puts no name in place: {e}"));
        Pipe::App(Fun::Def(std::sync::Arc::new(c)), Vec::new().into())
    }

    /// For an `@inline` call with `args`, its body with the arguments in place where that runs
    /// as the call (`direct`).
    pub fn direct(&self, args: &[Pipe]) -> Option<&Arc<Pipe>> {
        self.direct.get_or_init(|| direct(self, args)).as_ref()
    }

    /// The types the check of an `@inline` call gives its parameters (the last one among them
    /// where the head writes it), the value its body starts on and its result.
    pub fn checked(&self) -> Option<(Vec<Ty>, Ty, Ty)> {
        let t = self.types.get()?;
        let mut ts = t.positions()?.to_vec();
        let result = ts.pop()?;
        let last = ts.pop()?;
        Some((ts, last, result))
    }

    /// The parameters of the function, for an `@inline` call of the types its check there
    /// gives them.
    pub fn params(&self) -> std::borrow::Cow<'_, [Param]> {
        match self.checked() {
            Some((ts, ..)) if self.def.inline => std::borrow::Cow::Owned(self.def.params.iter().zip(ts).map(|(p, ty)| Param { ty, ..p.clone() }).collect()),
            _ => std::borrow::Cow::Borrowed(&self.def.params),
        }
    }
}

/// What a name `(def ...)` defined stands for.
#[derive(Clone)]
pub struct Named {
    pub flat: bool,
    /// Defined by `(def (NAME ...) p)`: a function called as a run of its own.
    pub run: bool,
    /// The parameters, their types inferred from the body.
    pub params: Vec<Param>,
    /// The function `(def (NAME ...) p)` defines.
    pub def: Option<Arc<Def>>,
    /// For an `@inline` function put in place whose body starts from its last parameter: that
    /// parameter, which a call gives or leaves to the previous step's output (`main`).
    pub last: Option<Sym>,
    /// The signature of the function.
    pub sig: Sig,
    /// The signature its arguments are read by: every parameter, then the last one.
    pub reading: Sig,
}

impl Named {
    /// What the name of the function `def` stands for: its parameters `params` and its `last`
    /// put in place.
    pub fn of(run: bool, params: Vec<Param>, def: Arc<Def>, last: Option<Sym>) -> Named {
        let sig = sig_of(&def);
        let mut reading = def_sig(def.name, &params);
        reading.module = def.module;
        Named { flat: false, run, params, def: Some(def), last, sig, reading }
    }

    /// The call of the function without arguments.
    pub fn pipe(&self) -> Pipe {
        Call::bare(self.def.as_ref().expect("a function defined"))
    }
}

/// The functions `def` defined, by full name; a name written is looked up by what it stands
/// for (`names::resolve`). The `@junction` and `@convert` ones are apart, under no name a program
/// writes: they are not called by name.
#[derive(Clone, Default)]
pub struct Defs {
    named: crate::hash::FastMap<Full, Arc<Named>>,
    roles: crate::hash::FastMap<Full, Arc<Named>>,
    role_defs: Vec<Arc<Def>>,
}

impl Defs {
    /// The function the name `w` stands for.
    pub fn get(&self, w: Sym) -> Option<&Named> {
        self.named.get(&crate::parse::names::resolve(w)?).map(|n| &**n)
    }

    /// Whether the name `w` stands for a function defined.
    pub fn contains_key(&self, w: Sym) -> bool {
        self.get(w).is_some()
    }

    /// The function of the full name `f`.
    pub fn get_full(&self, f: Full) -> Option<&Named> {
        self.named.get(&f).map(|n| &**n)
    }

    /// Defines the function of the full name `f`, in its module of the parse under way; a
    /// `@junction` or `@convert` one apart.
    pub fn insert(&mut self, f: Full, n: Named) {
        if let Some(d) = n.def.as_ref().filter(|d| d.role.is_some()) {
            self.role_defs.retain(|e| !e.is_full(f));
            self.role_defs.push(d.clone());
            self.roles.insert(f, Arc::new(n));
            return;
        }
        crate::parse::names::define(f.module, f.name);
        self.named.insert(f, Arc::new(n));
    }

    /// The `@junction` or `@convert` definition of the full name `f`.
    pub(crate) fn get_role(&self, f: Full) -> Option<&Named> {
        self.roles.get(&f).map(|n| &**n)
    }

    pub fn len(&self) -> usize {
        self.named.len() + self.roles.len()
    }

    /// The `@junction` and `@convert` definitions.
    pub(crate) fn roles(&self) -> impl Iterator<Item = &Arc<Def>> {
        self.role_defs.iter()
    }

}

impl std::ops::Index<Sym> for Defs {
    type Output = Named;

    /// The function the name `w` stands for, which must be defined.
    fn index(&self, w: Sym) -> &Named {
        self.get(w).unwrap_or_else(|| panic!("{w} is not defined"))
    }
}

/// The full name a definition of `w` defines (`names::defined`); for a `@junction` or `@convert`
/// one, which is no name of its module, also one of another module defined so before.
pub(crate) fn role_defined(w: Sym, role: bool, defs: &Defs) -> Result<Full, String> {
    match crate::parse::names::split_sym(w).filter(|_| role) {
        Some((m, n)) if defs.get_role(Full::new(m, n)).is_some() => Ok(Full::new(m, n)),
        _ => crate::parse::names::defined(w),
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
    pub name: Sym,
    pub module: Sym,
    pub kind: DefKind,
    pub params: Vec<Param>,
    pub pipe: Pipe,
    /// The last parameter when the body starts from it, not among `params`.
    pub last: Option<Sym>,
    /// A call takes the previous step's output.
    pub step: bool,
    /// The body is a value written out (`Def::expr`).
    pub expr: bool,
    /// The value a body that gives a number reads where it is not written (`size <= k`), so
    /// that the function takes it implicitly.
    pub implicit: Option<Ty>,
    /// The types of its last parameter and result.
    pub in_ty: Ty,
    pub result: Ty,
    /// The `@convert` what the body gives takes to be the result an earlier definition gives.
    pub out: Option<Arc<super::ast::RoleCall>>,
    /// Warnings of reading it.
    pub notes: Vec<String>,
    /// Its constraints, which the source it is in settles from `obs`, the needs of its calls,
    /// and those of the definition it replaces, with its signature.
    pub wheres: crate::types::traits::WhereCell,
    pub(crate) obs: Vec<crate::types::traits::Ob>,
    pub(crate) before: Option<(crate::types::traits::WhereCell, Sig)>,
    /// The types its head writes for its parameters.
    pub written: Vec<Option<Ty>>,
    /// For a `@junction` or `@convert` def, its role and signature, and what the calls in its
    /// body need of the implementations.
    pub role: Option<RoleSig>,
    pub(crate) role_obs: Vec<crate::types::traits::Ob>,
    /// The types the check records on its body.
    pub(crate) recorded: super::infer::Recorded,
}

/// `body` without the last parameter `g` it starts from, where it reads it nowhere else.
fn without_last(g: Option<Sym>, body: &Pipe) -> Option<Arc<Pipe>> {
    let (g, Pipe::Seq(ps)) = (g?, body) else { return None };
    let rest = match ps.split_first() {
        Some((Pipe::Var(Slot::Local(n, Holds::Value)), rest)) if *n == g && !rest.iter().any(|q| names(q, g.into(), true)) => rest,
        _ => return None,
    };
    Some(Arc::new(match rest {
        [q] => q.clone(),
        rest => Pipe::Seq(ps.with_value(rest)),
    }))
}

/// The signature of the function `d` defined: its parameters and its last one (`g` where the
/// last parameter is implicit, none for a value the body gives without one), its result the type of
/// the value the body gives.
pub fn sig_of(d: &Def) -> Sig {
    let mut s = d.sig.clone();
    s.wheres = d.wheres.get();
    s
}

/// The comment written before a `def` (`--show-builtins`, a session's `show`): its signature, or
/// for an `@inline` one, which is a macro without a signature of its own, its head as written
/// (`@inline (lim n p:[term]->[term])`), for a `@junction` or `@convert` one the signature its
/// body gives after the attribute; `full`: the name with its module.
pub fn sig_comment(d: &Def, full: bool) -> String {
    if let Some(r) = &d.role {
        let s = r.sig();
        return format!("{} {}", r.role.attr(), if full { s.full_written() } else { s.to_string() });
    }
    if !d.inline {
        let s = sig_of(d);
        return if full { s.full_written() } else { s.to_string() };
    }
    let name = if full { d.full().to_string() } else { crate::parse::names::shown_defined(d.module, d.name) };
    format!("@inline {}", written_head(d, name))
}

/// `(NAME PARAM ...)` of the `@inline` function `d`, each parameter with the type its head
/// writes.
fn written_head(d: &Def, name: String) -> String {
    let names = d.params.iter().map(|p| p.name.as_str()).chain(d.last.map(Sym::as_str));
    let params = names.zip(d.written.iter().chain(std::iter::repeat(&None))).map(|(n, t)| match t {
        Some(t) => format!("{n}:{t}"),
        None => n.to_string(),
    });
    let head = std::iter::once(name).chain(params).collect::<Vec<_>>().join(" ");
    format!("({head})")
}

/// `sig_of` without a copy.
pub fn sig_ref(d: &Def) -> &Sig {
    &d.sig
}

fn make_sig(d: &Definition) -> Sig {
    let mut sig = def_sig(d.name, &d.params);
    sig.module = d.module;
    if d.result == Ty::Nothing {
        sig.last = sig.params.pop();
        sig.result = Ty::Nothing;
        return sig;
    }
    // A function that runs on its own takes only the parameters its head writes.
    if d.kind == DefKind::Run && !d.step {
        sig.last = sig.params.pop();
        sig.result = d.result.clone();
        return sig;
    }
    let from_param = d.last.is_none() && !d.step && (!d.params.is_empty() || d.expr);
    if let Some(g) = d.last {
        sig.last.as_mut().unwrap().name = g;
    } else if from_param {
        sig.last = sig.params.pop();
    }
    sig.result = d.result.clone();
    if let Some(t) = &d.implicit {
        let name = d.last.unwrap_or(Sym::X);
        sig.last = Some(Param { name, ty: t.clone(), rep: Rep::One, tail: false, literal: false });
    }
    if d.in_ty == Ty::Nothing {
        sig.last = None;
    }
    if let Some(i) = sig.last.as_mut().filter(|_| d.in_ty != Ty::Nothing && (!from_param || d.implicit.is_some())) {
        i.ty = d.in_ty.clone();
    }
    sig
}

/// Whether `p` starts with a value, past the assignments before it whose right sides `value`.
fn starts_past_binds(p: &Pipe, value: impl Fn(&Pipe) -> bool) -> bool {
    let Pipe::Seq(ps) = p else { return starts_with_value(p) };
    let binds = |q: &&Pipe| matches!(q, Pipe::Bind(_, r, _) | Pipe::Unpack(_, r) if value(r));
    ps.iter().find(|q| !binds(q)).is_some_and(starts_with_value)
}

/// Whether the last parameter of the function the `def` item `item` defines is the value its
/// body starts from, which a call that leaves it out takes from the previous step's output:
/// the body starts with it alone and it is written of no type or of a value type. It is read
/// from how the head and the body are written, so every call is read alike.
pub(crate) fn starts_from_last(item: &DefItem) -> bool {
    let h = &item.head;
    let Some(body) = &item.body else { return false };
    matches!(&body.stages[0].items[..], [x] if matches!((&x.node, h.params.last(), h.types.last()), (Node::Name(m), Some(g), Some(t)) if m == g && t.as_ref().is_none_or(Ty::is_argument)))
}

/// The function the `def` item `item` of a group of functions that call each other declares
/// at `slot`, for the calls the group's bodies make before they are checked together (`open`):
/// its parameters of the types written, each other one a type variable the check of the group
/// gives a type; what it gives a type variable too, none where it has no body. Its last
/// parameter is what the body starts from where the body starts with it alone; the definition
/// read takes it so too.
pub(crate) fn declared(item: &DefItem, slot: usize) -> Def {
    let h = &item.head;
    let mut next = 0;
    let mut unknown = || {
        next += 1;
        Ty::Var(next - 1)
    };
    let mut params: Vec<Param> = h.params.iter().zip(&h.types).map(|(n, t)| Param { name: *n, ty: t.clone().unwrap_or_else(&mut unknown), rep: Rep::One, tail: false, literal: false }).collect();
    let (module, name) = crate::parse::names::split_sym(h.name).unwrap_or((crate::parse::names::own(), h.name));
    let silent = item.body.is_none();
    let last = params.pop_if(|_| starts_from_last(item));
    let in_ty = last.as_ref().map_or_else(|| params.last().map_or(Ty::Nothing, |p| p.ty.clone()), |p| p.ty.clone());
    let result = if silent { Ty::Nothing } else { unknown() };
    let d = Definition {
        name, module, kind: DefKind::Run, params, pipe: super::ast::given_value(),
        step: last.is_some(), last: last.map(|p| p.name), expr: false, implicit: None,
        in_ty: if silent { Ty::Nothing } else { in_ty }, result, out: None,
        notes: Vec::new(), written: h.types.clone(), wheres: Default::default(), obs: Vec::new(),
        before: None, role: None, role_obs: Vec::new(), recorded: Default::default(),
    };
    Def { open: true, ..Def::of(&d, Arc::new(super::ast::given_value()), Some(slot)) }
}

/// The definition item `s`, lexed as `toks` or here when `None`; the names of `defs` it uses
/// are added to `used`. A `def` may define a function `defs` has again; the caller checks the
/// signatures agree. `redefines`: a function of the name defined before is one whose types the
/// body must give, not one its head declared for the calls read before it.
/// The words a function, a parameter or a variable is never named by: the heads of the items
/// and of `case`.
pub(crate) const RESERVED: [&str; 10] = ["extern", "def", "case", "type", "trait", "impl", "where", "infix", "prefix", "literal"];

pub(crate) fn definition(s: &str, toks: Option<&[Token<'_>]>, defs: &Defs, used: &mut Vec<Sym>, redefines: bool) -> Result<Definition, String> {
    let go = || {
        let lexed;
        let toks = match toks {
            Some(t) => t,
            None => {
                lexed = lex(s)?;
                &lexed
            }
        };
        let item = crate::parse::reader::definition(toks, s)?;
        elaborate(&item, s, toks, defs, used, redefines)
    };
    crate::parse::names::checked(go)
}

fn elaborate(
    item: &DefItem, s: &str, toks: &[Token<'_>], defs: &Defs, used: &mut Vec<Sym>, redefines: bool,
) -> Result<Definition, String> {
    let r = read(item, toks, s, defs, redefines)?;
    let types = match r.kind {
        DefKind::Inline => r.head_types()?,
        DefKind::Run => {
            let check = || super::flow::check_defs(&[r.check()]);
            let types = super::select::scope(defs.roles(), check)?;
            types.into_iter().next().expect("the types of the definition")
        }
    };
    let what = r.what.clone();
    let mut d = r.finish(types, used)?;
    if let Some(role) = item.head.role {
        let (r, obs) = role_sig(item, s, toks, defs, role, &what)?;
        (d.role, d.role_obs) = (Some(r), obs);
    }
    Ok(d)
}

/// The signature of the `@junction` or `@convert` def `item`, written `s` (`what` in errors):
/// its body read and checked once as that of a def that runs on its own, its steps without data
/// flow between them, and generalized; and what the calls in it need of the implementations.
fn role_sig(
    item: &DefItem, s: &str, toks: &[Token<'_>], defs: &Defs, role: Role, what: &str,
) -> Result<(RoleSig, Vec<crate::types::traits::Ob>), String> {
    let mut plain = item.clone();
    plain.head.kind = DefKind::Run;
    let r = read(&plain, toks, s, defs, false)?;
    let types = super::flow::check_defs(&[r.check()])?.pop().expect("the types of the definition");
    let d = r.finish(types, &mut Vec::new())?;
    let mut sig = make_sig(&d);
    sig.module = d.module;
    if let (Role::Junction, Some(p)) = (role, sig.params.first())
        && !matches!(p.ty, Ty::Fn(..))
    {
        let (n, t) = (&p.name, &p.ty);
        return Err(format!("{what}: its first parameter {n} is the step, a function; here {t}"));
    }
    let lines: Vec<&str> = s.lines().map(|l| crate::parse::lexer::code_part(l).trim()).filter(|l| !l.is_empty()).collect();
    let text = lines.join(" ").into();
    let mut d = d;
    let obs = std::mem::take(&mut d.obs);
    let body = Arc::new(std::mem::replace(&mut d.pipe, super::ast::given_value()));
    let run = Arc::new(Def::of(&d, body, None));
    let needs = !obs.is_empty();
    Ok((RoleSig { role, sig, wheres: d.wheres, text, run, needs, shared: Shared::default() }, obs))
}

/// The `def` item `s` of the method `sig` (its types those of the implementation's type) of the
/// implementation `inside`: the definition, and for each variable of its signature the one of
/// `sig` it stands for; the names of the functions it uses are added to `used`.
pub(crate) fn method_definition(s: &str, defs: &Defs, sig: &Sig, inside: &str, used: &mut Vec<Sym>) -> Result<(Definition, Vec<u32>), String> {
    let go = || {
        let toks = lex(s)?;
        let mut item = crate::parse::reader::definition(&toks, s)?;
        let h = &item.head;
        let head: String = std::iter::once(h.name.as_str()).chain(h.params.iter().map(|p| p.as_str())).collect::<Vec<_>>().join(" ");
        let what = format!("def ({head}) in {inside}");
        if h.kind != DefKind::Run {
            return Err(format!("{what}: the def of a method has no attributes"));
        }
        let want: Vec<Ty> = sig.params.iter().chain(&sig.last).map(|p| p.ty.clone()).collect();
        if h.params.len() != want.len() {
            let n = want.len();
            return Err(format!("{what}: {} takes {n} argument{}: {sig}", sig.name, if n == 1 { "" } else { "s" }));
        }
        for ((n, t), w) in h.params.iter().zip(&h.types).zip(&want) {
            if let Some(t) = t.as_ref().filter(|t| *t != w) {
                return Err(format!("{what}: parameter {n}:{t} is {w} in {inside}"));
            }
        }
        item.head.types = want.iter().cloned().map(Some).collect();
        let mut r = read_as(&item, &toks, s, defs, false, true).map_err(|e| e.replacen(&format!("def ({head})"), &what, 1))?;
        r.what = what.clone();
        r.link = true;
        if sig.result != Ty::Nothing {
            r.result = Some(sig.result.clone());
        }
        let check = || super::flow::check_defs(&[r.check()]);
        let types = super::select::scope(defs.roles(), check)?;
        let types = types.into_iter().next().expect("the types of the definition");
        let mut others = types.params.iter();
        let got: Vec<Ty> = (0..want.len()).map(|i| if Some(i) == r.lead_at { types.last.clone() } else { others.next().cloned().unwrap_or(Ty::Nothing) }).collect();
        let mut vars: Vec<Option<u32>> = Vec::new();
        for (g, w) in got.iter().zip(&want).chain([(&types.result, &sig.result)]) {
            if !same_up_to_vars(w, g, &mut vars) {
                return Err(format!("{what}: the body of {} takes {g}, where {} in {inside} takes {w}", sig.name, sig.name));
            }
        }
        let vars = vars.into_iter().map(|v| v.unwrap_or(0)).collect();
        Ok((r.finish(types, used)?, vars))
    };
    crate::parse::names::checked(go)
}

/// Whether `got` is `want` with its variables renamed one to one: `vars[k]`, the variable of
/// `want` the variable `k` of `got` stands for.
pub(crate) fn same_up_to_vars(want: &Ty, got: &Ty, vars: &mut Vec<Option<u32>>) -> bool {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| same_up_to_vars(want, got, vars));
    }
    match (want, got) {
        (Ty::Var(w), Ty::Var(g)) => {
            let i = *g as usize;
            if vars.len() <= i {
                vars.resize(i + 1, None);
            }
            match vars[i] {
                Some(v) => v == *w,
                None if vars.contains(&Some(*w)) => false,
                None => {
                    vars[i] = Some(*w);
                    true
                }
            }
        }
        (Ty::Returned(a), Ty::Returned(b)) => same_up_to_vars(a, b, vars),
        (Ty::Fn(a, b), Ty::Fn(c, d)) => same_up_to_vars(a, c, vars) && same_up_to_vars(b, d, vars),
        (Ty::Tuple(xs), Ty::Tuple(ys)) => xs.len() == ys.len() && xs.iter().zip(ys.iter()).all(|(x, y)| same_up_to_vars(x, y, vars)),
        (Ty::Foreign(e, xs), Ty::Foreign(f, ys)) => e == f && xs.len() == ys.len() && xs.iter().zip(ys.iter()).all(|(x, y)| same_up_to_vars(x, y, vars)),
        (Ty::Sum(a), Ty::Sum(b)) | (Ty::Rec(a), Ty::Rec(b)) => a.same_tags(b) && a.tags.iter().zip(b.tags.iter()).all(|(x, y)| match (&x.1, &y.1) {
            (Some(x), Some(y)) => same_up_to_vars(x, y, vars),
            _ => true,
        }),
        (a, b) => a == b,
    }
}

/// A definition item read, its types not yet checked (`flow::check_defs`).
pub(crate) struct Read<'a> {
    p: Elab<'a>,
    wheres: crate::types::traits::WhereCell,
    link: bool,
    what: String,
    full: Full,
    pub(crate) kind: DefKind,
    pipe: Pipe,
    expr: bool,
    implicit: Option<Ty>,
    holes: Vec<Sym>,
    last: Option<Sym>,
    step: bool,
    notes: Vec<String>,
    names: Vec<Sym>,
    seeds: Vec<Option<Ty>>,
    values: Vec<usize>,
    lead_at: Option<usize>,
    before: Option<Arc<Def>>,
    in_seed: Option<Ty>,
    result: Option<Ty>,
    written: Vec<Option<Ty>>,
}

/// Reads the definition item `item` lexed as `toks` (`definition`), up to the check of its types.
pub(crate) fn read<'a>(item: &DefItem, toks: &'a [Token<'a>], s: &'a str, defs: &'a Defs, redefines: bool) -> Result<Read<'a>, String> {
    read_as(item, toks, s, defs, redefines, false)
}

/// `read`; for the `def` of a method of an implementation (`method`), which is no name of its
/// module, without the checks of its name.
fn read_as<'a>(item: &DefItem, toks: &'a [Token<'a>], s: &'a str, defs: &'a Defs, redefines: bool, method: bool) -> Result<Read<'a>, String> {
    let Head { kind, name, params, types, .. } = &item.head;
    let (kind, name) = (*kind, *name);
    let head: String = std::iter::once(crate::parse::lexer::written_name(&name)).chain(params.iter().map(|p| p.as_str())).collect::<Vec<_>>().join(" ");
    let role = item.head.role;
    let prefix = if crate::parse::lexer::is_prefix(&name) { "@prefix " } else { "" };
    let what = match (role, kind) {
        (Some(r), _) => format!("def {} ({head})", r.attr()),
        (None, DefKind::Inline) => format!("def @inline {prefix}({head})"),
        (None, DefKind::Run) => format!("def {prefix}({head})"),
    };
    let full = match method {
        true => Full::new(crate::parse::names::own(), name),
        false => role_defined(name, role.is_some(), defs).map_err(|e| format!("{what}: {e}"))?,
    };
    // A @junction or @convert def is under no name a program writes, so no other name is taken.
    let named = !method && role.is_none();
    let function = crate::host::builtins::get(full).filter(|_| named);
    if let Some(b) = crate::types::traits::method(full).filter(|_| named) {
        let tr = b.sig.wheres.first().map(|(_, t)| t.name).unwrap_or_default();
        return Err(format!("{what}: {} is a method of {tr}; impls give it, not a definition", b.name));
    }
    if let Some(b) = crate::types::sums::ctor_of(full).filter(|_| named) {
        let alias = crate::parse::names::with(|s| s.tags.get(&full).map(|(a, _)| a.name.as_str())).unwrap_or_default();
        return Err(format!("{what}: {} is defined in module {} as a tag of {alias} and as a def", b.name, b.module));
    }
    if crate::parse::lexer::is_operator_name(&name) {
        crate::host::builtins::operands(&name, params.len()).map_err(|e| format!("{what}: {e}"))?;
    }
    if function.is_some() || RESERVED.contains(&name.as_str()) {
        return Err(format!("{what}: the name of a function or form"));
    }
    if crate::interp::vars::position(full).is_some_and(crate::interp::vars::is_defined) {
        return Err(format!("{what}: the name of a variable"));
    }
    let had = match role {
        Some(_) => defs.get_role(full),
        None => defs.get_full(full),
    };
    match had {
        Some(d)
            if d.run != (kind == DefKind::Run && role.is_none())
                || d.def.as_ref().is_some_and(|f| f.role.as_ref().map(|r| r.role) != role) =>
        {
            let had = match (d.run, d.def.as_ref().and_then(|f| f.role.as_ref())) {
                (true, _) => "that runs on its own",
                (false, Some(r)) => r.role.attr(),
                (false, None) => "@inline",
            };
            return Err(format!(
                "{what}: {name} is already defined as a function {had}; a later definition \
                 replaces it only with the same attributes"
            ));
        }
        _ => {}
    }
    for (i, n) in params.iter().enumerate() {
        if n.contains('.') {
            return Err(format!("{what}: a local name has no '.': {n}"));
        }
        let taken = var_index(*n).is_some() || get(*n).is_some() || resolve(*n).is_some() || defs.contains_key(*n) || *n == name;
        if taken || RESERVED.contains(&n.as_str()) {
            return Err(format!("{what}: parameter {n} is the name of a variable, function or definition"));
        }
        if *n == name || params[..i].contains(n) {
            return Err(format!("{what}: parameter {n} is written twice"));
        }
    }
    let mut p = Elab::new(toks, s, defs);
    if let Some(b) = &item.body {
        b.assigned(&mut p.assigned);
    }
    p.params = params.iter().zip(types).map(|(name, ty)| ParamUse { name: *name, annotated: ty.is_some(), ty: ty.clone(), uses: 0, function: false }).collect();
    // A body whose steps give no value, or none, makes a function without a result, which
    // takes no previous step's output.
    let silent = match &item.body {
        Some(b) => {
            let ss = Stages::of(b);
            (0..ss.len()).all(|i| p.no_value(&ss.at(i)[0]))
        }
        None => true,
    };
    // The body of a function that runs on its own starts with no previous step's output; an
    // `@inline` one runs in the caller's sequence on its output.
    let inline = kind == DefKind::Inline;
    p.has_previous = !silent && inline;
    p.body = !inline;
    p.separate = role.is_some() && !inline;
    let separate = p.separate;
    let seq = |stages: Vec<Pipe>| if separate { Pipe::Seq(stages.into()) } else { seq_of(stages) };
    let read = (|| -> Result<_, String> {
        let Some(body) = &item.body else { return Ok((Pipe::Seq([].into()), None, false, None)) };
        let ss = Stages::of(body);
        let x = &ss.at(0)[0];
        let single = ss.len() == 1 && ss.at(0).len() == 1;
        // An `@inline` body that is a value written out reads the previous step's output only where
        // a call in it lacks its last parameter.
        let expr = inline && single && p.value_step(x);
        let lead = !expr && ss.at(0).len() == 1 && matches!((&x.node, p.params.last()), (Node::Name(n), Some(u)) if *n == u.name && u.ty.as_ref().is_none_or(Ty::is_argument));
        let (pipe, lead) = match () {
            _ if lead => {
                let g = x.name().unwrap();
                p.count_param(g);
                let first = vec![list(g.into())];
                let stages = if ss.len() == 1 { first } else { p.stages(ss.from(1), first)? };
                (seq(stages), Some(g))
            }
            _ => (seq(p.stages(ss, Vec::new())?), None),
        };
        let implicit = if expr { p.previous_ty(&pipe) } else { None };
        Ok((pipe.placed(p.pipeline_at(body)), lead, expr, implicit))
    })();
    let (pipe, lead, expr, implicit) = read?;
    let holes = std::mem::take(&mut p.holes);
    let tuple = value_ty(&pipe).filter(|t| t.positions().is_some()).or_else(|| super::elab::gives_fn(&pipe)).filter(|_| !expr && inline);
    // The value a tuple's positions read is of the type the check gives it.
    let implicit = match &tuple {
        Some(_) => p.tuple_reads(&pipe).then_some(Ty::Var(0)),
        None => implicit,
    };
    let starts = starts_past_binds(&pipe, |r| match r {
        Pipe::Tuple(..) => !p.tuple_reads(r),
        r => starts_with_value(r),
    });
    let last = match (inline, p.params.last()) {
        (false, Some(u)) if starts_from_last(item) => Some(u.name),
        (true, Some(u)) if lead.is_some() => Some(u.name),
        _ => None,
    };
    let implicit = match p.params.last().and_then(|u| u.ty.clone()) {
        Some(t) if lead.is_some() && t.is_argument() => Some(t),
        _ => implicit.filter(|_| last.is_none()),
    };
    let step = !silent && (last.is_some() || inline && (!expr && tuple.is_none() && !starts || implicit.is_some()));
    let (mut read_names, mut read_params) = (Vec::new(), Vec::new());
    crate::interp::eval::reads(&pipe, &mut read_names, &mut read_params);
    let notes: Vec<String> = p.params.iter().enumerate().filter(|(i, u)| !read_params.contains(i) && !read_names.contains(&Name::from(u.name)) && lead != Some(u.name)).map(|(_, u)| format!("{what}: parameter {} is never used in the body", u.name)).collect();
    let names: Vec<Sym> = p.params.iter().map(|u| u.name).collect();
    let mut seeds: Vec<Option<Ty>> = p.params.iter().map(ParamUse::seed).collect();
    let values: Vec<usize> = p.params.iter().enumerate().filter(|(_, u)| Some(u.name) == lead || u.ty.as_ref().is_some_and(|t| matches!(t, Ty::Foreign(..) | Ty::Sum(_) | Ty::Rec(_)))).map(|(i, _)| i).collect();
    let lead_at = last.as_ref().map(|_| names.len() - 1);
    let before = match item.head.role {
        Some(_) => defs.get_role(full),
        None => defs.get_full(full),
    };
    let before = before.filter(|_| redefines).and_then(|d| d.def.clone());
    // A definition again takes its last parameter as the earlier one does.
    if let (Some(i), Some(t)) = (lead_at, before.as_ref().map(|d| d.in_ty()).filter(|t| **t != Ty::Nothing))
        && seeds[i].is_none()
    {
        seeds[i] = Some(t.clone());
    }
    let in_seed = match silent || !inline && !step {
        true => Some(Ty::Nothing),
        false => before.as_ref().map(|d| d.in_ty().clone()).filter(|t| *t != Ty::Nothing).or(implicit.clone()),
    };
    let result = match silent {
        true => Some(Ty::Nothing),
        false => before.as_ref().map(|d| d.result().clone()),
    };
    let written = types.clone();
    Ok(Read { wheres: Default::default(), link: false, written, p, what, full, kind, pipe, expr, implicit, holes, last, step, notes, names, seeds, values, lead_at, before, in_seed, result })
}

impl<'a> Read<'a> {
    /// The types of an `@inline` function, a macro whose body is checked where it is put in
    /// place: those its head writes, the function types its body's uses give the other
    /// parameters used as functions, a type variable for the rest; its result by how its body
    /// is written. Each type's variables are its own.
    pub(crate) fn head_types(&self) -> Result<super::flow::DefTypes, String> {
        if let Some(u) = self.lead_at.map(|i| &self.p.params[i]).filter(|u| u.function) {
            return Err(format!("{}: parameter {} is used as a value and as a function", self.what, u.name));
        }
        let mut next = 0u32;
        let mut own = |t: &Ty| {
            let mut seen: Vec<(u32, Ty)> = Vec::new();
            t.map_vars(&mut |k| match seen.iter().find(|(j, _)| *j == k) {
                Some((_, v)) => v.clone(),
                None => {
                    next += 1;
                    seen.push((k, Ty::Var(next - 1)));
                    Ty::Var(next - 1)
                }
            })
        };
        let of = |u: &ParamUse, own: &mut dyn FnMut(&Ty) -> Ty| match &u.ty {
            Some(t) if u.annotated || matches!(t, Ty::Fn(..)) => own(t),
            None if u.function => own(&Ty::func(Ty::Var(0), Ty::Var(1))),
            _ => own(&Ty::Var(0)),
        };
        let mut params = Vec::new();
        let mut last = None;
        for (i, u) in self.p.params.iter().enumerate() {
            let t = of(u, &mut own);
            match Some(i) == self.lead_at {
                true => last = Some(t),
                false => params.push(t),
            }
        }
        let last = last.or_else(|| self.in_seed.as_ref().map(&mut own)).unwrap_or_else(|| own(&Ty::Var(0)));
        let written = if self.expr { super::elab::written_ty(&self.pipe) } else { None };
        let tuple = || value_ty(&self.pipe).filter(|t| t.positions().is_some()).or_else(|| super::elab::gives_fn(&self.pipe));
        let result = match &self.result {
            Some(Ty::Nothing) => Ty::Nothing,
            _ => own(&written.or_else(tuple).unwrap_or(Ty::Var(0))),
        };
        Ok(super::flow::DefTypes { params, last, result, out: None, obs: Vec::new(), recorded: Default::default() })
    }

    /// What the check of the types takes.
    pub(crate) fn check(&self) -> super::flow::DefCheck<'_> {
        super::flow::DefCheck {
            wheres: &self.wheres, link: self.link, what: &self.what, full: self.full,
            names: &self.names, params: &self.seeds, lead: self.lead_at,
            last: self.in_seed.as_ref(), result: self.result.as_ref(), body: &self.pipe,
            values: &self.values, separate: self.p.separate,
        }
    }

    /// The definition, its types `types` by the check; the names of the functions it uses are
    /// added to `used`.
    pub(crate) fn finish(self, types: super::flow::DefTypes, used: &mut Vec<Sym>) -> Result<Definition, String> {
    let Read { wheres, link: _, written, mut p, what, full, kind, mut pipe, expr, implicit, holes, last, step, notes, names: _, seeds: _, values: _, lead_at, before, in_seed: _, result: _ } = self;
    let name = full.name;
    let mut others = types.params.into_iter();
    for (i, u) in p.params.iter_mut().enumerate() {
        u.ty = Some(match Some(i) == lead_at {
            true => types.last.clone(),
            false => others.next().expect("a type for each parameter"),
        });
    }
    if let Some(n) = holes.iter().find(|n| p.param(**n).is_none()) {
        return Err(format!("{what}: cannot infer the type of {n} in {name}: write {n}:TYPE"));
    }
    if !holes.is_empty() {
        pipe = fill(&pipe, &p.params);
    }
    check_tuple(&types.result)?;
    let mut params = std::mem::take(&mut p.params);
    if last.is_some() {
        params.pop();
    }
    let params: Vec<Param> = params.into_iter().map(|u| Param { name: u.name, ty: u.ty.expect("the check gives every parameter its type"), rep: Rep::One, tail: false, literal: false }).collect();
    let in_ty = if step || !params.is_empty() || expr || before.as_ref().is_some_and(|d| d.step()) { types.last } else { Ty::Nothing };
    let implicit = implicit.map(|_| in_ty.clone());
    used.extend(p.used);
    let (module, name) = (full.module, full.name);
    let result = types.result;
    // A definition again of a function whose body starts from its last parameter names it too.
    let (last, pipe) = match before.as_ref().and_then(|d| d.last) {
        Some(g) if last.is_none() && step && !expr && params.is_empty() => {
            let at = pipe.place();
            (Some(g), Pipe::Seq(super::ast::Placed::new(std::iter::once(list(g.into())).chain(pipe.into_steps()).collect(), at)))
        }
        _ => (last, pipe),
    };
    let before = before.map(|d| (d.wheres.clone(), sig_of(&d)));
    Ok(Definition {
        name, module, kind, params, pipe, last, step, expr, implicit, in_ty, result, out: types.out,
        notes, written, wheres, obs: types.obs, before, role: None, role_obs: Vec::new(), recorded: types.recorded,
    })
    }
}

impl Definition {
    /// The same definition with its body as `settled` puts it.
    pub(crate) fn settled(mut self, settled: &Settled) -> Result<Definition, String> {
        self.pipe = settled.pipe(&self.pipe)?;
        Ok(self)
    }
}

/// An error for a tuple type with a position that holds no value a tuple holds.
fn check_tuple(t: &Ty) -> Result<(), String> {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| check_tuple(t));
    }
    match t.positions() {
        Some(ts) => {
            ts.iter().try_for_each(check_tuple)?;
            Ty::tuple(ts.to_vec()).map(|_| ())
        }
        None => Ok(()),
    }
}

/// The signature of a function `(def (NAME PARAM ...) p)` before its body is checked: its
/// parameters, then a value it takes, the types of that value and the result left open.
pub fn def_sig(name: Sym, params: &[Param]) -> Sig {
    Sig {
        name,
        module: Sym::EMPTY,
        params: params.to_vec(),
        last: Some(Param { name: Sym::G, ty: Ty::Var(0), rep: Rep::One, tail: false, literal: false }),
        result: Ty::Var(1),
        pure: false,
        doc: crate::types::no_doc(),
        wheres: Vec::new(),
        settles: Default::default(),
    }
}

fn def_head(d: &Def) -> String {
    if d.inline {
        let attr = d.role.as_ref().map_or("@inline", |r| r.role.attr());
        let name = crate::parse::names::shown_defined(d.module, d.name);
        return format!("{attr} {}", written_head(d, name));
    }
    // A type with variables is not written (a program writes none); the body gives it again.
    let params = d.params.iter().map(|p| match &p.ty {
        t if t.has_vars() => p.name.to_string(),
        t => format!("{}:{t}", p.name),
    });
    let last = d.last.map(|g| match d.in_ty().has_vars() {
        true => g.to_string(),
        false => format!("{g}:{}", d.in_ty()),
    });
    let head = std::iter::once(crate::parse::names::shown_defined(d.module, d.name)).chain(params).chain(last).collect::<Vec<_>>().join(" ");
    format!("({head})")
}

/// `(def (NAME PARAM ...) body)` on one line.
pub fn show_def(d: &Def) -> String {
    if let Some(r) = &d.role {
        return r.text.to_string();
    }
    match &*d.body {
        Pipe::Seq(ps) if ps.is_empty() => format!("(def {})", def_head(d)),
        body => format!("(def {} {})", def_head(d), def_body(d, show(body))),
    }
}

/// `show_def` over several lines when it is wider than `WIDTH`.
pub fn pretty_def(d: &Def) -> String {
    let one = show_def(d);
    if one.len() <= WIDTH || d.role.is_some() {
        return one;
    }
    format!("(def {}\n  {})", def_head(d), def_body(d, pretty_at(&d.body, 2)))
}

/// The body `s` of `d` as written: an `@inline` sequence that is not flat in parentheses.
fn def_body(d: &Def, s: String) -> String {
    match &*d.body {
        Pipe::Seq(ps) if d.inline && !d.flat && ps.len() > 1 => format!("({s})"),
        _ => s,
    }
}

/// The body of a call of an `@inline` function with its pipeline arguments in place, as the
/// checks of value variables and assignments see it.
pub fn expand<'c>(c: &'c Call, args: &[Pipe]) -> std::borrow::Cow<'c, Pipe> {
    let pipes = args.iter().zip(&c.def.params).map(|(a, p)| p.ty.is_step().then_some(a)).collect();
    let s = Subst { owned: Vec::new(), pipes, values: Vec::new(), runs: false, fresh: false, branches: Default::default(), choices: Default::default() };
    match s.changed(&c.body).expect("no name to put in place") {
        Some(p) => std::borrow::Cow::Owned(p),
        None => std::borrow::Cow::Borrowed(&c.body),
    }
}

/// The body a call of `def` with `args` runs, `own` the call's copy of the body: for an
/// `@inline` one with value parameters or a last parameter, a copy of `own` that binds them first.
pub(crate) fn instance(def: &Def, own: &Arc<Pipe>, args: &[Pipe]) -> Result<Arc<Pipe>, String> {
    if !def.has_names() {
        return Ok(own.clone());
    }
    static NEXT: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
    let fresh = |g: Sym| Name::new(g, crate::sym::Fresh::Call(NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)));
    let mut s = Subst { owned: Vec::new(), pipes: vec![None; def.params.len()], values: Vec::new(), runs: true, fresh: false, branches: Default::default(), choices: Default::default() };
    // An `@inline` call shares the caller's variables, so its last and value arguments are
    // bound under names of its own there.
    let mut binds = Vec::new();
    if let Some(g) = def.last {
        let n = fresh(g);
        s.owned.push((g.into(), n));
        binds.push(Pipe::Bind(Slot::Local(n, Holds::Value), super::ast::given_value().into(), Default::default()));
    }
    for (i, p) in def.params.iter().enumerate().take(args.len()).filter(|(_, p)| !matches!(p.ty, Ty::Fn(..))) {
        let n = fresh(p.name);
        let name = p.name;
        s.owned.push((name.into(), n));
        binds.push(Pipe::Bind(Slot::Local(n, Holds::Value), Pipe::Var(Slot::Param(i, name.into(), Default::default())).into(), Default::default()));
    }
    let body = s.pipe(own)?;
    let at = body.place();
    Ok(Arc::new(Pipe::Seq(super::ast::Placed::new(binds.into_iter().chain(body.into_steps()).collect(), at))))
}

/// Whether the local name `n` is one an `@inline` call binds its last or a value argument to
/// (`instance`), which holds whatever the argument gives.
pub(crate) fn param_local(n: Name) -> bool {
    matches!(n.fresh, crate::sym::Fresh::Call(_))
}

/// What a copy of a body puts in place: value variables renamed, and by parameter position
/// the pipeline arguments (`expand`). `runs`: the copy runs, so it is made whole, each term at
/// an address of its own (memo keys hold the addresses of function arguments), sharing the
/// cells the check wrote; else it is only read by the checks. `fresh`: a copy of the
/// definition's body for a call, with cells of its own and its `@inline` calls copied too, and
/// the local variables it binds its own (`branches`).
pub(crate) struct Subst<'s> {
    owned: Vec<(Name, Name)>,
    pipes: Vec<Option<&'s Pipe>>,
    values: Vec<(Name, &'s Pipe)>,
    runs: bool,
    fresh: bool,
    branches: std::cell::RefCell<Vec<(Name, Name)>>,
    choices: Choices,
}

/// What `Subst::touches` and `Subst::pipe` found of each choice, by address: readings share
/// them, so each is found once. Each holds its choice, so no other takes its address meanwhile.
#[derive(Default)]
struct Choices {
    touches: std::cell::RefCell<crate::hash::FastMap<usize, (Arc<super::ast::Choice>, bool)>>,
    copies: std::cell::RefCell<crate::hash::FastMap<usize, (Arc<super::ast::Choice>, Pipe)>>,
}

impl<'s> Subst<'s> {
    fn fresh() -> Subst<'s> {
        Subst { owned: Vec::new(), pipes: Vec::new(), values: Vec::new(), runs: true, fresh: true, branches: Default::default(), choices: Default::default() }
    }

    fn renamed(&self, n: Name) -> Option<Name> {
        self.owned.iter().find(|(p, _)| *p == n).map(|(_, a)| *a)
    }

    fn value(&self, n: Name) -> Option<&'s Pipe> {
        self.values.iter().find(|(p, _)| *p == n).map(|(_, a)| *a)
    }

    fn name(&self, n: Name) -> Name {
        self.local(n, false)
    }

    /// The name of the local `n` in the copy; `binds`: the copy binds `n` here.
    fn local(&self, n: Name, binds: bool) -> Name {
        if let Some(a) = self.renamed(n) {
            return a;
        }
        if !self.fresh {
            return n;
        }
        let mut b = self.branches.borrow_mut();
        if let Some((_, a)) = b.iter().find(|(m, _)| *m == n) {
            return *a;
        }
        if !(binds || crate::types::sums::branch_local(n)) {
            return n;
        }
        let a = crate::types::sums::copied(n);
        b.push((n, a));
        a
    }

    fn holds(&self, h: &Holds) -> Holds {
        match h {
            Holds::Value => Holds::Value,
            Holds::Fn(t, c) => Holds::Fn(t.clone(), self.cell(c)),
        }
    }

    fn bound(&self, x: &Slot) -> Slot {
        match x {
            Slot::Local(n, h) => Slot::Local(self.local(*n, true), self.holds(h)),
            x => x.clone(),
        }
    }

    /// Whether the copy of `p` puts anything in place.
    fn touches(&self, p: &Pipe) -> bool {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.touches(p));
        }
        let one = |q: &Pipe| self.touches(q);
        match p {
            Pipe::Name(n) => self.renamed(*n).is_some(),
            Pipe::Var(Slot::Local(n, Holds::Value)) => self.renamed(*n).is_some() || self.value(*n).is_some(),
            Pipe::Var(Slot::Param(i, n, _)) => self.pipes.get(*i).copied().flatten().is_some() || self.renamed(*n).is_some(),
            Pipe::App(_, ps) => ps.iter().any(one),
            Pipe::Seq(ps) => ps.iter().any(one),
            Pipe::Tuple(ps, _) => ps.iter().any(|(q, _)| one(q)),
            Pipe::Unpack(slots, q) => {
                let local = |x: &Slot| matches!(x, Slot::Local(n, _) if self.renamed(*n).is_some());
                slots.iter().any(local) || one(q)
            }
            Pipe::Bind(Slot::Local(n, _), q, _) => self.renamed(*n).is_some() || one(q),
            Pipe::Bind(_, q, _) => one(q),
            Pipe::FnValue(q) => one(q),
            Pipe::Var(Slot::Local(n, Holds::Fn(..))) => self.renamed(*n).is_some(),
            Pipe::Apply(a) => match &a.head {
                super::ast::Head::Call { call, written, .. } => one(call) || one(written),
                super::ast::Head::Value(h, args) => one(h) || args.iter().any(|(q, _)| one(q)),
            },
            Pipe::Choice(c) => {
                if let Some((_, b)) = self.choices.touches.borrow().get(&(Arc::as_ptr(c) as usize)) {
                    return *b;
                }
                let b = c.readings.iter().flatten().any(one);
                self.choices.touches.borrow_mut().insert(Arc::as_ptr(c) as usize, (c.clone(), b));
                b
            }
            Pipe::Lit(_) | Pipe::Var(_) => false,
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

    fn cell(&self, c: &super::ast::Cell) -> super::ast::Cell {
        if self.fresh { super::ast::Cell::new() } else { c.clone() }
    }

    pub(crate) fn pipe(&self, p: &Pipe) -> Result<Pipe, String> {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.pipe(p));
        }
        if !self.runs && !self.touches(p) {
            return Ok(p.clone());
        }
        let all = |ps: &[Pipe]| ps.iter().map(|q| self.pipe(q)).collect::<Result<Vec<_>, String>>();
        Ok(match p {
            Pipe::Name(n) => Pipe::Name(self.name(*n)),
            Pipe::Var(Slot::Local(n, Holds::Value)) => match self.value(*n) {
                Some(a) => a.clone(),
                None => list(self.name(*n)),
            },
            Pipe::Var(Slot::Param(i, n, c)) => match self.pipes.get(*i).copied().flatten() {
                Some(a) => a.clone(),
                None => Pipe::Var(Slot::Param(*i, self.renamed(*n).unwrap_or(*n), self.cell(c))),
            },
            Pipe::App(f @ Fun::Builtin(_), args) => Pipe::App(f.clone(), super::ast::Args::with_cell(all(args)?, self.cell(&args.cell)).placed(args.at.clone())),
            Pipe::App(Fun::Def(c), args) => self.call(c, args)?,
            Pipe::Seq(ps) => Pipe::Seq(ps.with_value(all(ps)?)),
            Pipe::Tuple(ps, cell) => Pipe::Tuple(ps.with_value(ps.iter().map(|(q, t)| Ok((self.pipe(q)?, t.clone()))).collect::<Result<Vec<_>, String>>()?), cell.clone()),
            Pipe::Unpack(slots, q) => {
                let q = q.with_value(self.pipe(q)?);
                Pipe::Unpack(slots.iter().map(|x| self.bound(x)).collect(), q)
            }
            Pipe::Bind(x, q, c) => {
                let q = q.with_value(self.pipe(q)?);
                Pipe::Bind(self.bound(x), q, c.clone())
            }
            Pipe::Var(Slot::Local(n, h @ Holds::Fn(..))) => {
                Pipe::Var(Slot::Local(self.name(*n), self.holds(h)))
            }
            Pipe::FnValue(q) => Pipe::FnValue(Arc::new(self.pipe(q)?)),
            Pipe::Choice(c) => {
                if let Some((_, q)) = self.choices.copies.borrow().get(&(Arc::as_ptr(c) as usize)) {
                    return Ok(q.clone());
                }
                let q = match c.pick().filter(|_| !self.fresh) {
                    Some(k) => self.pipe(c.reading(k)?)?,
                    None => {
                        let readings = c.readings.iter().map(|r| match r {
                            Ok(q) => self.pipe(q).map(Ok),
                            Err(e) => Ok(Err(e.clone())),
                        });
                        Pipe::Choice(Arc::new(super::ast::Choice { on: c.on, readings: readings.collect::<Result<_, String>>()?, picked: self.cell(&c.picked) }))
                    }
                };
                self.choices.copies.borrow_mut().insert(Arc::as_ptr(c) as usize, (c.clone(), q.clone()));
                q
            }
            Pipe::Apply(a) => {
                let mut b = a.map(|q| self.pipe(q))?;
                if self.fresh {
                    b.feed = Default::default();
                }
                Pipe::Apply(Arc::new(b))
            }
            Pipe::Lit(_) | Pipe::Var(_) => p.clone(),
        })
    }

    fn call(&self, c: &Call, given: &super::ast::Args) -> Result<Pipe, String> {
        let args = given.iter().map(|a| self.pipe(a)).collect::<Result<Vec<_>, String>>()?;
        let call = match self.fresh {
            true => Call { last_written: c.last_written, ..Call::new(&c.def, &args)? },
            false if c.def.inline => c.with_args(&args)?,
            false => Call { def: c.def.clone(), own: c.own.clone(), body: c.body.clone(), types: c.types.clone(), direct: Default::default(), operands: Default::default(), last_written: c.last_written },
        };
        Ok(Pipe::App(Fun::Def(Arc::new(call)), super::ast::Args::with_cell(args, self.cell(&given.cell)).placed(given.at.clone())))
    }
}

/// `p` with the local variables of `names` renamed, each to the name beside it.
pub(crate) fn renamed(p: &Pipe, names: Vec<(Name, Name)>) -> Result<Pipe, String> {
    if names.is_empty() {
        return Ok(p.clone());
    }
    Subst { owned: names, pipes: Vec::new(), values: Vec::new(), runs: false, fresh: false, branches: Default::default(), choices: Default::default() }.pipe(p)
}

/// What a body read in a group of functions that call each other runs once the group is
/// checked: each `ast::Choice` its reading the check picked, or for one no check picked (in the
/// body of an `@inline` function, checked where it is put in place) the reading the types of
/// the function as defined pick; each call of a function of the group (`Def::open`) a call of
/// `real` at its place, each `@inline` function of the group one of `inline`.
pub(crate) struct Settled<'s> {
    pub(crate) real: &'s [Arc<Def>],
    pub(crate) inline: &'s [Arc<Def>],
}

impl Settled<'_> {
    fn def(&self, d: &Def) -> Option<&Arc<Def>> {
        match d.open {
            true => self.real.iter().find(|r| r.slot == d.slot),
            false => self.inline.iter().find(|r| r.module == d.module && r.name == d.name),
        }
    }

    pub(crate) fn pipe(&self, p: &Pipe) -> Result<Pipe, String> {
        Ok(self.changed(p)?.unwrap_or_else(|| p.clone()))
    }

    /// `pipe` of each of `ps`, the steps of a sequence where `seq`; `None` where each is as it is.
    fn list(&self, ps: &[Pipe], seq: bool) -> Result<Option<Vec<Pipe>>, String> {
        let mut out: Option<Vec<Pipe>> = None;
        for (i, q) in ps.iter().enumerate() {
            if seq
                && let (Pipe::Choice(c), Some(Pipe::App(Fun::Def(f), _))) = (q, i.checked_sub(1).map(|j| &ps[j]))
                && c.pick().is_none()
                && f.def.open
            {
                let gives = self.def(&f.def).is_none_or(|d| !d.sig.gives_nothing());
                c.picked.set_pick(if gives { super::ast::Choice::PREVIOUS } else { super::ast::Choice::NO_PREVIOUS });
            }
            match (self.changed(q)?, &mut out) {
                (Some(n), Some(o)) => o.push(n),
                (Some(n), None) => {
                    let mut o = Vec::with_capacity(ps.len());
                    o.extend_from_slice(&ps[..i]);
                    o.push(n);
                    out = Some(o);
                }
                (None, Some(o)) => o.push(q.clone()),
                (None, None) => {}
            }
        }
        Ok(out)
    }

    /// `pipe` of `p`; `None` where it is `p` as it is, which then keeps its nodes.
    fn changed(&self, p: &Pipe) -> Result<Option<Pipe>, String> {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.changed(p));
        }
        let all = |ps: &[Pipe]| ps.iter().map(|q| self.pipe(q)).collect::<Result<Vec<_>, String>>();
        Ok(Some(match p {
            Pipe::Choice(c) => self.pipe(c.reading(c.pick().unwrap_or(c.default()))?)?,
            Pipe::Seq(ps) => return Ok(self.list(ps, true)?.map(|v| Pipe::Seq(ps.with_value(v)))),
            Pipe::App(Fun::Def(c), args) => {
                let real = self.def(&c.def);
                let args = match real.filter(|_| c.def.open) {
                    Some(d) => {
                        let types: Vec<&Ty> = d.params.iter().map(|p| &p.ty).chain(d.sig.last.iter().map(|l| &l.ty)).collect();
                        args.iter().enumerate().map(|(i, a)| match types.get(i) {
                            Some(t) => self.arg(a, t),
                            None => self.pipe(a),
                        }).collect::<Result<Vec<_>, String>>()?
                    }
                    None => all(args)?,
                };
                let call = match real {
                    Some(d) if !d.inline => Call::new(d, &args)?,
                    d if c.def.inline => Call { def: d.unwrap_or(&c.def).clone(), own: Arc::new(self.pipe(&c.own)?), body: Arc::new(self.pipe(&c.body)?), types: c.types.clone(), direct: Default::default(), operands: Default::default(), last_written: c.last_written },
                    _ => Call { def: c.def.clone(), own: c.own.clone(), body: c.body.clone(), types: c.types.clone(), direct: Default::default(), operands: Default::default(), last_written: c.last_written },
                };
                Pipe::App(Fun::Def(Arc::new(call)), super::ast::Args::with_cell(args, args_cell(p)).placed(p.place()))
            }
            Pipe::App(f, args) => return Ok(self.list(args, false)?.map(|v| Pipe::App(f.clone(), args.with_list(v)))),
            Pipe::Tuple(ps, cell) => {
                let new = ps.iter().map(|(q, _)| self.changed(q)).collect::<Result<Vec<_>, String>>()?;
                if new.iter().all(Option::is_none) {
                    return Ok(None);
                }
                let out: Vec<(Pipe, Ty)> = ps.iter().zip(new).map(|((q, t), n)| (n.unwrap_or_else(|| q.clone()), t.clone())).collect();
                Pipe::Tuple(ps.with_value(out), cell.clone())
            }
            Pipe::Unpack(slots, q) => return Ok(self.changed(q)?.map(|n| Pipe::Unpack(slots.clone(), q.with_value(n)))),
            Pipe::Bind(x, q, c) => return Ok(self.changed(q)?.map(|n| Pipe::Bind(x.clone(), q.with_value(n), c.clone()))),
            Pipe::FnValue(q) => return Ok(self.changed(q)?.map(|n| Pipe::FnValue(Arc::new(n)))),
            Pipe::Apply(a) => Pipe::Apply(Arc::new(a.map(|q| self.pipe(q))?)),
            Pipe::Lit(_) | Pipe::Name(_) | Pipe::Var(_) => return Ok(None),
        }))
    }

    /// The argument `a` of a call of a function of the group for its parameter of type `t`,
    /// each reading (`ast::Choice`) the one the check picked, or else the one `t` picks; in a
    /// tuple written out, each position's by the type of that position.
    fn arg(&self, a: &Pipe, t: &Ty) -> Result<Pipe, String> {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.arg(a, t));
        }
        let pick = |c: &super::ast::Choice, t: Option<&Ty>| c.pick().unwrap_or_else(|| t.map_or(c.default(), super::elab::reading_of));
        let (ps, cell) = match a {
            Pipe::Choice(c) if c.on == super::ast::On::Arg => return self.arg(c.reading(pick(c, Some(t)))?, t),
            Pipe::Tuple(ps, cell) => (ps, cell.clone()),
            a => return self.pipe(a),
        };
        let ts = t.positions();
        let mut out = Vec::with_capacity(ps.len());
        for (i, (q, held)) in ps.iter().enumerate() {
            let w = ts.and_then(|ts| ts.get(i));
            out.push(match (q, w) {
                (Pipe::Choice(c), _) => match (pick(c, w), w) {
                    (super::ast::Choice::VALUE, _) => (self.pipe(c.reading(super::ast::Choice::VALUE)?)?, held.clone()),
                    (k, Some(w)) => (self.pipe(c.reading(k)?)?, w.clone()),
                    (_, None) => return Err(format!("internal error: position {i} of {} is read as a function of no type", super::ast::show(a))),
                },
                (Pipe::Tuple(..), Some(w)) => (self.arg(q, w)?, held.clone()),
                _ => (self.pipe(q)?, held.clone()),
            });
        }
        Ok(Pipe::Tuple(ps.with_value(out), cell))
    }
}

fn args_cell(p: &Pipe) -> super::ast::Cell {
    match p {
        Pipe::App(_, args) => args.cell.clone(),
        _ => unreachable!("an application"),
    }
}

/// The body of the `@inline` call `c` with `args` with each argument in place of its
/// parameter, where running it in the caller's run is the same as the call: numbers and texts
/// written as literals, variables that only assignments change and none in the body or an
/// argument does, value variables that neither the body nor an argument binds or names,
/// pipelines that are not function values or arguments given to one, and the last parameter only
/// where the body starts from it and reads it nowhere else. `None` otherwise.
fn direct(c: &Call, args: &[Pipe]) -> Option<Arc<Pipe>> {
    let def = &c.def;
    if !def.inline || args.len() != def.params.len() {
        return None;
    }
    let own = &c.own;
    let types = c.checked().map(|(ts, ..)| ts);
    let ty = |i: usize| types.as_ref().and_then(|ts| ts.get(i).cloned()).unwrap_or_else(|| def.params[i].ty.clone());
    let assigned = |i: usize| std::iter::once(&**own).chain(args).any(|q| any(q, true, &mut |b| matches!(b, Pipe::Bind(Slot::Global(j), _, _) if *j == i)));
    let mut s = Subst { owned: Vec::new(), pipes: vec![None; args.len()], values: Vec::new(), runs: true, fresh: false, branches: Default::default(), choices: Default::default() };
    for (i, (p, a)) in def.params.iter().zip(args).enumerate() {
        match (ty(i), a) {
            (t, Pipe::Lit(_)) if !matches!(t, Ty::Fn(..)) => s.values.push((p.name.into(), a)),
            (t, Pipe::Var(Slot::Global(j))) if !matches!(t, Ty::Fn(..)) && !assigned(*j) => s.values.push((p.name.into(), a)),
            // An operator's function argument reads the step's value, not what the body gives it.
            (t, a) if matches!(t, Ty::Fn(..)) && !crate::interp::eval::infix(def) && !matches!(a, Pipe::Apply(_) | Pipe::FnValue(_)) && !any(a, true, &mut |q| matches!(q, Pipe::Var(Slot::Given(_)))) => s.pipes[i] = Some(a),
            // A value the body reads once, where it is evaluated once, that does nothing but give
            // the same value wherever it is evaluated in the call: in place, the order of the reads
            // cannot be told.
            (t, a) if !matches!(t, Ty::Fn(..)) && reads_once(own, p.name.into()) == Some(1) && settled(a) && !any(own, true, &mut |b| matches!(b, Pipe::Bind(..))) => s.values.push((p.name.into(), a)),
            _ => return None,
        }
    }
    // A parameter put in place would lose how it is fed where that is not as it is.
    if any(own, false, &mut |q| matches!(q, Pipe::Var(Slot::Param(i, _, cell)) if s.pipes[*i].is_none() || cell.joint().is_some_and(|j| !j.plain) || cell.unfilled())) {
        return None;
    }
    let body = match &def.last {
        None => (**own).clone(),
        Some(g) => {
            // A call with the last parameter written last runs on that value as it is.
            if let Pipe::App(f @ Fun::Builtin(b), xs) = &**own
                && let Some(k) = b.last_at(xs)
                && matches!(&xs[k], Pipe::Var(Slot::Local(n, Holds::Value)) if n == g)
                && !xs[..k].iter().any(|q| names(q, (*g).into(), true))
                && !super::check::reads_beside(&xs[..k], &b.sig.params)
            {
                return s.pipe(&Pipe::App(f.clone(), xs.with_list(xs[..k].to_vec()))).ok().map(Arc::new);
            }
            let ps = match &**own {
                Pipe::Seq(ps) => &ps[..],
                step => std::slice::from_ref(step),
            };
            let rest = match ps.split_first() {
                Some((Pipe::Var(Slot::Local(n, Holds::Value)), rest)) if n == g && !rest.iter().any(|q| names(q, (*g).into(), true)) => rest,
                _ => return None,
            };
            match rest {
                [q] if !matches!(q, Pipe::Seq(_)) => q.clone(),
                rest => Pipe::Seq(super::ast::Placed::new(rest.into(), own.place())),
            }
        }
    };
    s.pipe(&body).ok().map(Arc::new)
}

/// How many times `p` reads the value variable `n`, each read evaluated once where `p` is;
/// `None` where one is inside an argument a function may evaluate any number of times.
fn reads_once(p: &Pipe, n: Name) -> Option<usize> {
    let mut count = 0;
    let mut once = true;
    fn walk(p: &Pipe, n: Name, in_fn: bool, count: &mut usize, once: &mut bool) {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| walk(p, n, in_fn, count, once));
        }
        match p {
            Pipe::Var(Slot::Local(m, Holds::Value)) if *m == n => {
                *count += 1;
                *once &= !in_fn;
            }
            Pipe::App(f, args) => {
                for (i, a) in args.iter().enumerate() {
                    let fun = f.param_ty(args, i).is_none_or(|t| matches!(t, Ty::Fn(..)));
                    walk(a, n, in_fn || fun, count, once);
                }
            }
            Pipe::Seq(ps) => ps.iter().for_each(|q| walk(q, n, in_fn, count, once)),
            Pipe::Lit(_) | Pipe::Var(_) => {}
            p => {
                if names(p, n, true) {
                    *once = false;
                }
            }
        }
    }
    walk(p, n, false, &mut count, &mut once);
    once.then_some(count)
}

/// Whether the value `a` gives the same value wherever a call evaluates it and does nothing
/// else: literals, value variables, global variables, and calls of `@pure` built-ins and
/// `@inline` functions on such values.
fn settled(a: &Pipe) -> bool {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| settled(a));
    }
    match a {
        Pipe::Lit(_) | Pipe::Var(Slot::Local(_, Holds::Value)) | Pipe::Var(Slot::Global(_)) => true,
        Pipe::App(Fun::Builtin(b), args) => b.sig.pure && args.iter().all(settled),
        Pipe::App(Fun::Def(c), args) => c.def.inline && args.iter().all(settled),
        _ => false,
    }
}

/// Whether `p` names the local variable `n`: reads it (`reads`), or else only binds it.
fn names(p: &Pipe, n: Name, reads: bool) -> bool {
    let named = |m: &Name| *m == n;
    any(p, true, &mut |q| match q {
        Pipe::Bind(Slot::Local(m, _), _, _) => named(m),
        Pipe::Name(m) => n == *m,
        Pipe::Unpack(slots, _) => slots.iter().any(|x| matches!(x, Slot::Local(m, _) if named(m))),
        Pipe::Var(Slot::Local(m, _)) => reads && named(m),
        _ => false,
    })
}

/// Whether `f` holds for `p` or a term inside it; with `bodies` also inside the bodies of the
/// `@inline` calls, which run in the same run.
pub(crate) fn any(p: &Pipe, bodies: bool, f: &mut dyn FnMut(&Pipe) -> bool) -> bool {
    any_in(p, bodies, f, &mut Default::default())
}

/// `any`, `seen` the choices walked: readings share them, and one walked found nothing.
fn any_in(p: &Pipe, bodies: bool, f: &mut dyn FnMut(&Pipe) -> bool, seen: &mut rustc_hash::FxHashSet<usize>) -> bool {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| any_in(p, bodies, f, seen));
    }
    if let Pipe::Choice(c) = p
        && !seen.insert(Arc::as_ptr(c) as usize)
    {
        return false;
    }
    if f(p) {
        return true;
    }
    match p {
        Pipe::App(fun, args) => {
            any_of(args.iter(), bodies, f, seen)
                || match fun {
                    Fun::Def(c) if bodies && c.def.inline => any_in(&c.body, bodies, f, seen),
                    _ => false,
                }
        }
        Pipe::Seq(ps) => any_of(ps.iter(), bodies, f, seen),
        Pipe::Tuple(ps, _) => any_of(ps.iter().map(|(q, _)| q), bodies, f, seen),
        Pipe::Bind(_, q, _) | Pipe::Unpack(_, q) => any_in(q, bodies, f, seen),
        Pipe::FnValue(q) => any_in(q, bodies, f, seen),
        Pipe::Apply(a) => match &a.head {
            super::ast::Head::Call { call, .. } => any_in(call, bodies, f, seen),
            super::ast::Head::Value(h, args) => any_of(std::iter::once(h).chain(args.iter().map(|(q, _)| q)), bodies, f, seen),
        },
        Pipe::Choice(c) => any_of(c.readings.iter().flatten(), bodies, f, seen),
        Pipe::Lit(_) | Pipe::Name(_) | Pipe::Var(_) => false,
    }
}

fn any_of<'p>(mut ps: impl Iterator<Item = &'p Pipe>, bodies: bool, f: &mut dyn FnMut(&Pipe) -> bool, seen: &mut rustc_hash::FxHashSet<usize>) -> bool {
    ps.any(|q| any_in(q, bodies, f, seen))
}

/// Whether the value `e` runs steps: a pipeline other than a variable inside it.
pub fn has_steps(e: &Pipe) -> bool {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| has_steps(e));
    }
    let list = |p: &Pipe| matches!(p, Pipe::Var(Slot::Local(_, Holds::Value)));
    match e {
        Pipe::Seq(ps) => !matches!(&ps[..ps.len() - 1], [g] if list(g)) || has_steps(&ps[ps.len() - 1]),
        Pipe::App(f, args) => args.iter().enumerate().any(|(i, a)| match f.param_ty(args, i) {
            Some(t) if !t.is_step() => has_steps(a),
            _ if a.picks() => has_steps(a),
            _ => !list(a),
        }),
        _ => false,
    }
}

/// A value an object finds once, where it is first needed; copies and comparisons of the object
/// do not look at it.
pub(crate) struct Lazy<T>(std::sync::OnceLock<T>);

impl<T> Default for Lazy<T> {
    fn default() -> Lazy<T> {
        Lazy(std::sync::OnceLock::new())
    }
}

impl<T> Clone for Lazy<T> {
    fn clone(&self) -> Lazy<T> {
        Lazy::default()
    }
}

impl<T> PartialEq for Lazy<T> {
    fn eq(&self, _: &Lazy<T>) -> bool {
        true
    }
}

impl<T> std::fmt::Debug for Lazy<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str("Lazy")
    }
}
