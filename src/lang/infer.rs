//! The types of a pipeline while it is checked (`flow`): the variables of the inference and
//! what they are bound to, the junctions where a value is fed to a function and the rule of
//! each (`docs/list-design.md` 2.4, S5b), the instantiation of a signature with type variables
//! at each call, and the generalization of a `def`'s inferred types. Elaboration records the
//! uses of a parameter whose position fixes a type (`ParamUse`), which the check starts from.

use super::ast::{Cell, Each, Feed, Hand, Parts, Split};

use super::elab::Elab;
use super::junctions::{Ctor, outer, unwrapped};
use super::shadow::{Kind, Next, Site};
use super::types::{Sig, Ty};
use std::borrow::Cow;

/// A parameter of the function whose body is read, and the type the uses read so far give it.
#[derive(Clone)]
pub(crate) struct ParamUse {
    pub(crate) name: String,
    pub(crate) ty: Option<Ty>,
    pub(crate) annotated: bool,
    pub(crate) uses: usize,
    /// Used as a function where its type is not written: a step, or called with arguments.
    pub(crate) function: bool,
}

impl ParamUse {
    /// The type the check of the body starts from: the one written, or the function type a use
    /// as a function fixes; a value's comes from the check of its uses.
    pub(crate) fn seed(&self) -> Option<Ty> {
        self.ty.clone().filter(|t| self.annotated || matches!(t, Ty::Fn(..)))
    }
}

impl<'a> Elab<'a> {
    pub(crate) fn param(&self, n: &str) -> Option<usize> {
        self.params.iter().position(|p| p.name == n)
    }

    /// Records a use of `n` as `ty` where `n` is a parameter; an error where an earlier use
    /// gave it another kind of argument.
    pub(crate) fn use_param(&mut self, n: &str, ty: Ty) -> Result<(), String> {
        let Some(i) = self.param(n) else { return Ok(()) };
        let p = &mut self.params[i];
        p.uses += 1;
        match &p.ty {
            Some(t) if *t == ty || unwrapped(t) == Some(&ty) || matches!(t, Ty::Fn(..)) && t.fits(&ty) => Ok(()),
            Some(t) if t.is_argument() && ty.is_argument() => Ok(()),
            Some(t) if p.annotated && matches!(t, Ty::Fn(..)) => Err(format!("parameter {n}:{t} is used where {ty} is wanted")),
            Some(t) => Err(format!("parameter {n} is used as {t} and as {ty}")),
            None => {
                p.ty = Some(ty);
                Ok(())
            }
        }
    }

    /// Records `n` written as a step: one with a type must fit a pipeline; one without gets
    /// its type from the check of the body.
    pub(crate) fn step_param(&mut self, n: &str) -> Result<(), String> {
        match self.param(n).and_then(|i| self.params[i].ty.clone()) {
            Some(t) if matches!(t, Ty::Fn(..)) => {
                self.count_param(n);
                Ok(())
            }
            Some(t) => Err(format!("parameter {n} is used as {t} and as a function")),
            None => {
                self.count_param(n);
                self.called_param(n);
                Ok(())
            }
        }
    }

    /// Records `n`, a parameter without a type, used as a function.
    pub(crate) fn called_param(&mut self, n: &str) {
        if let Some(i) = self.param(n) {
            self.params[i].function = true;
        }
    }

    /// Counts a use of the parameter `n` whose type the check of the body gives.
    pub(crate) fn count_param(&mut self, n: &str) {
        if let Some(i) = self.param(n) {
            self.params[i].uses += 1;
        }
    }
}

/// A change `Infer` can take back: a variable bound, or a need of an implementation recorded.
#[derive(Clone, Copy)]
enum Undo {
    Bound(u32),
    Wanted,
}

/// What a call needs of the implementations: of a trait for one type, the constraints of a
/// `def` for the types its variables stand for, or those of the function of the group checked
/// at that place.
#[derive(Clone)]
pub(crate) enum Need {
    Trait(std::sync::Arc<super::traits::Trait>),
    /// `==` or `!=`: `eq` for its one type.
    Compare,
    Def(super::traits::WhereCell),
    Own(usize),
}

/// A need of the call whose dictionaries `cell` holds, of the function `who`, in the body
/// `body` of the group checked.
#[derive(Clone)]
pub(crate) struct Wanted {
    pub(crate) need: Need,
    pub(crate) args: Vec<Ty>,
    pub(crate) cell: Cell,
    pub(crate) who: String,
    pub(crate) body: usize,
}

/// A function of the group whose bodies are checked together, which a call of it inside them
/// calls with the types it has there, not generalized.
pub(crate) struct Own {
    pub(crate) full: String,
    pub(crate) params: Vec<Ty>,
    pub(crate) last: Ty,
    pub(crate) result: Ty,
}

/// What a junction is: a value fed to a function's last parameter (`Last`: every row of the table), a
/// result or an argument made the value a parameter takes (`Arg`: as it is or the list of
/// it).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Rule {
    Last,
    Arg,
}

/// Where the feed a junction is decided with is written.
#[derive(Clone, Copy)]
pub(crate) enum At {
    Feed(Cell),
    Wrap(Cell, usize),
    /// The feed of the result of the `def` at that place in the group checked, `Infer::out`.
    Out(usize),
    Nowhere,
}

/// Why a junction is an error: no row of its rule holds, the value is a declared sum with a
/// default (`X?`) where its place takes what it holds and is no junction, or the row that holds
/// gives a feed its place does not take.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Fault {
    NoRule,
    Default,
    /// The value is the function value of a call with no previous step's output to fill it.
    NoPrevious,
    Feed(Feed),
}

/// The feeds a place takes, by their parts.
pub(crate) type Allow = fn(Parts) -> bool;

/// The message of a junction that is an error, made where it is decided from the value and
/// the parameter; `None` where its failure is no error.
type Why<'a> = Box<dyn Fn(&Infer<'a>, Fault, &Ty, &Ty) -> Option<String> + 'a>;

/// What unpacking a tuple does with a position: takes its type for a new variable, binds a
/// variable that holds a type already again to it, or binds a function variable of a type
/// written to it.
pub(crate) enum Take {
    New(Ty),
    Again(String, Ty),
    Fn(String, Ty),
}

/// `(a, b) = of`, the value `of` of type `ty` unpacked into the variables `slots`, each of
/// `takes` done on its position.
pub(crate) struct TupleUse<'a> {
    pub(crate) ty: Ty,
    pub(crate) takes: Vec<(usize, Take)>,
    pub(crate) slots: &'a [super::ast::Slot],
    pub(crate) of: &'a super::ast::Pipe,
}

impl TupleUse<'_> {
    /// The names as written, `(a, b)`, the name at `typed` with the type written.
    fn shown(&self, typed: Option<(usize, &Ty)>) -> String {
        let names: Vec<String> = self
            .slots
            .iter()
            .enumerate()
            .map(|(i, x)| match (x, typed) {
                (super::ast::Slot::Local(n, _), Some((k, t))) if k == i => format!("{n}:{t}"),
                (super::ast::Slot::Local(n, super::ast::Holds::Fn(t, _)), _) => format!("{n}:{t}"),
                (super::ast::Slot::Local(n, _), _) => n.clone(),
                _ => String::new(),
            })
            .collect();
        format!("({})", names.join(", "))
    }

    /// The value read as a tuple, as written.
    fn of_shown(&self) -> String {
        match super::ast::is_given(self.of) {
            true => "the previous step's output".into(),
            false => super::ast::show_tuple_taken(self.of),
        }
    }
}

/// A junction waiting for a variable its rule depends on: the value `g` fed to `p`, the
/// function giving `r`, and `gives`, the variable the step's type was given meanwhile.
struct Junction<'a> {
    rule: Rule,
    g: Ty,
    p: Ty,
    r: Ty,
    gives: Ty,
    at: At,
    allow: Allow,
    reads: Option<Ty>,
    /// The variables it waits on (`Infer::unknowns`).
    on: [u32; 2],
    why: Why<'a>,
    /// The `@inline` calls whose bodies put in place it is in (`Infer::expanding`).
    inside: Vec<String>,
    /// The innermost of them, by `Infer::expansions`, 0 for none.
    from: usize,
    /// Its place in `Infer::sites`.
    site: Option<usize>,
}

/// A reading the check picks once a type it depends on is known (`ast::Choice`, or whether a
/// call of a function of the group gives a value): `decide` gives the reading where the type
/// tells it, `run` checks that reading; where no type tells it by the end of the group's
/// bodies, `default` is taken. It is checked where it was met: the body's parameters, local
/// variables and `@inline` calls are those of then.
struct Pending<'a> {
    decide: Decide<'a>,
    run: Run<'a>,
    default: Fallback<'a>,
    base: usize,
    span: usize,
    locals: Vec<(String, Ty)>,
    inside: Vec<String>,
    /// The body it is in, by its place in the group (`Infer::body`).
    body: usize,
}

type Decide<'a> = Box<dyn Fn(&Infer<'a>) -> Option<usize> + 'a>;
type Fallback<'a> = Box<dyn Fn(&Infer<'a>) -> usize + 'a>;
type Run<'a> = Box<dyn FnOnce(&mut Infer<'a>, usize) -> Result<(), String> + 'a>;

enum Outcome {
    Wait,
    Fail,
    Fed(Feed, Ty),
}

/// The types of one check: the variables of the inference, the junctions that wait, the
/// parameters of the function whose body it is, and the local variables bound so far.
pub(crate) struct Infer<'a> {
    vars: Vec<Option<Ty>>,
    trail: Vec<Undo>,
    waiting: Vec<Junction<'a>>,
    /// The length of `trail` at the last `settle`: nothing new is bound while it is the same.
    settled: usize,
    /// The parameters of the functions checked together, and where those of the body under
    /// check start: its `Slot::Param(i)` is `params[base + i]`.
    pub(crate) params: Vec<Ty>,
    pub(crate) names: Vec<String>,
    pub(crate) base: usize,
    pub(crate) span: usize,
    /// The parameters read as values, by position in `params`.
    pub(crate) values: Vec<usize>,
    /// The local variables that hold a value a step gives, and its type, the latest last.
    pub(crate) locals: Vec<(String, Ty)>,
    pub(crate) own: Vec<Own>,
    /// The feed of the result of each `def` checked (`At::Out`).
    pub(crate) out: Vec<Feed>,
    /// The nodes whose types the run reads, and their types.
    pub(crate) checked: Vec<(super::ast::TyCell, Ty)>,
    /// The local variables bound again while the type they hold is unknown: the name, the
    /// type held, the new one and the step that gives it. The new type must be the one held
    /// once that is known, by the binding before and the uses, as where it is known already.
    rebinds: Vec<(String, Ty, Ty, String)>,
    /// What the definition of a global variable without a type gives (`flow::defined_type`).
    pub(crate) defined: Option<Ty>,
    /// The variables that stand for the function values of calls the previous step's output
    /// would fill where there is none (the start of a program), and the functions' names.
    unfilled: Vec<(u32, String)>,
    /// The `@inline` functions whose bodies put in place are being checked, outermost first.
    pub(crate) expanding: Vec<String>,
    /// The number of `@inline` calls whose bodies were put in place, and the one of each of
    /// `expanding`.
    expansions: usize,
    expanding_at: Vec<usize>,
    /// The readings waiting for a type (`Pending`).
    pending: Vec<Pending<'a>>,
    /// The body under check, by its place in the group.
    pub(crate) body: usize,
    /// What the calls checked need of the implementations.
    pub(crate) wanted: Vec<Wanted>,
    /// The call written with an operator whose `@inline` body is under check, as written,
    /// which errors in that body name.
    pub(crate) infix: Option<(String, String)>,
    /// The operands of that call.
    pub(crate) infix_args: Option<&'a [super::ast::Pipe]>,
    /// The junctions decided, for `shadow`, and what the next one is there.
    pub(crate) sites: Vec<Site>,
    next_site: Option<Next>,
}

impl<'a> Infer<'a> {
    pub(crate) fn none() -> Infer<'a> {
        Infer {
            vars: Vec::new(), trail: Vec::new(), waiting: Vec::new(), settled: 0,
            params: Vec::new(), names: Vec::new(), base: 0, span: 0, values: Vec::new(),
            locals: Vec::new(), own: Vec::new(), out: Vec::new(), checked: Vec::new(),
            rebinds: Vec::new(), defined: None, unfilled: Vec::new(), expanding: Vec::new(),
            expansions: 0, expanding_at: Vec::new(), pending: Vec::new(), body: 0,
            wanted: Vec::new(), infix: None, infix_args: None, sites: Vec::new(), next_site: None,
        }
    }

    /// Room for `n` variables, so that a check of a body grows its tables once.
    pub(crate) fn reserve(&mut self, n: usize) {
        self.vars.reserve(n);
        self.trail.reserve(n);
    }

    pub(crate) fn fresh(&mut self) -> Ty {
        self.vars.push(None);
        Ty::Var(self.vars.len() as u32 - 1)
    }

    /// `t` with the variable it is bound to written out, at the top only.
    pub(crate) fn resolve(&self, t: &Ty) -> Ty {
        self.top(t).clone()
    }

    fn top<'t>(&'t self, mut t: &'t Ty) -> &'t Ty {
        while let Ty::Var(k) = t {
            match &self.vars[*k as usize] {
                Some(u) => t = u,
                None => break,
            }
        }
        t
    }

    /// `t` with every variable bound written out.
    pub(crate) fn zonk(&self, t: &Ty) -> Ty {
        if !t.has_vars() {
            return t.clone();
        }
        match t {
            Ty::Var(k) => match &self.vars[*k as usize] {
                Some(u) => self.zonk(u),
                None => t.clone(),
            },
            Ty::Returned(t) => Ty::Returned(std::sync::Arc::new(self.zonk(t))),
            Ty::Fn(a, b) => Ty::func(self.zonk(a), self.zonk(b)),
            Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(|t| self.zonk(t)).collect()),
            Ty::Foreign(_, ts) if ts.is_empty() => t.clone(),
            Ty::Foreign(e, ts) => Ty::Foreign(*e, ts.iter().map(|t| self.zonk(t)).collect()),
            Ty::Sum(s) => Ty::Sum(std::sync::Arc::new(s.map(&mut |t, _| self.zonk(t)))),
            Ty::Rec(s) => Ty::Rec(std::sync::Arc::new(s.map(&mut |t, _| self.zonk(t)))),
            t => t.clone(),
        }
    }

    fn occurs(&self, k: u32, t: &Ty) -> bool {
        match t {
            Ty::Var(j) => *j == k || self.vars[*j as usize].as_ref().is_some_and(|u| self.occurs(k, u)),
            Ty::Returned(t) => self.occurs(k, t),
            Ty::Fn(a, b) => self.occurs(k, a) || self.occurs(k, b),
            Ty::Tuple(ts) | Ty::Foreign(_, ts) => ts.iter().any(|t| self.occurs(k, t)),
            Ty::Sum(s) | Ty::Rec(s) => s.parts().any(|t| self.occurs(k, t)),
            _ => false,
        }
    }

    fn bind(&mut self, k: u32, t: Ty) -> bool {
        if matches!(t, Ty::Nothing) || self.occurs(k, &t) || t.has_free_rec() {
            return false;
        }
        self.vars[k as usize] = Some(t);
        self.trail.push(Undo::Bound(k));
        true
    }

    /// Makes `a` and `b` the same type; false where they cannot be, some variables maybe bound.
    pub(crate) fn unify(&mut self, a: &Ty, b: &Ty) -> bool {
        match (self.resolve(a), self.resolve(b)) {
            (Ty::Var(x), Ty::Var(y)) if x == y => true,
            (Ty::Var(x), t) | (t, Ty::Var(x)) => self.bind(x, t),
            (Ty::Returned(x), Ty::Returned(y)) => self.unify(&x, &y),
            (Ty::Fn(a, b), Ty::Fn(c, d)) => self.unify(&a, &c) && self.unify(&b, &d),
            (Ty::Tuple(xs), Ty::Tuple(ys)) => xs.len() == ys.len() && xs.iter().zip(ys.iter()).all(|(x, y)| self.unify(x, y)),
            (Ty::Foreign(e, xs), Ty::Foreign(f, ys)) => e == f && xs.len() == ys.len() && xs.iter().zip(ys.iter()).all(|(x, y)| self.unify(x, y)),
            (Ty::Sum(a), Ty::Sum(b)) | (Ty::Rec(a), Ty::Rec(b)) => a.same_tags(&b) && a.tags.iter().zip(b.tags.iter()).all(|(x, y)| match (&x.1, &y.1) {
                (Some(x), Some(y)) => self.unify(x, y),
                _ => true,
            }),
            (x, y) => x == y,
        }
    }

    pub(crate) fn snapshot(&self) -> usize {
        self.trail.len()
    }

    pub(crate) fn rollback(&mut self, at: usize) {
        while self.trail.len() > at {
            match self.trail.pop().unwrap() {
                Undo::Bound(k) => self.vars[k as usize] = None,
                Undo::Wanted => {
                    self.wanted.pop();
                }
            }
        }
    }

    /// `f`, its bindings taken back where it gives false.
    fn attempt(&mut self, f: impl FnOnce(&mut Infer<'a>) -> bool) -> bool {
        let at = self.snapshot();
        let ok = f(self);
        if !ok {
            self.rollback(at);
        }
        ok
    }

    /// Whether `a` and `b` are made one type; nothing bound where they are not.
    pub(crate) fn same_type(&mut self, a: &Ty, b: &Ty) -> bool {
        self.attempt(|cx| cx.unify(a, b))
    }

    /// Whether a value of type `g` goes where `p` is taken as it is or as its pure: the same
    /// type, or `S` where a declared sum of `S` (`S?`) is taken.
    pub(crate) fn fits(&mut self, g: &Ty, p: &Ty) -> bool {
        let at = self.snapshot();
        let fits = self.fit(g, p).is_some();
        if !fits {
            self.rollback(at);
        }
        fits
    }

    /// The row of `rule` a value of type `g` fed to `p`, a function giving `r`, is decided by,
    /// and what the step then gives (`docs/lang/evaluation.md` 3): a type variable `p` takes the
    /// value as it is; otherwise the outer constructors of the two with a junction declaration
    /// (`junctions::outer`) decide, and the junction waits while one it needs of the value is
    /// unknown. `p` and `r` are the types the function is declared with, not resolved: a
    /// variable of them stays one.
    fn decide(&mut self, rule: Rule, g: &Ty, p: &Ty, r: &Ty) -> Outcome {
        let gt = self.resolve(g);
        if let Ty::Var(_) = p {
            return match self.attempt(|cx| cx.unify(g, p)) {
                true => Outcome::Fed(Feed::Whole, r.clone()),
                false => Outcome::Fail,
            };
        }
        let last = rule == Rule::Last;
        match (&gt, outer(&gt), outer(p)) {
            (Ty::Var(_), ..) => Outcome::Wait,
            (_, Some((m, _)), Some((n, _))) if m == n => self.whole(g, p, r),
            (_, Some((m, e)), Some((n, x))) if m.converts(n) => {
                let e = self.top(e).clone();
                match outer(&e) {
                    _ if !last => self.with(Feed::SumToSeq, &e, x, r.clone()),
                    _ if matches!(e, Ty::Var(_)) => Outcome::Wait,
                    Some((k, _)) if k == n => self.bind_of(m, &e, p, r),
                    _ => self.with(Feed::SumToSeq, &e, x, r.clone()),
                }
            }
            (_, Some((m, _)), Some((n, x))) if matches!(x, Ty::Var(_)) || outer(x).is_some_and(|(k, _)| k == m) => self.pure(n, g, x, r),
            (_, Some(_), _) if !last => Outcome::Fail,
            (_, Some((m, e)), n) => {
                let e = self.top(e).clone();
                match n.is_some() && matches!(e, Ty::Var(_)) {
                    true => Outcome::Wait,
                    false => self.bind_of(m, &e, p, r),
                }
            }
            (_, None, Some((n, x))) => self.pure(n, g, x, r),
            (_, None, None) => self.whole(g, p, r),
        }
    }

    /// The bind of `m` on a value holding `e` fed to `p`, by the outer constructor of `r`: the
    /// result one of `m` itself, a constructor `m` converts to (the value converted first), one
    /// that converts to `m` (each result converted), else each result made the pure of `m`.
    fn bind_of(&mut self, m: Ctor, e: &Ty, p: &Ty, r: &Ty) -> Outcome {
        let (split, each, t) = match outer(r) {
            Some((k, _)) if k == m => (split(m), Each::Kept, r.clone()),
            Some((k, _)) if m.converts(k) => (Split::SumToSeq, Each::Kept, r.clone()),
            Some((k, s)) if k.converts(m) => (split(m), Each::Conv, m.make(s.clone())),
            _ => (split(m), Each::Pure, m.make(r.clone())),
        };
        self.with(Feed::with(Parts { split, each, hand: Hand::AsIs, pure: false }), e, p, t)
    }

    /// The pure of `n`: the value `g` made one of `n` where it fits `x`, what `n` holds.
    fn pure(&mut self, n: Ctor, g: &Ty, x: &Ty, r: &Ty) -> Outcome {
        match n {
            Ctor::Seq => self.with(Feed::ToSeq, g, x, r.clone()),
            Ctor::Sum(_) => match self.attempt(|cx| cx.unify(g, x)) {
                true => Outcome::Fed(Feed::WholePure, r.clone()),
                false => Outcome::Fail,
            },
        }
    }

    /// The value taken as it is.
    fn whole(&mut self, g: &Ty, p: &Ty, r: &Ty) -> Outcome {
        self.with(Feed::Whole, g, p, r.clone())
    }

    /// The feed `f` giving `t`, where the value `g` it hands on fits `p`, as it is or as the
    /// pure of a declared sum (`Feed::pure`).
    fn with(&mut self, f: Feed, g: &Ty, p: &Ty, t: Ty) -> Outcome {
        let at = self.snapshot();
        match self.fit(g, p) {
            Some(false) => Outcome::Fed(f, t),
            Some(true) => Outcome::Fed(f.pure(), t),
            None => {
                self.rollback(at);
                Outcome::Fail
            }
        }
    }

    /// Makes `g` the type `p` takes: the same type (false), or `S` where a declared sum of `S`
    /// is taken, which the value's pure is (true); `None` where neither holds, some variables
    /// maybe bound. A value of a declared sum is taken as it is.
    fn fit(&mut self, g: &Ty, p: &Ty) -> Option<bool> {
        match (self.resolve(g), self.resolve(p)) {
            (Ty::Var(_), _) => self.unify(g, p).then_some(false),
            (g, _) if unwrapped(&g).is_some() => self.unify(&g, p).then_some(false),
            (_, ref p) if let Some(e) = unwrapped(p) => self.unify(g, e).then_some(true),
            _ => self.unify(g, p).then_some(false),
        }
    }

    /// The unknown type a waiting junction of `g` fed to `p` by `rule` needs, and the one its
    /// function takes there, which it is made: the value the parameter, what a value holds
    /// given to a constructor it converts to what that one holds, else the parameter.
    fn assumed(&self, g: &Ty, p: &Ty) -> (Ty, Ty) {
        let gt = self.top(g);
        let (a, b) = match (outer(gt), outer(p)) {
            (Some((m, e)), Some((n, x))) if m.converts(n) => (e, x),
            (Some((_, e)), _) => (e, p),
            _ => (gt, p),
        };
        (self.top(a).clone(), b.clone())
    }

    /// The feed a junction still waiting after `assumed` takes: as it is, the value converted,
    /// or the bind of its constructor.
    fn default(&mut self, g: &Ty, p: &Ty, r: &Ty) -> Outcome {
        let gt = self.resolve(g);
        match (outer(&gt), outer(p)) {
            (Some((m, e)), Some((n, x))) if m.converts(n) => self.with(Feed::SumToSeq, &e.clone(), x, r.clone()),
            (Some((m, e)), _) => self.bind_of(m, &e.clone(), p, r),
            _ => self.whole(g, p, r),
        }
    }

    /// `decide`, an unknown type it needs made the one the function takes (`assumed`).
    fn decide_now(&mut self, rule: Rule, g: &Ty, p: &Ty, r: &Ty) -> Outcome {
        match self.decide(rule, g, p, r) {
            Outcome::Wait => match self.assumed(g, p) {
                (a, b) if !self.unify(&a, &b) => Outcome::Fail,
                _ => match self.decide(rule, g, p, r) {
                    Outcome::Wait => self.default(g, p, r),
                    o => o,
                },
            },
            o => o,
        }
    }

    /// The junction of a value of type `g` fed to `p`, the function giving `r`, decided by
    /// `rule` now or, while that depends on a variable, later (`settle`, `finish`): what the
    /// step gives. The feed is written at `at`; one `allow` does not hold, or no row, is the
    /// error `why` gives. `reads`, where given, is made the type the call's arguments read:
    /// the value the call is made on, before row 4 or 5 makes it the list of it.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn junction(&mut self, rule: Rule, g: &Ty, p: &Ty, r: &Ty, at: At, allow: Allow, reads: Option<&Ty>, why: impl Fn(&Infer<'a>, Fault, &Ty, &Ty) -> Option<String> + 'a) -> Result<Ty, String> {
        if (!self.waiting.is_empty() || !self.rebinds.is_empty()) && self.trail.len() != self.settled {
            self.settle()?;
        }
        let site = self.open_site(rule, g, p, r);
        match self.decide(rule, g, p, r) {
            Outcome::Wait => {
                let gives = self.fresh();
                let on = self.unknowns(g);
                let from = self.expanding_at.last().copied().unwrap_or(0);
                self.waiting.push(Junction {
                    rule, g: g.clone(), p: p.clone(), r: r.clone(), gives: gives.clone(), at,
                    allow, reads: reads.cloned(), on, why: Box::new(why),
                    inside: self.expanding.clone(), from, site,
                });
                Ok(gives)
            }
            Outcome::Fail => match {
                let f = self.fault(rule, g, p);
                why(self, f, g, p)
            } {
                Some(e) => Err(e),
                None => Ok(r.clone()),
            },
            Outcome::Fed(f, t) => {
                self.fed(f, at, allow, g, p, reads, &why)?;
                self.close_site(site, f);
                Ok(t)
            }
        }
    }

    /// Says what the next junction decided is under §16 (`shadow`), named `what`; `inst`, the
    /// signature of the function called there, whose variables the step may choose.
    pub(crate) fn site(&mut self, kind: Kind, inst: Option<&Inst>, what: impl FnOnce() -> String) {
        if super::shadow::active() {
            let generic = inst.map_or(0..0, Inst::vars);
            self.next_site = Some(Next { kind, what: what(), step: None, generic });
        }
    }

    /// `site`, for a step that lacks the parameters `params` and gives `result`.
    pub(crate) fn site_lacking(
        &mut self, what: impl FnOnce() -> String, inst: Option<&Inst>, params: &[Ty], result: &Ty,
    ) {
        if super::shadow::active() {
            let step = Some((params.to_vec(), result.clone()));
            let generic = inst.map_or(0..0, Inst::vars);
            self.next_site = Some(Next { kind: Kind::Filled, what: what(), step, generic });
        }
    }

    fn open_site(&mut self, rule: Rule, g: &Ty, p: &Ty, r: &Ty) -> Option<usize> {
        let next = self.next_site.take();
        if !super::shadow::active() {
            return None;
        }
        let kind = if rule == Rule::Last { Kind::Filled } else { Kind::Value };
        let next = next.unwrap_or(Next { kind, what: String::new(), step: None, generic: 0..0 });
        let (params, result) = match &next.step {
            Some((ps, r)) => (ps.iter().map(|t| self.zonk(t)).collect(), self.zonk(r)),
            None => (vec![self.zonk(p)], self.zonk(r)),
        };
        self.sites.push(Site {
            kind: next.kind, what: next.what, g: g.clone(), params, result, feed: None,
            inside: self.expanding.clone(), parts: Vec::new(), generic: next.generic,
        });
        Some(self.sites.len() - 1)
    }

    fn close_site(&mut self, site: Option<usize>, f: Feed) {
        if let Some(i) = site {
            self.sites[i].feed = Some(f);
        }
    }

    /// Where the sites the steps checked next record start.
    pub(crate) fn sites_mark(&self) -> usize {
        self.sites.len()
    }

    /// The sites since `mark` of calls that read `previous`, the value an expression giving
    /// `result` is given, made one site of the expression (`docs/core-design.md` 16-P).
    pub(crate) fn expression_site(
        &mut self, mark: usize, previous: &Ty, result: &Ty, what: impl FnOnce() -> String,
    ) {
        if !super::shadow::active() {
            return;
        }
        let reads = |s: &Site| s.kind == Kind::Filled && s.g == *previous && s.params.len() == 1;
        let parts: Vec<usize> =
            (mark..self.sites.len()).filter(|i| reads(&self.sites[*i])).collect();
        let Some(first) = parts.first() else { return };
        let params = self.sites[*first].params.clone();
        let generic = self.sites[*first].generic.clone();
        for i in &parts {
            self.sites[*i].kind = Kind::Merged;
        }
        let result = self.zonk(result);
        self.sites.push(Site {
            kind: Kind::Filled, what: what(), g: previous.clone(), params, result, feed: None,
            inside: self.expanding.clone(), parts, generic,
        });
    }

    /// The sites since `mark`, of a function written alone where a function is taken, made
    /// sites of its function value.
    pub(crate) fn fn_value_sites(&mut self, mark: usize) {
        for s in &mut self.sites[mark..] {
            if s.kind == Kind::Filled {
                s.kind = Kind::FnValue;
            }
        }
    }

    /// Compares the sites of this check with the choice of §16, `context` naming it.
    pub(crate) fn compare_sites(&self, context: impl FnOnce() -> String) {
        if super::shadow::active() {
            super::shadow::compare(&self.sites, &|t| self.zonk(t), &context());
        }
    }

    /// A variable of the function value `t` of the call of `name` there is no previous step's
    /// output to fill.
    pub(crate) fn unfilled(&mut self, name: &str, t: &Ty) -> Ty {
        let v = self.fresh();
        self.unify(&v, t);
        if let Ty::Var(k) = v {
            self.unfilled.push((k, name.to_string()));
        }
        v
    }

    pub(crate) fn unfilled_count(&self) -> usize {
        self.unfilled.len()
    }

    /// The name of the first function of the calls with nothing to fill them from the `k`th on.
    pub(crate) fn unfilled_since(&self, k: usize) -> Option<&str> {
        self.unfilled.get(k).map(|(_, n)| n.as_str())
    }

    /// The name of the function whose call with nothing to fill it `g` stands for.
    pub(crate) fn unfilled_name(&self, g: &Ty) -> Option<&str> {
        let Ty::Var(k) = g else { return None };
        self.unfilled.iter().find(|(j, _)| j == k).map(|(_, n)| n.as_str())
    }

    /// Why a junction of `g` to `p` by `rule` holds no row: `g` is a declared sum with a
    /// default off a junction where what it holds fits, or else none.
    fn fault(&mut self, rule: Rule, g: &Ty, p: &Ty) -> Fault {
        if self.unfilled_name(g).is_some() {
            return Fault::NoPrevious;
        }
        let want = p.clone();
        match (rule, self.resolve(g)) {
            (Rule::Arg, ref g) if let Some((x, _)) = super::junctions::defaulted(g) => {
                let at = self.snapshot();
                let fits = self.unify(x, &want);
                self.rollback(at);
                if fits { Fault::Default } else { Fault::NoRule }
            }
            _ => Fault::NoRule,
        }
    }

    /// Writes the feed `f` a junction of `g` and `p` is decided with at `at`, and binds the
    /// type its arguments read; an error where `allow` does not take it.
    #[allow(clippy::too_many_arguments)]
    fn fed(&mut self, f: Feed, at: At, allow: Allow, g: &Ty, p: &Ty, reads: Option<&Ty>, why: &dyn Fn(&Infer<'a>, Fault, &Ty, &Ty) -> Option<String>) -> Result<(), String> {
        if !allow(f.parts())
            && let Some(e) = why(self, Fault::Feed(f), g, p)
        {
            return Err(e);
        }
        match at {
            At::Feed(c) => c.set_feed(f),
            At::Wrap(c, i) => {
                if !c.set_wrap(i, f) {
                    return Err(format!("an argument past the {}th is made the value its parameter takes ({f:?}), which a call does not record", super::ast::WRAPPED));
                }
            }
            At::Out(i) => self.out[i] = f,
            At::Nowhere => {}
        }
        if let Some(a) = reads {
            let on = if f.lists() { g } else { p };
            self.unify(a, on);
        }
        Ok(())
    }

    /// Starts the check of the body of the `@inline` call shown as `call` put in place; its
    /// number, for `decide_expansion`.
    pub(crate) fn expand(&mut self, call: String) -> usize {
        self.expansions += 1;
        self.expanding.push(call);
        self.expanding_at.push(self.expansions);
        self.expansions
    }

    /// Ends the check of the body put in place `expand` started last.
    pub(crate) fn expanded(&mut self) {
        self.expanding.pop();
        self.expanding_at.pop();
    }

    /// Decides the junctions the body put in place numbered `k` waits on, the unknown types
    /// made the ones their functions take there, as `finish` does: for its function value at
    /// the start of a program, which goes nowhere a step can tell them.
    pub(crate) fn decide_expansion(&mut self, k: usize) -> Result<(), String> {
        let (js, rest): (Vec<_>, Vec<_>) = std::mem::take(&mut self.waiting).into_iter().partition(|j| j.from == k);
        self.waiting = rest;
        for j in &js {
            let (a, b) = self.assumed(&j.g, &j.p);
            self.attempt(|cx| cx.unify(&a, &b));
        }
        for j in &js {
            self.take(j, true)?;
        }
        self.settle()
    }

    /// Decides the waiting junction `j`: true where it was.
    fn take(&mut self, j: &Junction<'a>, forced: bool) -> Result<bool, String> {
        self.take_in(j, forced).map_err(|e| within(&j.inside, &self.expanding, e))
    }

    fn take_in(&mut self, j: &Junction<'a>, forced: bool) -> Result<bool, String> {
        let t = match self.decide(j.rule, &j.g, &j.p, &j.r) {
            Outcome::Wait if forced => self.default(&j.g, &j.p, &j.r),
            o => o,
        };
        let t = match t {
            Outcome::Wait => return Ok(false),
            Outcome::Fail => match {
                let f = self.fault(j.rule, &j.g, &j.p);
                (j.why)(self, f, &j.g, &j.p)
            } {
                Some(e) => return Err(e),
                None => return Ok(true),
            },
            Outcome::Fed(f, t) => {
                self.fed(f, j.at, j.allow, &j.g, &j.p, j.reads.as_ref(), &*j.why)?;
                self.close_site(j.site, f);
                t
            }
        };
        if !self.unify(&j.gives, &t)
            && let Some(e) = (j.why)(self, Fault::NoRule, &j.g, &j.p)
        {
            return Err(match e.split_once(" takes ") {
                Some((f, _)) if !f.contains(' ') => format!("{f} gives {} here, where {} is taken", self.zonk(&t), self.zonk(&j.gives)),
                _ => e,
            });
        }
        Ok(true)
    }

    /// Records that the local variable `n` of type `had` is bound again to a value of type
    /// `t`, which `from` gives: an error where the two cannot be one type.
    pub(crate) fn rebind(&mut self, n: &str, had: &Ty, t: &Ty, from: &dyn Fn() -> String) -> Result<(), String> {
        match self.top(had) {
            Ty::Var(_) => {
                self.rebinds.push((n.to_string(), had.clone(), t.clone(), from()));
                Ok(())
            }
            _ => self.rebound(n, had, t, from),
        }
    }

    fn rebound(&mut self, n: &str, had: &Ty, t: &Ty, from: &dyn Fn() -> String) -> Result<(), String> {
        match self.same_type(had, t) {
            true => Ok(()),
            false => {
                let (had, t) = (self.zonk(had), self.zonk(t));
                Err(format!("{n} holds {had}, so it cannot be bound to {t}: {} gives {t}", from()))
            }
        }
    }

    /// Makes the types of the variables bound again one where the type held is known, or,
    /// with `all`, every one.
    fn rebind_known(&mut self, all: bool) -> Result<(), String> {
        let mut i = 0;
        while i < self.rebinds.len() {
            let (_, had, _, _) = &self.rebinds[i];
            if !all && matches!(self.top(had), Ty::Var(_)) {
                i += 1;
                continue;
            }
            let (n, had, t, from) = self.rebinds.remove(i);
            self.rebound(&n, &had, &t, &|| from.clone())?;
            i = 0;
        }
        Ok(())
    }

    /// `(a, b) = t`: the value made a tuple of as many positions as names where its type is
    /// not known yet, each name bound to its position.
    pub(crate) fn tuple_use(&mut self, u: TupleUse<'a>) -> Result<(), String> {
        if let Ty::Var(_) = self.top(&u.ty) {
            let ts = u.slots.iter().map(|_| self.fresh()).collect();
            self.unify(&u.ty, &Ty::Tuple(ts));
        }
        let t = self.resolve(&u.ty);
        let Some(ts) = t.positions().map(<[Ty]>::to_vec) else {
            let lhs = u.shown(None);
            return Err(format!("{lhs} = ... takes a tuple, as in {lhs} = (1, t), a variable that holds one or a call of a function that gives one; {} is {}", u.of_shown(), self.zonk(&t)));
        };
        if u.slots.len() != ts.len() {
            let of = u.of_shown();
            return Err(format!("{} = {of} binds {} names, but {of} is {}, which has {} positions", u.shown(None), u.slots.len(), self.zonk(&t), ts.len()));
        }
        for (i, take) in &u.takes {
            let p = &ts[*i];
            let from = || format!("position {i} of {}", u.of_shown());
            match take {
                Take::New(v) => {
                    if let Ty::Fn(..) = self.resolve(p) {
                        let t = self.zonk(p);
                        return Err(format!("{} gives {t}, a function value: a variable holds one where its type is written, as in {} = {}", from(), u.shown(Some((*i, &t))), u.of_shown()));
                    }
                    self.unify(v, p);
                }
                Take::Again(n, had) => self.rebind(n, had, p, &from)?,
                Take::Fn(n, f) => {
                    if !self.fn_runs_as(p, f) {
                        return Err(format!("{n} holds {f}; {} gives {}", from(), self.zonk(p)));
                    }
                }
            }
        }
        Ok(())
    }

    /// An error for a value variable that holds a function value, which only a variable with
    /// its type written holds.
    fn no_fn_values(&self) -> Result<(), String> {
        for (n, t) in &self.locals {
            if let t @ Ty::Fn(..) = self.zonk(t) {
                return Err(format!("{n} holds {t}, a function value: a variable holds one where its type is written, as in {n}:{t} = ..."));
            }
        }
        Ok(())
    }

    /// Waits with the reading `run` checks until `decide` tells which, or the end of the
    /// group's bodies, where `default` is taken.
    pub(crate) fn wait(&mut self, decide: Decide<'a>, default: Fallback<'a>, run: Run<'a>) {
        let p = Pending { decide, run, default, base: self.base, span: self.span, locals: self.locals.clone(), inside: self.expanding.clone(), body: self.body };
        self.pending.push(p);
    }

    /// Checks the waiting readings: each one a type tells, until none is told; then every one
    /// left takes its default, all of them before any is checked, and so on until none waits.
    /// So the order they were met in does not count. An error gives the body it is in.
    pub(crate) fn choose(&mut self) -> Result<(), (usize, String)> {
        loop {
            self.settle().map_err(|e| (self.body, e))?;
            let told = self.pending.iter().position(|p| (p.decide)(self).is_some());
            let picks: Vec<(Pending<'a>, usize)> = match told {
                Some(i) => {
                    let p = self.pending.remove(i);
                    let k = (p.decide)(self).expect("a reading told");
                    vec![(p, k)]
                }
                None if self.pending.is_empty() => return Ok(()),
                None => std::mem::take(&mut self.pending).into_iter().map(|p| {
                    let k = (p.default)(self);
                    (p, k)
                }).collect(),
            };
            for (p, k) in picks {
                let outer = (self.base, self.span, std::mem::replace(&mut self.locals, p.locals), std::mem::replace(&mut self.expanding, p.inside.clone()), self.body);
                (self.base, self.span, self.body) = (p.base, p.span, p.body);
                let r = (p.run)(self, k);
                (self.base, self.span, self.locals, self.expanding, self.body) = outer;
                r.map_err(|e| (p.body, within(&p.inside, &self.expanding, e)))?;
            }
        }
    }

    /// Decides the waiting junctions whose variables are now bound, until none is.
    pub(crate) fn settle(&mut self) -> Result<(), String> {
        self.rebind_known(false)?;
        let mut i = 0;
        while i < self.waiting.len() {
            if self.waiting[i].on.iter().all(|&k| k == u32::MAX || self.vars[k as usize].is_none()) {
                i += 1;
                continue;
            }
            let mut j = self.waiting.remove(i);
            match self.take(&j, false)? {
                true => {
                    i = 0;
                }
                false => {
                    j.on = self.unknowns(&j.g);
                    self.waiting.insert(i, j);
                    i += 1;
                }
            }
        }
        self.settled = self.trail.len();
        Ok(())
    }

    /// The unknown variables a junction of the value `g` can wait on: its top and the top of
    /// its value or element; it is tried again once one of them is bound.
    fn unknowns(&self, g: &Ty) -> [u32; 2] {
        let var = |t: &Ty| match t {
            Ty::Var(k) => *k,
            _ => u32::MAX,
        };
        let inside = outer(self.top(g)).map_or(u32::MAX, |(_, e)| var(self.top(e)));
        [var(self.top(g)), inside]
    }

    /// Decides every junction left at the end of a check, in rounds: the unknown types no
    /// waiting step gives are made the ones their functions take there (`assumed`), all of a
    /// round before any of its junctions is decided, then the junctions they decide, and the
    /// rest are decided by the types that gives. So the order junctions were made in does not
    /// count; a type that cannot be both is an error asking for it to be written.
    pub(crate) fn finish(&mut self) -> Result<(), String> {
        self.choose().map_err(|(_, e)| e)?;
        loop {
            self.settle()?;
            if self.waiting.is_empty() {
                if self.rebinds.is_empty() {
                    return self.no_fn_values();
                }
                self.rebind_known(true)?;
                continue;
            }
            let mut given: Vec<(usize, u32)> = Vec::new();
            for (i, w) in self.waiting.iter().enumerate() {
                for t in [Some(&w.gives), w.reads.as_ref(), Some(&w.p)].into_iter().flatten() {
                    self.each_var(t, &mut |k| given.push((i, k)));
                }
            }
            let needs: Vec<(Ty, Ty)> = self.waiting.iter().map(|j| self.assumed(&j.g, &j.p)).collect();
            let root = |i: usize, a: &Ty| !matches!(a, Ty::Var(k) if given.iter().any(|&(j, m)| j != i && m == *k));
            let all = !needs.iter().enumerate().any(|(i, (a, _))| root(i, a));
            let mut js = Vec::new();
            let mut assumed = Vec::new();
            for (i, (j, n)) in std::mem::take(&mut self.waiting).into_iter().zip(needs).enumerate() {
                match all || root(i, &n.0) {
                    true => {
                        js.push(j);
                        assumed.push(n);
                    }
                    false => self.waiting.push(j),
                }
            }
            for (a, b) in &assumed {
                if !self.attempt(|cx| cx.unify(a, b)) {
                    return Err(self.conflict(a, &js, &assumed).unwrap_or_else(|| self.open_type(a, &js, &assumed)));
                }
            }
            for j in &js {
                self.take(j, true)?;
            }
        }
    }

    /// The variables `t` holds, its bound variables written out.
    fn each_var(&self, t: &Ty, f: &mut impl FnMut(u32)) {
        match self.top(t) {
            Ty::Var(k) => f(*k),
            Ty::Returned(t) => self.each_var(t, f),
            Ty::Fn(a, b) => {
                self.each_var(a, f);
                self.each_var(b, f);
            }
            Ty::Tuple(ts) | Ty::Foreign(_, ts) => ts.iter().for_each(|t| self.each_var(t, f)),
            Ty::Sum(s) | Ty::Rec(s) => s.parts().for_each(|t| self.each_var(t, f)),
            _ => {}
        }
    }

    /// Where no type the junctions `js` take the unknown type `a` as (`assumed`) lets them all
    /// be decided, the error the first such type gives: the uses clash, so no written type helps.
    fn conflict(&mut self, a: &Ty, js: &[Junction<'a>], assumed: &[(Ty, Ty)]) -> Option<String> {
        let mut first = None;
        for (_, b) in assumed.iter().filter(|(x, _)| x == a) {
            let at = self.snapshot();
            let r = self.unify(a, b).then(|| js.iter().try_for_each(|j| self.take(j, true).map(|_| ())));
            self.rollback(at);
            match r {
                Some(Ok(())) => return None,
                Some(Err(e)) => {
                    first.get_or_insert(e);
                }
                None => {}
            }
        }
        first
    }

    /// The error where the unknown type `a` the junctions `js` wait on is taken (`assumed`) as
    /// types that differ.
    fn open_type(&self, a: &Ty, js: &[Junction<'a>], assumed: &[(Ty, Ty)]) -> String {
        let place = |j: &Junction<'a>| {
            let e = (j.why)(self, Fault::NoRule, &j.g, &j.p).unwrap_or_default();
            let e = e.split(';').next().unwrap_or_default().to_string();
            j.inside.iter().rev().fold(e, |e, n| format!("{e} in @inline {n}"))
        };
        let takes: Vec<String> = js.iter().zip(assumed).filter(|(_, (b, _))| b == a).map(|(j, _)| place(j)).collect();
        let mut by: Vec<&str> = takes.iter().map(String::as_str).collect();
        by.sort_unstable();
        by.dedup();
        let holds = |t: &Ty| {
            let mut t = t;
            loop {
                match t {
                    t if t == a => return true,
                    Ty::Var(k) if let Some(u) = &self.vars[*k as usize] => t = u,
                    _ => return false,
                }
            }
        };
        let param = self.params.iter().position(|t| holds(t)).map(|i| &self.names[i]);
        let what = param.map_or_else(|| "a value".to_string(), |n| format!("parameter {n}"));
        let write = param.map_or_else(|| "write the type".to_string(), |n| format!("write {n}:TYPE"));
        format!("{what} goes where {}; the types written do not tell which it is: {write}", by.join(" and where "))
    }

    /// Whether a function value of type `have` goes where `want` is taken: the values `want`
    /// takes fed to it as a junction feeds them give what `want` gives, made the value it
    /// takes as an argument is; a none is no value of a type without one, so `S?` goes where
    /// `S?` or a list is taken, not `S`. A step read in that place records the junctions it
    /// makes; a function value passed on runs as it is (`fn_runs_as`).
    pub(crate) fn fn_fits(&mut self, have: &Ty, want: &Ty) -> bool {
        self.fn_fits_by(have, want, true)
    }

    /// `fn_fits` for a function value that runs as it is: no value it is fed or gives is made
    /// the pure of a declared sum.
    pub(crate) fn fn_runs_as(&mut self, have: &Ty, want: &Ty) -> bool {
        self.fn_fits_by(have, want, false)
    }

    fn fn_fits_by(&mut self, have: &Ty, want: &Ty, pure: bool) -> bool {
        let wraps = |f: Feed| !pure && f.parts().pure;
        let mut fed = [Feed::Whole; 2];
        let fits = self.attempt(|cx| match (cx.resolve(have), cx.resolve(want)) {
            (Ty::Fn(p, r), Ty::Fn(w, v)) => match cx.decide_now(Rule::Last, &w, &p, &r) {
                Outcome::Fed(f, _) if wraps(f) => false,
                Outcome::Fed(_, t) if let Some((m, _)) = outer(&cx.resolve(&t)).filter(|(m, _)| matches!(m, Ctor::Sum(_))) && !matches!(cx.resolve(&v), Ty::Var(_)) && !outer(&cx.resolve(&v)).is_some_and(|(n, _)| n == m || m.converts(n)) => false,
                Outcome::Fed(f, t) => match cx.decide_now(Rule::Arg, &t, &v, &v) {
                    Outcome::Fed(e, _) if !wraps(e) => {
                        fed = [f, e];
                        true
                    }
                    _ => false,
                },
                _ => false,
            },
            (h, w) => cx.unify(&h, &w),
        });
        if let Some(f) = fed.into_iter().find(|f| *f != Feed::Whole).filter(|_| fits) {
            self.fn_value_site(have, want, f);
        }
        fits
    }

    /// Records a function value of type `have` taken as `want` by the feed `f`, for `shadow`.
    fn fn_value_site(&mut self, have: &Ty, want: &Ty, f: Feed) {
        if super::shadow::active() {
            let (have, want) = (self.zonk(have), self.zonk(want));
            self.sites.push(Site {
                kind: Kind::FnValue, what: format!("a function value {have}"), g: have,
                params: vec![want.clone()], result: want, feed: Some(f),
                inside: self.expanding.clone(), parts: Vec::new(), generic: 0..0,
            });
        }
    }

    /// The signature `s` with fresh variables for its type variables; `s` itself without any.
    pub(crate) fn instance<'s>(&mut self, s: &'s Sig) -> Inst<'s> {
        let n = s.vars();
        if n == 0 {
            return Inst { sig: s, base: None };
        }
        let base = self.vars.len() as u32;
        for _ in 0..n {
            self.fresh();
        }
        Inst { sig: s, base: Some(base) }
    }

    /// Records what the call `cell` of `f`, of the signature `inst`, needs of the
    /// implementations: those of its constraints.
    pub(crate) fn wants(&mut self, inst: &Inst, cell: Cell, f: &str) {
        let each = inst.sig.each();
        for (k, t) in inst.sig.wheres.iter().filter(|(k, _)| Some(*k) != each) {
            let ty = inst.ty(&Ty::Var(*k)).into_owned();
            self.want(Need::Trait(t.clone()), vec![ty], cell, f);
        }
    }

    /// Records that the call `cell` of the function of the signature `s`, a parameter of which
    /// takes values each of a type of its own (`Sig::each`), needs the constraints on that
    /// parameter's type for `t`, the type of one of them; `who` says the value in errors.
    pub(crate) fn wants_each(&mut self, s: &Sig, t: &Ty, cell: Cell, who: &str) {
        let each = s.each();
        for (_, tr) in s.wheres.iter().filter(|(k, _)| Some(*k) == each) {
            self.want(Need::Trait(tr.clone()), vec![t.clone()], cell, who);
        }
    }

    /// Records the need `n` of the call `cell` of `f`.
    pub(crate) fn want(&mut self, need: Need, args: Vec<Ty>, cell: Cell, f: &str) {
        self.wanted.push(Wanted { need, args, cell, who: f.to_string(), body: self.body });
        self.trail.push(Undo::Wanted);
    }

    /// Records that the call `cell` of the `def` `d`, of the signature `inst`, needs what its
    /// constraints need.
    pub(crate) fn wants_def(&mut self, inst: &Inst, d: &super::defs::Def, cell: Cell) {
        let n = inst.sig.vars();
        if n > 0 {
            let args = (0..n).map(|k| inst.ty(&Ty::Var(k)).into_owned()).collect();
            self.want(Need::Def(d.wheres.clone()), args, cell, &d.shown());
        }
    }

    /// Records that the call `cell` of the function at `j` of the group checked needs what its
    /// constraints need.
    pub(crate) fn wants_own(&mut self, j: usize, cell: Cell, f: &str) {
        self.want(Need::Own(j), Vec::new(), cell, f);
    }

    /// The needs of the calls checked, their types with every variable not of a signature: the
    /// top level of a program.
    pub(crate) fn top_needs(&self) -> Vec<super::traits::Ob> {
        let free = |t: &Ty| self.zonk(t).map_vars(&mut |k| Ty::Var(super::traits::FREE + k));
        self.wanted
            .iter()
            .filter_map(|w| match &w.need {
                Need::Trait(t) => Some(super::traits::Ob { want: super::traits::Want::Trait(t.clone()), args: w.args.iter().map(free).collect(), cell: w.cell, who: w.who.clone() }),
                Need::Compare => Some(super::traits::Ob { want: super::traits::Want::Compare, args: w.args.iter().map(free).collect(), cell: w.cell, who: w.who.clone() }),
                Need::Def(c) => Some(super::traits::Ob { want: super::traits::Want::Def(c.clone()), args: w.args.iter().map(free).collect(), cell: w.cell, who: w.who.clone() }),
                Need::Own(_) => None,
            })
            .collect()
    }

    /// Writes the types of the nodes the run reads (`checked`), as the check leaves them.
    pub(crate) fn write_checked(&self) {
        for (c, t) in &self.checked {
            c.set(self.zonk(t));
        }
    }

    /// The types `ts` of a function's signature with their variables left made the type
    /// variables of the signature, by first appearance, and the variables made the signature's,
    /// in order.
    pub(crate) fn generalize(&self, ts: &[Ty]) -> (Vec<Ty>, Vec<u32>) {
        let zonked: Vec<Ty> = ts.iter().map(|t| self.zonk(t)).collect();
        let mut order: Vec<u32> = Vec::new();
        let out = zonked
            .iter()
            .map(|t| {
                t.map_vars(&mut |k| {
                    let i = order.iter().position(|o| *o == k).unwrap_or_else(|| {
                        order.push(k);
                        order.len() - 1
                    });
                    Ty::Var(i as u32)
                })
            })
            .collect();
        (out, order)
    }

    /// The type a local variable holds.
    pub(crate) fn local(&self, n: &str) -> Option<Ty> {
        self.locals.iter().rev().find(|(m, _)| m == n).map(|(_, t)| t.clone())
    }

    pub(crate) fn bind_local(&mut self, n: &str, t: Ty) {
        match self.locals.iter_mut().rev().find(|(m, _)| m == n) {
            Some(slot) => slot.1 = t,
            None => self.locals.push((n.to_string(), t)),
        }
    }
}

/// A signature at a call: its type variables made fresh variables of the check.
pub(crate) struct Inst<'s> {
    pub(crate) sig: &'s Sig,
    base: Option<u32>,
}

impl<'s> Inst<'s> {
    /// The signature `s` taken as it is, its variables those of the check.
    pub(crate) fn plain(s: &'s Sig) -> Inst<'s> {
        Inst { sig: s, base: None }
    }

    /// The variables of the check that stand for those of the signature.
    pub(crate) fn vars(&self) -> std::ops::Range<u32> {
        self.base.map_or(0..0, |b| b..b + self.sig.vars())
    }

    /// The type `t` of the signature at the call.
    pub(crate) fn ty<'t>(&self, t: &'t Ty) -> Cow<'t, Ty> {
        match self.base {
            None => Cow::Borrowed(t),
            Some(b) => Cow::Owned(t.map_vars(&mut |k| Ty::Var(b + k))),
        }
    }

    pub(crate) fn result(&self) -> Cow<'_, Ty> {
        self.ty(&self.sig.result)
    }

    pub(crate) fn last(&self) -> Option<Cow<'_, Ty>> {
        self.sig.last.as_ref().map(|i| self.ty(&i.ty))
    }
}

impl Ty {
    /// Whether it holds a function type.
    pub(crate) fn has_fn(&self) -> bool {
        match self {
            Ty::Fn(..) => true,
            Ty::Returned(t) => t.has_fn(),
            Ty::Tuple(ts) | Ty::Foreign(_, ts) => ts.iter().any(Ty::has_fn),
            Ty::Sum(s) | Ty::Rec(s) => s.tags.iter().filter_map(|(_, t)| t.as_ref()).any(Ty::has_fn),
            _ => false,
        }
    }
}

/// The error `e` of a check inside the bodies of the `@inline` calls `inside` (outermost
/// first), told where they are put in place, those of `active` aside, whose check says it; a
/// call written with an operator (written as empty) is not told.
pub(crate) fn within(inside: &[String], active: &[String], e: String) -> String {
    let k = inside.iter().zip(active).take_while(|(a, b)| a == b).count();
    inside[k..].iter().rev().filter(|n| !n.is_empty()).fold(e, |e, n| format!("in @inline {n}: {e}"))
}

/// What a feed takes apart where it binds `m`.
fn split(m: Ctor) -> Split {
    match m {
        Ctor::Seq => Split::Seq,
        Ctor::Sum(_) => Split::Sum,
    }
}
