//! The types of a pipeline while it is checked (`flow`): the variables of the inference and
//! what they are bound to, the junctions where a value is fed to a function and the rule of
//! each (`docs/list-design.md` 2.4, S5b), the instantiation of a signature with type variables
//! at each call, and the generalization of a `def`'s inferred types. Elaboration records the
//! uses of a parameter whose position fixes a type (`ParamUse`), which the check starts from.

use super::ast::{Cell, Feed};
use super::elab::Elab;
use super::types::{Sig, Ty};
use std::borrow::Cow;

/// A parameter of the function whose body is read, and the type the uses read so far give it.
#[derive(Clone)]
pub(crate) struct ParamUse {
    pub(crate) name: String,
    pub(crate) ty: Option<Ty>,
    pub(crate) annotated: bool,
    pub(crate) uses: usize,
}

impl ParamUse {
    /// The type the check of the body starts from: the one written, or one a use as a number,
    /// a text or a function fixes; a value's comes from the junctions of its uses.
    pub(crate) fn seed(&self) -> Option<Ty> {
        self.ty.clone().filter(|t| self.annotated || !t.is_value())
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
            Some(t) if *t == ty || matches!(t, Ty::Fn(..)) && t.fits(&ty) => Ok(()),
            Some(t) if t.is_value() && ty.is_value() => Ok(()),
            Some(t) if p.annotated && matches!(t, Ty::Fn(..)) && !t.is_pipe() => Err(format!("parameter {n}:{t} is used where {ty} is wanted")),
            Some(t) if t.what() == ty.what() || matches!(t, Ty::Fn(..)) && !t.is_pipe() => Err(format!("parameter {n} is used as {t} and as {ty}")),
            Some(t) => Err(format!("parameter {n} is used as {} and as {}", t.what(), ty.what())),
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
            Some(_) => self.use_param(n, Ty::pipe()),
            None => {
                self.count_param(n);
                Ok(())
            }
        }
    }

    /// Counts a use of the parameter `n` whose type the check of the body gives.
    pub(crate) fn count_param(&mut self, n: &str) {
        if let Some(i) = self.param(n) {
            self.params[i].uses += 1;
        }
    }
}

/// A change `Infer` can take back: a variable bound, marked as one whose values compare, or
/// an equation of two `X?` added.
#[derive(Clone, Copy)]
enum Undo {
    Bound(u32),
    Eq(u32),
    Same,
}

/// The function whose body is checked, which a call of it inside its body calls with the types
/// it has there, not generalized.
pub(crate) struct Own {
    pub(crate) full: String,
    pub(crate) params: Vec<Ty>,
    pub(crate) input: Ty,
    pub(crate) result: Ty,
}

/// What a junction is: a value fed to a function's input (`Input`: every row of the table), a
/// result or an argument made the value a parameter takes (`Arg`: as it is or the list of
/// it), or a value read where a number (`Number`) or a number or a text (`Value`) is.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Rule {
    Input,
    Arg,
    Number,
    Value,
}

/// Where the feed a junction is decided with is written.
#[derive(Clone, Copy)]
pub(crate) enum At {
    Feed(Cell),
    Wrap(Cell, usize),
    /// The feed of a `def`'s result, `Infer::out`.
    Out,
    Nowhere,
}

/// Why a junction is an error: no row of its rule holds, or the one that holds gives a feed
/// its place does not take.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Fault {
    NoRule,
    Feed(Feed),
}

/// The feeds a place takes, as a mask of `Feed` bits.
pub(crate) const ALL: u8 = u8::MAX;

pub(crate) const fn only(fs: &[Feed]) -> u8 {
    let mut m = 0;
    let mut i = 0;
    while i < fs.len() {
        m |= 1 << fs[i] as u8;
        i += 1;
    }
    m
}

/// The message of a junction that is an error, made where it is decided from the value and
/// the parameter; `None` where its failure is no error.
type Why<'a> = Box<dyn Fn(&Infer<'a>, Fault, &Ty, &Ty) -> Option<String> + 'a>;

/// A junction waiting for a variable its rule depends on: the value `g` fed to `p`, the
/// function giving `r`, and `gives`, the variable the step's type was given meanwhile.
struct Junction<'a> {
    rule: Rule,
    g: Ty,
    p: Ty,
    r: Ty,
    gives: Ty,
    at: At,
    allow: u8,
    reads: Option<Ty>,
    /// The variables it waits on (`Infer::unknowns`).
    on: [u32; 2],
    why: Why<'a>,
}

enum Outcome {
    Wait,
    Fail,
    Fed(Feed, Ty),
}

/// The types of one check: the variables of the inference, the junctions that wait, the
/// parameters of the function whose body it is, and the local variables bound so far.
pub(crate) struct Infer<'a> {
    vars: Vec<Option<Ty>>,
    eq: Vec<bool>,
    trail: Vec<Undo>,
    waiting: Vec<Junction<'a>>,
    /// The length of `trail` at the last `settle`: nothing new is bound while it is the same.
    settled: usize,
    /// The values of two `X?` that are the same, one of them unknown: `a? = b?` holds where `a`
    /// is `b`, but also where one is the other's `X?`, which a later binding tells.
    same: Vec<(Ty, Ty)>,
    pub(crate) params: Vec<Ty>,
    pub(crate) names: &'a [String],
    /// The parameters read as values (a list or an element), by position.
    pub(crate) values: Vec<usize>,
    /// The local variables that hold a value a step gives, and its type, the latest last.
    pub(crate) locals: Vec<(String, Ty)>,
    pub(crate) own: Option<Own>,
    /// The feed of the result of the `def` checked (`At::Out`).
    pub(crate) out: Feed,
    /// The variables an `@eq` call needs values of that compare: the function and the type of
    /// its input, for the error.
    eq_calls: Vec<(u32, &'a str, Ty)>,
}

impl<'a> Infer<'a> {
    pub(crate) fn none() -> Infer<'a> {
        Infer { vars: Vec::new(), eq: Vec::new(), trail: Vec::new(), waiting: Vec::new(), settled: 0, same: Vec::new(), params: Vec::new(), names: &[], values: Vec::new(), locals: Vec::new(), own: None, out: Feed::Whole, eq_calls: Vec::new() }
    }

    /// Room for `n` variables, so that a check of a body grows its tables once.
    pub(crate) fn reserve(&mut self, n: usize) {
        self.vars.reserve(n);
        self.eq.reserve(n);
        self.trail.reserve(n);
    }

    pub(crate) fn fresh(&mut self) -> Ty {
        self.vars.push(None);
        self.eq.push(false);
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

    /// The value type of `X?` given its inside `e`: `e` resolved, without an `?` of its own.
    fn inside<'t>(&'t self, e: &'t Ty) -> &'t Ty {
        match self.top(e) {
            Ty::Opt(e) => self.top(e),
            e => e,
        }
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
            Ty::List(t) => Ty::list(self.zonk(t)),
            Ty::Opt(t) => Ty::opt(self.zonk(t)),
            Ty::Returned(t) => Ty::Returned(std::sync::Arc::new(self.zonk(t))),
            Ty::Fn(a, b) => Ty::func(self.zonk(a), self.zonk(b)),
            Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(|t| self.zonk(t)).collect()),
            t => t.clone(),
        }
    }

    fn occurs(&self, k: u32, t: &Ty) -> bool {
        match t {
            Ty::Var(j) => *j == k || self.vars[*j as usize].as_ref().is_some_and(|u| self.occurs(k, u)),
            Ty::List(t) | Ty::Opt(t) | Ty::Returned(t) => self.occurs(k, t),
            Ty::Fn(a, b) => self.occurs(k, a) || self.occurs(k, b),
            Ty::Tuple(ts) => ts.iter().any(|t| self.occurs(k, t)),
            _ => false,
        }
    }

    /// Marks the variables left in `t` as ones whose values compare.
    fn mark_eq(&mut self, t: &Ty) {
        match self.resolve(t) {
            Ty::Var(j) if !self.eq[j as usize] => {
                self.eq[j as usize] = true;
                self.trail.push(Undo::Eq(j));
            }
            Ty::List(t) | Ty::Opt(t) | Ty::Returned(t) => self.mark_eq(&t),
            Ty::Fn(a, b) => {
                self.mark_eq(&a);
                self.mark_eq(&b);
            }
            Ty::Tuple(ts) => ts.iter().for_each(|t| self.mark_eq(t)),
            _ => {}
        }
    }

    fn bind(&mut self, k: u32, t: Ty) -> bool {
        if matches!(t, Ty::Nothing | Ty::Any) || self.occurs(k, &t) {
            return false;
        }
        if self.eq[k as usize] {
            self.mark_eq(&t);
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
            (Ty::Opt(x), Ty::Opt(y)) => {
                let (x, y) = (self.inside(&x).clone(), self.inside(&y).clone());
                match (&x, &y) {
                    (Ty::Var(a), Ty::Var(b)) if a == b => true,
                    (Ty::Var(_), _) | (_, Ty::Var(_)) => {
                        self.same.push((x, y));
                        self.trail.push(Undo::Same);
                        true
                    }
                    _ => self.unify(&x, &y),
                }
            }
            (Ty::List(x), Ty::List(y)) | (Ty::Returned(x), Ty::Returned(y)) => self.unify(&x, &y),
            (Ty::Fn(a, b), Ty::Fn(c, d)) => self.unify(&a, &c) && self.unify(&b, &d),
            (Ty::Tuple(xs), Ty::Tuple(ys)) => xs.len() == ys.len() && xs.iter().zip(ys.iter()).all(|(x, y)| self.unify(x, y)),
            (Ty::Any, _) | (_, Ty::Any) => true,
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
                Undo::Eq(k) => self.eq[k as usize] = false,
                Undo::Same => {
                    self.same.pop();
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

    /// Whether a value of type `g` goes where `p` is taken as it is: the same type, or `S`
    /// where `S?` is taken.
    pub(crate) fn fits(&mut self, g: &Ty, p: &Ty) -> bool {
        match (self.resolve(g), self.resolve(p)) {
            (g @ Ty::Opt(_), p) => self.attempt(|cx| cx.unify(&g, &p)),
            (g, Ty::Opt(e)) => self.attempt(|cx| cx.unify(&g, &e)),
            (g, p) => self.attempt(|cx| cx.unify(&g, &p)),
        }
    }

    /// The row of `rule` a value of type `g` fed to `p`, a function giving `r`, is decided by,
    /// and what the step then gives (`docs/list-design.md`, "接点的规则"): a type variable
    /// `p` takes the value as it is; otherwise the outer constructors of the two decide, and
    /// the junction waits while one it needs of the value is unknown. `p` and `r` are the
    /// types the function is declared with, not resolved: a variable of them stays one.
    fn decide(&mut self, rule: Rule, g: &Ty, p: &Ty, r: &Ty) -> Outcome {
        let gt = self.resolve(g);
        match rule {
            Rule::Number => {
                return match &gt {
                    Ty::Var(_) => Outcome::Wait,
                    Ty::Num | Ty::Any => Outcome::Fed(Feed::Whole, gt),
                    Ty::Opt(n) => match self.inside(n) {
                        Ty::Num => Outcome::Fed(Feed::Whole, gt),
                        Ty::Var(_) => Outcome::Wait,
                        _ => Outcome::Fail,
                    },
                    _ => Outcome::Fail,
                };
            }
            Rule::Value => {
                return match &gt {
                    Ty::Var(_) => Outcome::Wait,
                    Ty::Num | Ty::Text | Ty::Any => Outcome::Fed(Feed::Whole, gt),
                    Ty::Opt(n) => match self.inside(n) {
                        Ty::Num | Ty::Text => Outcome::Fed(Feed::Whole, gt),
                        Ty::Var(_) => Outcome::Wait,
                        _ => Outcome::Fail,
                    },
                    _ => Outcome::Fail,
                };
            }
            _ => {}
        }
        if let Ty::Var(_) = p {
            return match self.attempt(|cx| cx.unify(g, p)) {
                true => Outcome::Fed(Feed::Whole, r.clone()),
                false => Outcome::Fail,
            };
        }
        if let Ty::Any = gt {
            return Outcome::Fed(Feed::Whole, r.clone());
        }
        let input = rule == Rule::Input;
        match (&gt, p) {
            (Ty::Var(_), _) => Outcome::Wait,
            (Ty::Opt(e), Ty::List(pe)) => {
                let e = self.inside(e).clone();
                match &e {
                    Ty::Var(_) if input => Outcome::Wait,
                    Ty::List(_) if input => self.with(if matches!(r, Ty::List(_)) { Feed::OptList } else { Feed::Opt }, &e, p, Self::some(r)),
                    _ => self.with(Feed::SingleOpt, &e, pe, r.clone()),
                }
            }
            (Ty::Opt(_), Ty::Opt(_)) => self.whole(g, p, r),
            (Ty::Opt(e), _) => {
                let e = self.inside(e).clone();
                match input {
                    true => self.with(if matches!(r, Ty::List(_)) { Feed::OptList } else { Feed::Opt }, &e, p, Self::some(r)),
                    false => self.with(Feed::Whole, &e, p, r.clone()),
                }
            }
            (_, Ty::Opt(x)) if matches!(**x, Ty::Var(_)) => self.whole(g, p, r),
            (Ty::List(ge), _) if !matches!(p, Ty::List(_)) && !matches!(p, Ty::Opt(x) if matches!(**x, Ty::List(_))) => {
                if !input {
                    return Outcome::Fail;
                }
                if matches!(self.top(ge), Ty::Var(_)) && matches!(p, Ty::Opt(_)) {
                    return Outcome::Wait;
                }
                let (f, t) = Self::map(r);
                let ge = (**ge).clone();
                self.with(f, &ge, p, t)
            }
            (_, Ty::List(pe)) if !gt.is_list() => self.with(Feed::Single, g, pe, r.clone()),
            (_, Ty::Opt(x)) => match &**x {
                Ty::List(pe) if !gt.is_list() => self.with(Feed::Single, g, pe, r.clone()),
                _ => self.whole(g, p, r),
            },
            _ => self.whole(g, p, r),
        }
    }

    /// The value taken as it is.
    fn whole(&mut self, g: &Ty, p: &Ty, r: &Ty) -> Outcome {
        self.with(Feed::Whole, g, p, r.clone())
    }

    /// The feed `f` giving `t`, where the value `g` it hands on fits `p`.
    fn with(&mut self, f: Feed, g: &Ty, p: &Ty, t: Ty) -> Outcome {
        match self.attempt(|cx| cx.fit(g, p)) {
            true => Outcome::Fed(f, t),
            false => Outcome::Fail,
        }
    }

    /// How each element is fed to a function giving `r`, and what that gives.
    fn map(r: &Ty) -> (Feed, Ty) {
        match r {
            Ty::List(_) => (Feed::Concat, r.clone()),
            Ty::Opt(s) => (Feed::MapSome, Ty::list((**s).clone())),
            _ => (Feed::Map, Ty::list(r.clone())),
        }
    }

    /// What a function giving `r` gives on an `X?`: none where `r` is no list.
    fn some(r: &Ty) -> Ty {
        match r {
            Ty::List(_) => r.clone(),
            r => Ty::opt(r.clone()),
        }
    }

    /// Makes `g` the type `p` takes as it is: the same type, or `S` where `S?` is taken.
    fn fit(&mut self, g: &Ty, p: &Ty) -> bool {
        match (self.resolve(g), self.resolve(p)) {
            (Ty::Var(_) | Ty::Opt(_), _) => self.unify(g, p),
            (_, Ty::Opt(e)) => self.unify(g, &e),
            _ => self.unify(g, p),
        }
    }

    /// The unknown type a waiting junction of `g` fed to `p` by `rule` needs, and the one its
    /// function takes there, which it is made: the value the parameter, the value of an `X?`
    /// given to `[X]` that `X`, an element mapped to an `X?` that `X?`, a value read as a
    /// number `num`; none for a value read as a number or a text.
    fn assumed(&self, rule: Rule, g: &Ty, p: &Ty) -> (Ty, Option<Ty>) {
        let inner = match self.top(g) {
            Ty::Opt(e) => Some(self.inside(e)),
            Ty::List(e) => Some(self.top(e)),
            _ => None,
        };
        let a = inner.unwrap_or_else(|| self.top(g)).clone();
        let b = match (rule, self.top(g), p) {
            (Rule::Value, ..) => None,
            (Rule::Number, ..) => Some(Ty::Num),
            (_, Ty::Opt(_), Ty::List(pe)) => Some((**pe).clone()),
            _ => Some(p.clone()),
        };
        (a, b)
    }

    /// The feed a junction still waiting after `assumed` takes: as it is, the list of the
    /// value of an `X?`, or each element.
    fn default(&mut self, rule: Rule, g: &Ty, p: &Ty, r: &Ty) -> Outcome {
        match (rule, self.resolve(g), p) {
            (Rule::Number | Rule::Value, ..) => Outcome::Fed(Feed::Whole, g.clone()),
            (_, Ty::Opt(e), Ty::List(pe)) => self.with(Feed::SingleOpt, &e, pe, r.clone()),
            (_, Ty::List(e), _) => {
                let (f, t) = Self::map(r);
                self.with(f, &e, p, t)
            }
            _ => self.whole(g, p, r),
        }
    }

    /// `decide`, an unknown type it needs made the one the function takes (`assumed`).
    fn decide_now(&mut self, rule: Rule, g: &Ty, p: &Ty, r: &Ty) -> Outcome {
        match self.decide(rule, g, p, r) {
            Outcome::Wait => match self.assumed(rule, g, p) {
                (a, Some(b)) if !self.unify(&a, &b) => Outcome::Fail,
                _ => match self.decide(rule, g, p, r) {
                    Outcome::Wait => self.default(rule, g, p, r),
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
    pub(crate) fn junction(&mut self, rule: Rule, g: &Ty, p: &Ty, r: &Ty, at: At, allow: u8, reads: Option<&Ty>, why: impl Fn(&Infer<'a>, Fault, &Ty, &Ty) -> Option<String> + 'a) -> Result<Ty, String> {
        if (!self.waiting.is_empty() || !self.same.is_empty()) && self.trail.len() != self.settled {
            self.settle()?;
        }
        match self.decide(rule, g, p, r) {
            Outcome::Wait => {
                let gives = self.fresh();
                let on = self.unknowns(g);
                self.waiting.push(Junction { rule, g: g.clone(), p: p.clone(), r: r.clone(), gives: gives.clone(), at, allow, reads: reads.cloned(), on, why: Box::new(why) });
                Ok(gives)
            }
            Outcome::Fail => match why(self, Fault::NoRule, g, p) {
                Some(e) => Err(e),
                None => Ok(r.clone()),
            },
            Outcome::Fed(f, t) => {
                self.fed(f, at, allow, g, p, reads, &why)?;
                Ok(t)
            }
        }
    }

    /// Writes the feed `f` a junction of `g` and `p` is decided with at `at`, and binds the
    /// type its arguments read; an error where `allow` does not take it.
    #[allow(clippy::too_many_arguments)]
    fn fed(&mut self, f: Feed, at: At, allow: u8, g: &Ty, p: &Ty, reads: Option<&Ty>, why: &dyn Fn(&Infer<'a>, Fault, &Ty, &Ty) -> Option<String>) -> Result<(), String> {
        if allow & (1 << f as u8) == 0
            && let Some(e) = why(self, Fault::Feed(f), g, p)
        {
            return Err(e);
        }
        match at {
            At::Feed(c) => c.set_feed(f),
            At::Wrap(c, i) => c.set_wrap(i, f),
            At::Out => self.out = f,
            At::Nowhere => {}
        }
        if let Some(a) = reads {
            let on = if matches!(f, Feed::Single | Feed::SingleOpt) { g } else { p };
            self.unify(a, on);
        }
        Ok(())
    }

    /// Decides the waiting junction `j`: true where it was.
    fn take(&mut self, j: &Junction<'a>, forced: bool) -> Result<bool, String> {
        let t = match self.decide(j.rule, &j.g, &j.p, &j.r) {
            Outcome::Wait if forced => self.default(j.rule, &j.g, &j.p, &j.r),
            o => o,
        };
        let t = match t {
            Outcome::Wait => return Ok(false),
            Outcome::Fail => match (j.why)(self, Fault::NoRule, &j.g, &j.p) {
                Some(e) => return Err(e),
                None => return Ok(true),
            },
            Outcome::Fed(f, t) => {
                self.fed(f, j.at, j.allow, &j.g, &j.p, j.reads.as_ref(), &*j.why)?;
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

    /// Makes the values of the `X?` equations the same where both are now known, or, with
    /// `last`, all of them.
    fn equate(&mut self, last: bool) -> Result<(), String> {
        let mut i = 0;
        while i < self.same.len() {
            let (x, y) = self.same[i].clone();
            let (a, b) = (self.inside(&x).clone(), self.inside(&y).clone());
            if !last && (matches!(a, Ty::Var(_)) || matches!(b, Ty::Var(_))) {
                i += 1;
                continue;
            }
            self.same.remove(i);
            if !self.unify(&a, &b) {
                return Err(format!("{} and {} are not the same type", self.zonk(&Ty::opt(a)), self.zonk(&Ty::opt(b))));
            }
            i = 0;
        }
        Ok(())
    }

    /// Decides the waiting junctions whose variables are now bound, until none is.
    pub(crate) fn settle(&mut self) -> Result<(), String> {
        self.equate(false)?;
        let mut i = 0;
        while i < self.waiting.len() {
            if self.waiting[i].on.iter().all(|&k| k == u32::MAX || self.vars[k as usize].is_none()) {
                i += 1;
                continue;
            }
            let mut j = self.waiting.remove(i);
            match self.take(&j, false)? {
                true => {
                    self.equate(false)?;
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
        let inside = match self.top(g) {
            Ty::Opt(e) => var(self.inside(e)),
            Ty::List(e) => var(self.top(e)),
            _ => u32::MAX,
        };
        [var(self.top(g)), inside]
    }

    /// Decides every junction left at the end of a check, in rounds: the unknown types no
    /// waiting step gives are made the ones their functions take there (`assumed`), all of a
    /// round before any of its junctions is decided, then the junctions they decide, and the
    /// rest are decided by the types that gives. So the order junctions were made in does not
    /// count; a type that cannot be both is an error asking for it to be written.
    pub(crate) fn finish(&mut self) -> Result<(), String> {
        loop {
            self.settle()?;
            if self.waiting.is_empty() {
                return self.equate(true);
            }
            let mut given: Vec<(usize, u32)> = Vec::new();
            for (i, w) in self.waiting.iter().enumerate() {
                for t in [Some(&w.gives), w.reads.as_ref(), Some(&w.p)].into_iter().flatten() {
                    self.each_var(t, &mut |k| given.push((i, k)));
                }
            }
            let needs: Vec<(Ty, Option<Ty>)> = self.waiting.iter().map(|j| self.assumed(j.rule, &j.g, &j.p)).collect();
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
                if let Some(b) = b
                    && !self.attempt(|cx| cx.unify(a, b))
                {
                    return Err(self.open_type(a, &js, &assumed));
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
            Ty::List(t) | Ty::Opt(t) | Ty::Returned(t) => self.each_var(t, f),
            Ty::Fn(a, b) => {
                self.each_var(a, f);
                self.each_var(b, f);
            }
            Ty::Tuple(ts) => ts.iter().for_each(|t| self.each_var(t, f)),
            _ => {}
        }
    }

    /// The error where the unknown type `a` the junctions `js` wait on is taken (`assumed`) as
    /// types that differ.
    fn open_type(&self, a: &Ty, js: &[Junction<'a>], assumed: &[(Ty, Option<Ty>)]) -> String {
        let takes: Vec<String> = js.iter().zip(assumed).filter(|(_, (b, _))| b == a).map(|(j, _)| (j.why)(self, Fault::NoRule, &j.g, &j.p).unwrap_or_default().split(';').next().unwrap_or_default().to_string()).collect();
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
    /// takes fed to it as a junction feeds them give what `want` gives.
    pub(crate) fn fn_fits(&mut self, have: &Ty, want: &Ty) -> bool {
        self.attempt(|cx| match (cx.resolve(have), cx.resolve(want)) {
            (Ty::Fn(p, r), Ty::Fn(w, v)) => match cx.decide_now(Rule::Input, &w, &p, &r) {
                Outcome::Fed(_, t) => matches!(cx.decide_now(Rule::Arg, &t, &v, &v), Outcome::Fed(..)),
                _ => false,
            },
            (h, w) => cx.unify(&h, &w),
        })
    }

    /// Whether a value of type `g` can be fed to an input of type `p`.
    pub(crate) fn feeds(&mut self, g: &Ty, p: &Ty) -> bool {
        matches!(self.decide_now(Rule::Input, g, p, &Ty::Nothing), Outcome::Fed(..))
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
        if s.eq {
            for k in base..base + n {
                self.eq[k as usize] = true;
            }
        }
        Inst { sig: s, base: Some(base) }
    }

    /// Records that the call of `f` on the input `input` needs the values of its variables
    /// `inst` made to compare.
    pub(crate) fn needs_eq(&mut self, inst: &Inst, f: &'a str, input: &Ty) {
        if let (true, Some(base)) = (inst.sig.eq, inst.base) {
            for k in base..base + inst.sig.vars() {
                self.eq_calls.push((k, f, input.clone()));
            }
        }
    }

    /// The error of an `@eq` call whose values are functions.
    pub(crate) fn check_eq(&self) -> Result<(), String> {
        for (k, f, input) in &self.eq_calls {
            if self.zonk(&Ty::Var(*k)).has_fn() {
                return Err(format!("{f} compares elements, and {} holds functions, which are not compared", self.zonk(input)));
            }
        }
        Ok(())
    }

    /// Whether the variable `k` is one an `@eq` call needs values of that compare.
    fn is_eq(&self, k: u32) -> bool {
        self.eq[k as usize]
    }

    /// The types `ts` of a function's signature with their variables left made the type
    /// variables of the signature, by first appearance, and whether it needs values that
    /// compare.
    pub(crate) fn generalize(&self, ts: &[Ty]) -> (Vec<Ty>, bool) {
        let zonked: Vec<Ty> = ts.iter().map(|t| self.zonk(t)).collect();
        let mut order: Vec<u32> = Vec::new();
        let mut eq = false;
        let out = zonked
            .iter()
            .map(|t| {
                t.map_vars(&mut |k| {
                    eq |= self.is_eq(k);
                    let i = order.iter().position(|o| *o == k).unwrap_or_else(|| {
                        order.push(k);
                        order.len() - 1
                    });
                    Ty::Var(i as u32)
                })
            })
            .collect();
        (out, eq)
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

    pub(crate) fn input(&self) -> Option<Cow<'_, Ty>> {
        self.sig.input.as_ref().map(|i| self.ty(&i.ty))
    }
}

impl Ty {
    /// Whether it holds a function type.
    pub(crate) fn has_fn(&self) -> bool {
        match self {
            Ty::Fn(..) => true,
            Ty::List(t) | Ty::Opt(t) | Ty::Returned(t) => t.has_fn(),
            Ty::Tuple(ts) => ts.iter().any(Ty::has_fn),
            _ => false,
        }
    }
}
