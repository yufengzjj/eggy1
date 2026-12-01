//! The checks of the pipelines a run may use (`Compiled::check`): local variables read before
//! they are bound; and what a pipeline uses, which the warnings read too.

use super::ast::{Fun, Holds, Pipe, Slot, show};
use super::defs::{Call, expand};
use super::program::Compiled;
use super::run::{Gives, Top};
use super::vars::var;

impl Compiled {
    /// Rejects pipelines that cannot run: a read of a local variable that is not bound on every
    /// way there.
    pub(crate) fn check(&self) -> Result<(), String> {
        self.check_uses(&self.uses())
    }

    /// `check` with what each function's body uses (`uses`).
    pub(crate) fn check_uses(&self, all: &[(String, Uses)]) -> Result<(), String> {
        for (name, uses) in all {
            if let Some((f, r)) = uses.lost_assignment() {
                let who = if name.is_empty() { "the program" } else { name };
                return Err(format!("{who} binds {f} to a function value that assigns {r}, a variable of the run where {f} is bound: {f} holds a copy of the variables it reads, so the assignment would not reach {r}; pass the pipeline as an argument instead"));
            }
        }
        self.check_top(&all[0].1)?;
        self.check_flow()?;
        for (name, uses) in &all[1..] {
            if let Some(r) = &uses.unsaved {
                return Err(format!("{name} reads {} {r} where it may be unbound: {}", uses.kind(r), bind_before(uses, r)));
            }
        }
        Ok(())
    }

    /// The top-level steps of the program, whose uses are `top`: a local variable read before
    /// a step binds it, and a variable read by a step that runs before the variable's
    /// definition, or by that definition.
    fn check_top(&self, top: &Uses) -> Result<(), String> {
        let run: Vec<&super::run::Top> = self.program.iter().filter(|t| t.run).collect();
        let defined_at = |i: usize| run.iter().position(|t| matches!(t.pipe, Pipe::Bind(Slot::Global(j), _) if t.defines && j == i));
        for (k, t) in run.iter().enumerate() {
            let (mut read, mut bound, mut seen) = (Vec::new(), Vec::new(), Vec::new());
            match &t.pipe {
                Pipe::Bind(Slot::Global(_), e) if t.defines => globals_read(e, &self.defs, &mut read, &mut bound, &mut seen),
                p => globals_read(p, &self.defs, &mut read, &mut bound, &mut seen),
            }
            let early = read.into_iter().filter(|i| !bound.contains(i)).find(|i| defined_at(*i).is_some_and(|j| j >= k));
            if let Some(i) = early {
                let n = var(i).name;
                return Err(match defined_at(i) == Some(k) {
                    true => format!("{} reads {n}, the name it defines", show(&t.pipe)),
                    false => format!("{} reads {n} before it is defined", show(&t.pipe)),
                });
            }
        }
        match &top.unsaved {
            Some(r) => Err(format!("the program reads {} {r} where it may be unbound: {}", top.kind(r), bind_before(top, r))),
            None => Ok(()),
        }
    }

    /// What the top-level steps use, one sequence: the value of the steps before is dropped
    /// where it is in any sequence.
    fn top_uses(&self) -> Uses {
        let mut uses = Uses::default();
        let mut unread = false;
        for t in &self.program {
            if t.run {
                match t.gives {
                    Gives::Fn => unread = true,
                    _ if t.pipe.call().is_some_and(|(c, _)| c.def.inline && !c.def.timed()) => flat_stages(&t.pipe).iter().for_each(|p| dropped(p, &mut unread, &mut uses.dropping)),
                    _ => dropped(&t.pipe, &mut unread, &mut uses.dropping),
                }
            }
            match t.gives {
                Gives::Num => uses.expr(&t.pipe),
                _ => uses.walk(&t.pipe),
            }
            if uses.unsaved.is_some() {
                break;
            }
        }
        uses
    }

    /// What each step gives against what the next takes (`flow`) in the top-level steps; each
    /// function's body is checked where it is defined.
    fn check_flow(&self) -> Result<(), String> {
        use super::types::Ty;
        let cx = &mut super::infer::Infer::none();
        let mut t = Ty::Nothing;
        let mut before = None;
        for top in &self.program {
            match top.gives {
                Gives::Fn => {}
                _ => t = super::flow::step(cx, &top.pipe, &t).map_err(|e| super::flow::fn_given(cx, before, e))?,
            }
            if super::eval::step_kind(&top.pipe) != super::eval::StepKind::Nothing {
                before = Some(&top.pipe);
            }
        }
        let value = match self.program.iter().rfind(|t| t.run) {
            Some(Top { pipe: p @ Pipe::Var(Slot::Local(_, Holds::Fn(f))), gives: Gives::Fn, .. }) => Some((show(p), f.clone())),
            _ => before.map(|p| (show(p), t)),
        };
        if let Some((stage, t)) = value {
            let show = super::traits::core(super::traits::Core::Show);
            cx.want(super::infer::Need::Trait(show), vec![t], self.shows, &format!("the program writes its value {stage}"));
        }
        cx.finish()?;
        cx.write_checked();
        let top = super::traits::Owner { what: String::new(), wheres: Default::default(), obs: cx.top_needs(), before: None };
        super::traits::solve(&[top], &[])
    }

    /// What the top-level steps use, named by the empty name, then each function's body by
    /// name, with what it uses.
    pub(crate) fn uses(&self) -> Vec<(String, Uses)> {
        let roots: Vec<(String, &Pipe, Vec<String>)> = self.defs.iter().filter(|d| !d.has_names() && !d.inline).map(|d| (d.name.clone(), &*d.body, d.bound())).collect();
        let mut called = Vec::new();
        roots.iter().for_each(|(_, p, _)| instances(p, &self.defs, &mut called));
        let of = |p: &Pipe, bound: Vec<String>| {
            let mut uses = Uses::default();
            uses.saved.extend(bound.iter().cloned());
            uses.bound.extend(bound.iter().cloned());
            uses.reads.extend(bound);
            uses.walk(p);
            if binds(p) {
                uses.idle_assign.push(bound_name(p));
            }
            uses
        };
        let mut out: Vec<(String, Uses)> = std::iter::once((String::new(), self.top_uses())).chain(roots.iter().map(|(name, p, bound)| (name.clone(), of(p, bound.clone())))).collect();
        out.extend(called.iter().map(|(name, _, body, bound)| (name.clone(), of(body, bound.clone()))));
        out
    }
}

/// The calls in `p` of functions with name parameters, and those in the bodies they run, each
/// once per function and name arguments: the function's name, the name arguments, the body.
fn instances(p: &Pipe, defs: &[std::sync::Arc<super::defs::Def>], out: &mut Vec<(String, Vec<String>, std::sync::Arc<Pipe>, Vec<String>)>) {
    p.each(&mut |q| instances(q, defs, out));
    if let Some((c, _)) = p.call()
        && c.def.inline
    {
        instances(&c.body, defs, out);
    } else if let Pipe::App(super::ast::Fun::Def(c), args) = p
        && c.def.has_names()
    {
        let c = c.latest(args, defs);
        let names: Vec<String> = args.iter().filter_map(|a| if let Pipe::Name(n) = a { Some(n.clone()) } else { None }).collect();
        if !out.iter().any(|(n, ns, ..)| *n == c.def.name && *ns == names) {
            out.push((c.def.name.clone(), names, c.body.clone(), c.def.bound()));
            instances(&c.body, defs, out);
        }
    }
}

/// The global variables `p` reads into `read` and binds into `bound`, also in the bodies of the
/// functions it calls (`seen`, by name, each once).
fn globals_read(p: &Pipe, defs: &[std::sync::Arc<super::defs::Def>], read: &mut Vec<usize>, bound: &mut Vec<usize>, seen: &mut Vec<String>) {
    let all = |ps: &[Pipe], read: &mut Vec<usize>, bound: &mut Vec<usize>, seen: &mut Vec<String>| ps.iter().for_each(|q| globals_read(q, defs, read, bound, seen));
    match p {
        Pipe::Var(Slot::Global(i)) => read.push(*i),
        Pipe::Bind(x, q) => {
            globals_read(q, defs, read, bound, seen);
            if let Slot::Global(i) = x {
                bound.push(*i);
            }
        }
        Pipe::App(f, ps) => {
            all(ps, read, bound, seen);
            if let Fun::Def(c) = f
                && !seen.contains(&c.def.name)
            {
                seen.push(c.def.name.clone());
                let d = c.latest_def(defs);
                let body = if std::sync::Arc::ptr_eq(d, &c.def) { c.body.clone() } else { d.body.clone() };
                globals_read(&body, defs, read, bound, seen);
                if let Some(v) = &d.value {
                    globals_read(v, defs, read, bound, seen);
                }
            }
        }
        Pipe::Seq(ps) => all(ps, read, bound, seen),
        Pipe::Index(q, _) | Pipe::Unpack(_, q) | Pipe::FnValue(q) => globals_read(q, defs, read, bound, seen),
        Pipe::Tuple(ps) => ps.iter().for_each(|(q, _)| globals_read(q, defs, read, bound, seen)),
        Pipe::Apply(a) => match &a.head {
            super::ast::Head::Call { call, .. } => globals_read(call, defs, read, bound, seen),
            super::ast::Head::Value(f, args) => {
                globals_read(f, defs, read, bound, seen);
                args.iter().for_each(|(q, _)| globals_read(q, defs, read, bound, seen));
            }
        },
        Pipe::Choice(c) => c.readings.iter().flatten().for_each(|q| globals_read(q, defs, read, bound, seen)),
        Pipe::Num(_) | Pipe::Name(_) | Pipe::Text(_) | Pipe::Var(_) => {}
    }
}

/// How to bind `r` before its read: outside the arguments of calls, which may not run.
fn bind_before(uses: &Uses, r: &str) -> String {
    let how = if uses.kind(r) == FUNCTION { format!("{r}:TYPE = ...") } else { format!("{r} = ...") };
    format!("bind it ({how}) before the read, not in an argument of a call")
}

/// Whether `p` only binds a global: an assignment.
fn binds(p: &Pipe) -> bool {
    matches!(p, Pipe::Bind(Slot::Global(_), _))
}

/// The global variable the assignment `p` binds, as the program writes it.
fn bound_name(p: &Pipe) -> String {
    match p {
        Pipe::Bind(Slot::Global(i), _) => super::vars::var(*i).shown(),
        p => show(p),
    }
}

/// What a pipeline uses, for `Compiled::check` and `Compiled::warnings`.
#[derive(Default)]
pub(crate) struct Uses {
    /// The local variables bound by now on every way here: by a step before in the sequence
    /// or in one enclosing it, not in an argument of a call; each pipeline has its own.
    pub(crate) saved: Vec<String>,
    /// Every local variable bound, in order, also in arguments.
    pub(crate) bound: Vec<String>,
    /// The first local variable read where it may be unbound.
    pub(crate) unsaved: Option<String>,
    /// Every local variable read.
    pub(crate) reads: Vec<String>,
    /// The global variables assigned as the last step of their sequence, a binding nothing reads.
    pub(crate) idle_assign: Vec<String>,
    /// The variables assigned twice in a sequence with no read or other step between.
    pub(crate) reassigned: Vec<String>,
    /// The local variables bound and not read since on every path that reaches this point,
    /// from bindings at the same level of `if`s and other parts that may not run.
    pub(crate) pending: Vec<String>,
    /// The local variables bound again where they are `pending`: the earlier value is never
    /// read.
    pub(crate) dead: Vec<String>,
    /// The steps that do not use their input after a step that gives a value, which is dropped.
    pub(crate) dropping: Vec<String>,
    /// The local variables bound or read as function values; the others are value variables.
    pub(crate) kinds: Vec<(String, &'static str)>,
    /// Each function variable bound to a closure, with the positions in `bound` of the bindings
    /// in its body; inner ones first.
    pub(crate) closures: Vec<(String, std::ops::Range<usize>)>,
    /// The `case`s whose `_` takes no tag.
    pub(crate) idle_cases: Vec<String>,
}

const VALUE: &str = "variable";
const FUNCTION: &str = "function variable";

impl Uses {
    fn walk(&mut self, p: &Pipe) {
        match p {
            Pipe::App(Fun::Builtin(b), _) if b.sig.is_number() => self.expr(p),
            Pipe::App(Fun::Builtin(b), args) => self.app(b, args),
            Pipe::Bind(Slot::Local(r, Holds::Value), p) => {
                self.walk(p);
                self.bound(r);
                if binds(p) {
                    self.idle_assign.push(bound_name(p));
                }
            }
            Pipe::Var(Slot::Local(r, Holds::Value)) => self.read(r),
            Pipe::Var(Slot::Local(r, Holds::Fn(_))) => self.read_as(r, FUNCTION),
            Pipe::Bind(Slot::Local(r, Holds::Fn(t)), p) => {
                let start = self.bound.len();
                if t.is_step() { self.walk(p) } else { self.expr(p) }
                if t.reads_input() && !matches!(**p, Pipe::Index(..)) {
                    self.closures.push((r.clone(), start..self.bound.len()));
                }
                self.bound_as(r, FUNCTION);
            }
            Pipe::Bind(_, v) => self.expr(v),
            Pipe::Tuple(ps) => self.positions(ps),
            Pipe::Index(t, _) => self.walk(t),
            Pipe::Unpack(slots, e) => {
                self.walk(e);
                for x in slots.iter() {
                    match x {
                        Slot::Local(r, Holds::Value) => self.bound(r),
                        Slot::Local(r, Holds::Fn(_)) => self.bound_as(r, FUNCTION),
                        x => unreachable!("{x:?} is not a local variable"),
                    }
                }
            }
            Pipe::Seq(ps) => self.seq(ps),
            // An `@inline` body is checked as written out where it is called.
            Pipe::App(Fun::Def(c), args) if c.def.inline => {
                for (a, p) in args.iter().zip(c.params().iter()) {
                    match &p.ty {
                        super::types::Ty::Fn(..) if p.ty.is_expr() => self.arg(|u| u.expr(a)),
                        super::types::Ty::Fn(..) => {}
                        _ => self.arg(|u| u.walk(a)),
                    }
                }
                match c.def.timed() {
                    true => self.arg(|u| u.walk(&expand(c, args))),
                    false => self.walk(&expand(c, args)),
                }
            }
            // A pipeline argument runs with the caller's local variables, at any point of the call
            // and any number of times.
            Pipe::App(Fun::Def(c), args) => {
                args.get(c.def.sig.params.len()).filter(|_| c.def.step()).iter().for_each(|p| self.arg(|u| u.walk(p)));
                self.call_args(c, args);
            }
            Pipe::Var(Slot::Param(..)) => {}
            Pipe::Apply(a) => self.apply(a),
            e => self.expr(e),
        }
    }

    /// A function value applied or left with parameters: the function and the arguments
    /// written, which run where it is applied.
    fn apply(&mut self, a: &super::ast::Apply) {
        match &a.head {
            super::ast::Head::Call { call, .. } => self.arg(|u| u.walk(call)),
            super::ast::Head::Value(f, args) => {
                self.walk(f);
                args.iter().for_each(|(q, t)| self.arg(|u| if t.is_expr() { u.expr(q) } else { u.walk(q) }));
            }
        }
    }

    /// The positions of a tuple: expressions, and the others as steps.
    fn positions(&mut self, ps: &[(Pipe, super::types::Ty)]) {
        for (q, t) in ps {
            match t.is_expr() {
                true => self.expr(q),
                false => self.walk(q),
            }
        }
    }

    /// The steps `ps` of a sequence.
    fn seq(&mut self, ps: &[Pipe]) {
        let written = ps;
        let flat: Vec<Pipe>;
        let ps = match ps.iter().any(|p| p.call().is_some_and(|(c, _)| c.def.inline && !c.def.timed())) {
            true => {
                flat = ps.iter().flat_map(flat_stages).collect();
                &flat
            }
            false => ps,
        };
        let mut pending: Vec<usize> = Vec::new();
        for p in ps {
            match p {
                Pipe::Bind(Slot::Global(i), v) => {
                    if reads_var(v, *i) {
                        pending.retain(|j| j != i);
                    }
                    self.assigned(&mut pending, *i);
                }
                _ => pending.clear(),
            }
        }
        let mut unread = false;
        ps.iter().for_each(|p| dropped(p, &mut unread, &mut self.dropping));
        ps.iter().for_each(|p| self.walk(p));
        // The list arguments of the `@inline` calls written out are read there.
        for (c, args) in written.iter().filter_map(|p| p.call()).filter(|(c, _)| c.def.inline) {
            for (a, p) in args.iter().zip(c.params().iter()) {
                if let (Pipe::Var(Slot::Local(r, Holds::Value)), false) = (a, matches!(p.ty, super::types::Ty::Fn(..))) {
                    self.seen(r);
                }
            }
        }
        if let Some(a) = ps.last().filter(|p| binds(p)) {
            self.idle_assign.push(bound_name(a));
        }
    }

    /// `f` on an argument of a call: what it binds counts in it only, since the call may not
    /// run it, or run it after the others.
    fn arg(&mut self, f: impl FnOnce(&mut Self)) {
        let n = self.saved.len();
        f(self);
        self.saved.truncate(n);
    }

    fn app(&mut self, b: &'static super::builtins::Builtin, args: &[Pipe]) {
        if let Some(c) = super::sums::cases(b) {
            if c.idle && args.len() >= c.branches.len() {
                self.idle_cases.push(super::ast::show(&Pipe::App(Fun::Builtin(b), args.into())));
            }
            if let Some(x) = args.get(c.branches.len()) {
                self.arg(|u| u.walk(x));
            }
            let (before, n) = (std::mem::take(&mut self.pending), self.reads.len());
            args.iter().take(c.branches.len()).for_each(|a| self.arg(|u| u.walk(a)));
            self.pending = before.into_iter().filter(|r| !self.reads[n..].contains(r)).collect();
            return;
        }
        if let Some(k) = super::flow::written_last_at(b, args) {
            self.arg(|u| u.walk(&args[k]));
            return self.app(b, &args[..k]);
        }
        match b.name {
            "show" | "parse" | "union" => args.iter().for_each(|a| self.arg(|u| u.walk(a))),
            "first" => {
                if let Some((a, rest)) = args.split_first() {
                    self.arg(|u| u.walk(a));
                    rest.iter().for_each(|p| self.maybe(p));
                }
            }
            "best" => {
                args[1..].iter().for_each(|p| self.arg(|u| u.walk(p)));
                self.arg(|u| u.expr(&args[0]));
            }
            "if" => {
                self.arg(|u| u.expr(&args[0]));
                let (before, n) = (std::mem::take(&mut self.pending), self.reads.len());
                self.arg(|u| u.walk(&args[1]));
                let after_a = std::mem::take(&mut self.pending);
                self.arg(|u| u.walk(&args[2]));
                let both: Vec<String> = self.pending.drain(..).filter(|r| after_a.contains(r)).collect();
                self.pending = before.into_iter().filter(|r| !self.reads[n..].contains(r)).collect();
                for r in both {
                    if !self.pending.contains(&r) {
                        self.pending.push(r);
                    }
                }
            }
            "retry" => {
                self.arg(|u| u.walk(&args[1]));
                self.arg(|u| u.expr(&args[0]));
                self.maybe(&args[2]);
            }
            "filter" => self.arg(|u| u.expr(&args[0])),
            "print" => args.iter().for_each(|a| match a {
                Pipe::Var(Slot::Local(r, Holds::Value)) => self.read(r),
                Pipe::Name(_) | Pipe::Text(_) => {}
                s if super::flow::is_list_step(s) => self.arg(|u| u.walk(s)),
                e => self.arg(|u| u.expr(e)),
            }),
            "scope" => self.arg(|u| u.walk(&args[0])),
            "tag" | "origin" => self.arg(|u| u.walk(&args[1])),
            "regions" => {
                self.repeated(&args[0]);
                self.repeated(&args[1]);
            }
            "again" => {
                self.repeated(&args[0]);
                self.arg(|u| u.walk(&args[1]));
            }
            _ => self.functions(b, args),
        }
    }

    /// The function arguments of a call of `b`, which may run any number of times.
    fn functions(&mut self, b: &super::builtins::Builtin, args: &[Pipe]) {
        for (i, a) in args.iter().enumerate() {
            match b.sig.param(i) {
                Some(p) if p.ty.is_step() => self.repeated(a),
                Some(p) if !matches!(p.ty, super::types::Ty::Fn(..)) => self.arg(|u| u.walk(a)),
                _ => {}
            }
        }
    }

    fn call_args(&mut self, c: &Call, args: &[Pipe]) {
        use super::types::Ty;
        for (a, p) in args.iter().zip(c.params().iter()) {
            match &p.ty {
                Ty::Fn(..) if p.ty.is_expr() => self.arg(|u| u.expr(a)),
                Ty::Fn(..) => self.repeated(a),
                _ => self.arg(|u| u.walk(a)),
            }
        }
    }

    fn assigned(&mut self, pending: &mut Vec<usize>, i: usize) {
        if pending.contains(&i) {
            self.reassigned.push(var(i).name.to_string());
        } else {
            pending.push(i);
        }
    }

    /// A function argument `p`, run any number of times.
    fn repeated(&mut self, p: &Pipe) {
        self.maybe(p);
    }

    /// An argument `p` run or not. A binding in `p` does not make an earlier one dead (`t = id
    /// | (if c (t = id) id)` keeps a default), and only what is pending either way stays
    /// pending.
    fn maybe(&mut self, p: &Pipe) {
        let (before, n) = (std::mem::take(&mut self.pending), self.reads.len());
        self.arg(|u| u.walk(p));
        self.pending = before.into_iter().filter(|r| !self.reads[n..].contains(r)).collect();
    }

    fn bound(&mut self, r: &str) {
        self.saved.push(r.to_string());
        self.bound.push(r.to_string());
        if self.pending.iter().any(|s| s == r) {
            self.dead.push(r.to_string());
        } else {
            self.pending.push(r.to_string());
        }
    }

    fn seen(&mut self, r: &str) {
        self.reads.push(r.to_string());
        self.pending.retain(|s| s != r);
    }

    fn bound_as(&mut self, r: &str, kind: &'static str) {
        self.kinds.push((r.to_string(), kind));
        self.bound(r);
    }

    fn read_as(&mut self, r: &str, kind: &'static str) {
        self.kinds.push((r.to_string(), kind));
        self.read(r);
    }

    /// A function variable whose closure assigns a variable that the run it is bound in binds
    /// too, and that variable: the closure holds a copy, so the assignment is lost.
    fn lost_assignment(&self) -> Option<(&str, &str)> {
        let innermost = |i: usize| self.closures.iter().find(|(_, c)| c.contains(&i)).map(|(_, c)| c);
        self.closures.iter().find_map(|(f, inside)| {
            let encloses = |c: Option<&std::ops::Range<usize>>| c.is_none_or(|c| c.start <= inside.start && inside.end <= c.end && c != inside);
            let outside = |r: &String| (0..self.bound.len()).any(|i| !inside.contains(&i) && self.bound[i] == *r && encloses(innermost(i)));
            self.bound[inside.clone()].iter().find(|r| outside(r)).map(|r| (f.as_str(), r.as_str()))
        })
    }

    /// What `r` is, for messages: a value variable unless bound or read as another kind.
    pub(crate) fn kind(&self, r: &str) -> &'static str {
        self.kinds.iter().find(|(n, _)| n == r).map_or(VALUE, |(_, k)| k)
    }

    fn read(&mut self, r: &str) {
        self.seen(r);
        if self.unsaved.is_none() && !self.saved.iter().any(|s| s == r) {
            self.unsaved = Some(r.to_string());
        }
    }

    fn expr(&mut self, e: &Pipe) {
        match e {
            Pipe::App(Fun::Builtin(b), args) if super::sums::cases(b).is_some() => self.app(b, args),
            Pipe::App(Fun::Builtin(b), args) => {
                let args = match super::flow::written_last_at(b, args) {
                    Some(k) => {
                        self.arg(|u| u.walk(&args[k]));
                        &args[..k]
                    }
                    None => &args[..],
                };
                for (i, a) in args.iter().enumerate() {
                    match a {
                        _ if b.sig.param(i).is_some_and(|p| p.ty.is_step()) => self.repeated(a),
                        Pipe::Name(r) => self.read(r),
                        a => self.arg(|u| u.expr(a)),
                    }
                }
            }
            // Every operand runs, in order, but those after the first of `&&` and `||`.
            Pipe::App(Fun::Op(o, _), args) => match o {
                super::builtins::Operator::And | super::builtins::Operator::Or => {
                    if let Some((a, rest)) = args.split_first() {
                        self.expr(a);
                        rest.iter().for_each(|a| self.arg(|u| u.expr(a)));
                    }
                }
                _ => args.iter().for_each(|a| self.expr(a)),
            },
            Pipe::Seq(ps) => {
                let Some((e, steps)) = ps.split_last() else { return };
                match steps {
                    [p] => self.walk(p),
                    ps => self.seq(ps),
                }
                self.expr(e);
            }
            Pipe::App(Fun::Def(c), args) => {
                args.get(c.def.params.len()).iter().for_each(|p| self.arg(|u| u.walk(p)));
                self.call_args(c, args);
            }
            Pipe::Var(Slot::Local(r, Holds::Fn(_))) => self.read_as(r, FUNCTION),
            Pipe::Var(Slot::Local(r, Holds::Value)) => self.read(r),
            Pipe::Tuple(ps) => self.positions(ps),
            Pipe::Index(t, _) => self.walk(t),
            Pipe::Apply(a) => self.apply(a),
            _ => {}
        }
    }
}

/// The step `p` of a sequence, after steps that leave a value no step read since where
/// `unread`: a step that does not use its input drops that value, which `dropping` records.
fn dropped(p: &Pipe, unread: &mut bool, dropping: &mut Vec<String>) {
    match super::eval::step_kind(p) {
        super::eval::StepKind::Nothing => *unread = *unread && !uses_input(p),
        _ => {
            if *unread && !uses_input(p) && !super::defs::any(p, false, &mut |q| matches!(q, Pipe::Var(Slot::Local(n, _)) if n.contains('#'))) {
                dropping.push(show(p));
            }
            *unread = true;
        }
    }
}

/// The stages `p` stands for in a sequence, for `Uses`: those of an `@inline` body written
/// out, after a `filter` of each numeric argument (read at the call, a step there).
fn flat_stages(p: &Pipe) -> Vec<Pipe> {
    match p {
        Pipe::App(Fun::Def(c), args) if c.def.inline && !c.def.timed() => {
            let params = c.params();
            let num = args.iter().zip(params.iter()).filter(|(_, p)| p.ty.is_expr());
            let filters = num.map(|(e, _)| Pipe::app("filter", vec![e.clone()]));
            let body = expand(c, args);
            let body = match &*body {
                Pipe::Seq(ps) if c.def.flat => ps.iter().flat_map(flat_stages).collect(),
                q => flat_stages(q),
            };
            filters.chain(body).collect()
        }
        _ => vec![p.clone()],
    }
}

/// Whether `e` reads the variable at `i`.
fn reads_var(e: &Pipe, i: usize) -> bool {
    let list = |p: &Pipe| matches!(p, Pipe::Var(Slot::Local(_, Holds::Value)));
    match e {
        Pipe::Var(Slot::Global(j)) => *j == i,
        Pipe::App(Fun::Builtin(b), cs) => match b.last_at(cs) {
            Some(k) => !list(&cs[k]) && (!cs[k].picks() || reads_var(&cs[k], i)) || cs[..k].iter().any(|c| reads_var(c, i)),
            None => cs.iter().any(|c| reads_var(c, i)),
        },
        Pipe::App(Fun::Op(..), cs) => cs.iter().any(|c| reads_var(c, i)),
        Pipe::Seq(ps) => !matches!(&ps[..ps.len() - 1], [p] if list(p)) || reads_var(&ps[ps.len() - 1], i),
        Pipe::App(Fun::Def(c), args) => {
            let params = c.params();
            let num = args.iter().zip(params.iter()).filter(|(_, p)| p.ty.is_expr());
            c.def.steps || args.get(c.def.params.len()).is_some_and(|p| !list(p)) || num.into_iter().any(|(e, _)| reads_var(e, i))
        }
        _ => false,
    }
}

/// Whether one of the arguments `args` beside a written last parameter, for `params`, reads the
/// previous step's output where it is evaluated: a value, not a function the call applies.
pub(crate) fn reads_beside(args: &[Pipe], params: &[super::types::Param]) -> bool {
    args.iter().zip(params).any(|(a, p)| !matches!(p.ty, super::types::Ty::Fn(..)) && uses_input(a))
}

/// Whether the step `p` reads the value it is given.
fn uses_input(p: &Pipe) -> bool {
    match p {
        Pipe::Name(n) => n == super::ast::INPUT,
        Pipe::Num(_) | Pipe::Text(_) | Pipe::FnValue(_) => false,
        Pipe::Var(Slot::Global(_) | Slot::Local(_, Holds::Value)) => false,
        Pipe::Tuple(ps) => ps.iter().any(|(q, t)| !t.is_function() && uses_input(q)),
        Pipe::Index(t, _) | Pipe::Unpack(_, t) => uses_input(t),
        Pipe::Seq(ps) => {
            for q in ps {
                if uses_input(q) {
                    return true;
                }
                if super::eval::step_kind(q) != super::eval::StepKind::Nothing {
                    return false;
                }
            }
            false
        }
        Pipe::Bind(Slot::Local(_, Holds::Fn(_)), _) => false,
        Pipe::Bind(_, e) => uses_input(e),
        Pipe::App(Fun::Builtin(b), args) if b.sig.gives_nothing() => args.iter().any(uses_input),
        Pipe::App(Fun::Op(..), args) => args.iter().any(uses_input),
        Pipe::App(Fun::Builtin(b), args) => match b.last_at(args) {
            Some(k) => uses_input(&args[k]) || reads_beside(&args[..k], &b.sig.params),
            None => b.sig.last.is_some(),
        },
        Pipe::App(Fun::Def(c), args) if c.def.sig.last.as_ref().is_some_and(|i| !matches!(i.ty, super::types::Ty::Fn(..))) && args.len() > c.def.sig.params.len() => {
            let k = c.def.sig.params.len();
            uses_input(&args[k]) || reads_beside(&args[..k], &c.def.sig.params)
        }
        Pipe::App(Fun::Def(c), args) => match args.get(c.def.params.len()) {
            Some(q) => uses_input(q),
            None if args.len() < c.def.params.len() => true,
            None => c.def.step() || c.def.implicit().is_some() || args.iter().zip(c.params().iter()).any(|(a, q)| q.ty == super::types::Ty::Num && uses_input(a)),
        },
        _ => true,
    }
}

/// Whether evaluating `e` gives the same value wherever the variables have the same values,
/// and does nothing else: literals, reads of value variables and parameters (not of the
/// deadline, which the clock moves; a parameter's argument is judged at the call), tuples,
/// operators, calls of `@pure` built-ins and of functions not `@timed` whose bodies are pure,
/// all on pure arguments. A late-bound function is judged by its definition in `defs`.
pub(crate) fn pure(e: &Pipe, defs: &[std::sync::Arc<super::defs::Def>]) -> bool {
    pure_in(e, defs, &mut Vec::new(), false)
}

/// `pure` for the body of a function that runs on its own, whose local variables are its own.
pub(crate) fn pure_body(e: &Pipe, defs: &[std::sync::Arc<super::defs::Def>]) -> bool {
    pure_in(e, defs, &mut Vec::new(), true)
}

fn pure_in(e: &Pipe, defs: &[std::sync::Arc<super::defs::Def>], seen: &mut Vec<*const super::defs::Def>, run: bool) -> bool {
    let all = |ps: &[Pipe], seen: &mut Vec<_>| ps.iter().all(|q| pure_in(q, defs, seen, run));
    match e {
        Pipe::Num(_) | Pipe::Text(_) | Pipe::Name(_) => true,
        Pipe::Var(Slot::Global(i)) => super::vars::kind(*i) != super::vars::VarKind::Deadline,
        Pipe::Var(Slot::Local(_, Holds::Value) | Slot::Param(..)) => true,
        Pipe::Var(_) => false,
        Pipe::Tuple(ps) => ps.iter().all(|(q, _)| pure_in(q, defs, seen, run)),
        Pipe::Index(q, _) | Pipe::FnValue(q) => pure_in(q, defs, seen, run),
        Pipe::Seq(ps) => all(ps, seen),
        Pipe::App(Fun::Op(..), args) => all(args, seen),
        Pipe::App(Fun::Builtin(b), args) => b.sig.pure && all(args, seen),
        Pipe::App(Fun::Def(c), args) => {
            let d = c.latest_def(defs);
            if d.timed() || !all(args, seen) {
                return false;
            }
            if seen.contains(&std::sync::Arc::as_ptr(d)) {
                return true;
            }
            seen.push(std::sync::Arc::as_ptr(d));
            match d.inline {
                true => pure_in(&c.own, defs, seen, run),
                false => pure_in(d.value.as_ref().unwrap_or(&d.body), defs, seen, true),
            }
        }
        Pipe::Apply(a) => match &a.head {
            super::ast::Head::Call { call, .. } => pure_in(call, defs, seen, run),
            super::ast::Head::Value(..) => false,
        },
        Pipe::Choice(c) => c.pick().and_then(|k| c.reading(k).ok()).is_some_and(|q| pure_in(q, defs, seen, run)),
        Pipe::Bind(Slot::Local(..), q) | Pipe::Unpack(_, q) if run => pure_in(q, defs, seen, run),
        Pipe::Bind(..) | Pipe::Unpack(..) => false,
    }
}

/// Whether the value of the argument `e` of a call may be kept for later evaluations of the
/// call (`eval::Kept`): pure, reading neither the call's input nor any variable but global ones.
pub(crate) fn reusable(e: &Pipe, defs: &[std::sync::Arc<super::defs::Def>]) -> bool {
    !uses_input(e) && !reads_run(e, false) && pure(e, defs)
}

/// Whether `e` reads a local variable, a parameter (outside the body of an `@inline` call, where
/// `params` they are its arguments, read on their own) or an argument given, which belong to the
/// run it is evaluated in.
fn reads_run(e: &Pipe, params: bool) -> bool {
    let any = |ps: &[Pipe]| ps.iter().any(|q| reads_run(q, params));
    match e {
        Pipe::Num(_) | Pipe::Text(_) | Pipe::Var(Slot::Global(_)) => false,
        Pipe::Var(Slot::Param(..)) => !params,
        Pipe::Var(_) | Pipe::Name(_) => true,
        Pipe::Tuple(ps) => ps.iter().any(|(q, _)| reads_run(q, params)),
        Pipe::Index(q, _) | Pipe::FnValue(q) | Pipe::Bind(_, q) | Pipe::Unpack(_, q) => reads_run(q, params),
        Pipe::Seq(ps) => any(ps),
        Pipe::App(Fun::Def(c), args) => any(args) || c.def.inline && reads_run(&c.own, true),
        Pipe::App(_, args) => any(args),
        Pipe::Apply(a) => match &a.head {
            super::ast::Head::Call { call, .. } => reads_run(call, params),
            super::ast::Head::Value(..) => true,
        },
        Pipe::Choice(c) => c.pick().and_then(|k| c.reading(k).ok()).is_none_or(|q| reads_run(q, params)),
    }
}
