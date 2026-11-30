//! The checks of the pipelines a run may use (`Compiled::check`): list variables read before
//! they are bound; and what a pipeline uses, which the warnings read too.

use super::ast::{Fun, Holds, Pipe, Slot, show};
use super::defs::{Call, expand};
use super::program::Compiled;
use super::run::Gives;
use super::vars::var;

impl Compiled {
    /// Rejects pipelines that cannot run: a read of a local variable that is not bound on every
    /// way there.
    pub(crate) fn check(&self) -> Result<(), String> {
        self.check_uses(&self.uses())
    }

    /// `check` with what each function's body uses (`uses`).
    pub(crate) fn check_uses(&self, all: &[(String, Uses)]) -> Result<(), String> {
        self.check_top()?;
        self.check_flow()?;
        for (name, uses) in all {
            if let Some(r) = &uses.unsaved {
                return Err(format!("{name} reads {} {r} where it may be unbound: {}", uses.kind(r), bind_before(uses, r)));
            }
        }
        Ok(())
    }

    /// The top-level steps of the program: a list variable read before a step binds it, and a
    /// variable read by a step that runs before the variable's definition, or by that definition.
    fn check_top(&self) -> Result<(), String> {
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
        let mut uses = Uses::default();
        for t in &self.program {
            match t.gives {
                Gives::Num => uses.expr(&t.pipe),
                _ => uses.walk(&t.pipe),
            }
            if let Some(r) = &uses.unsaved {
                return Err(format!("the program reads {} {r} where it may be unbound: {}", uses.kind(r), bind_before(&uses, r)));
            }
        }
        Ok(())
    }

    /// What each step gives against what the next takes (`flow`) in the top-level steps; each
    /// function's body is checked where it is defined.
    fn check_flow(&self) -> Result<(), String> {
        use super::types::Ty;
        let cx = &mut super::infer::Infer::none();
        let mut t = Ty::Nothing;
        for top in &self.program {
            match top.gives {
                Gives::Fn => {}
                _ => t = super::flow::step(cx, &top.pipe, &t)?,
            }
        }
        cx.finish()?;
        cx.check_eq()
    }

    /// Each function's body by name, with what it uses.
    pub(crate) fn uses(&self) -> Vec<(String, Uses)> {
        let roots: Vec<(String, &Pipe)> = self.defs.iter().filter(|d| !d.has_names() && !d.inline).map(|d| (d.name.clone(), &*d.body)).collect();
        let mut called = Vec::new();
        roots.iter().for_each(|(_, p)| instances(p, &self.defs, &mut called));
        let bound = |name: &str| self.defs.iter().find(|d| d.name == name).map_or_else(Vec::new, |d| d.bound());
        let of = |p: &Pipe, name: &str| {
            let mut uses = Uses::default();
            let bound = bound(name);
            uses.saved.extend(bound.iter().cloned());
            uses.bound.extend(bound.iter().cloned());
            uses.reads.extend(bound);
            uses.walk(p);
            if binds(p) {
                uses.idle_assign.push(show(p));
            }
            uses
        };
        let mut out: Vec<(String, Uses)> = roots.iter().map(|(name, p)| (name.clone(), of(p, name))).collect();
        out.extend(called.iter().map(|(name, _, body)| (name.clone(), of(body, name))));
        out
    }
}

/// The calls in `p` of functions with name parameters, and those in the bodies they run, each
/// once per function and name arguments: the function's name, the name arguments, the body.
fn instances(p: &Pipe, defs: &[std::sync::Arc<super::defs::Def>], out: &mut Vec<(String, Vec<String>, std::sync::Arc<Pipe>)>) {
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
        if !out.iter().any(|(n, ns, _)| *n == c.def.name && *ns == names) {
            out.push((c.def.name.clone(), names, c.body.clone()));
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
    /// Every list variable read.
    pub(crate) reads: Vec<String>,
    /// The assignments that end their sequence, so change nothing.
    pub(crate) idle_assign: Vec<String>,
    /// The variables assigned twice in a sequence with no read or other step between.
    pub(crate) reassigned: Vec<String>,
    /// The list variables bound and not read since on every path that reaches this point,
    /// from bindings at the same level of `if`s and other parts that may not run.
    pub(crate) pending: Vec<String>,
    /// The list variables bound again where they are `pending`: the earlier value is never
    /// read.
    pub(crate) dead: Vec<String>,
    /// The steps that do not use their input after a step that gives a value, which is dropped.
    pub(crate) dropping: Vec<String>,
    /// The local variables bound or read as numbers or function values; the others are
    /// list variables.
    pub(crate) kinds: Vec<(String, &'static str)>,
}

const LIST: &str = "list variable";
const NUMBER: &str = "number variable";
const TEXT: &str = "text variable";
const FUNCTION: &str = "function variable";
const TUPLE: &str = "tuple variable";

impl Uses {
    fn walk(&mut self, p: &Pipe) {
        match p {
            Pipe::App(Fun::Builtin(b), _) if b.sig.is_number() => self.expr(p),
            Pipe::App(Fun::Builtin(b), args) => self.app(b, args),
            Pipe::Bind(Slot::Local(r, Holds::List), p) => {
                self.walk(p);
                self.bound(r);
                if binds(p) {
                    self.idle_assign.push(show(p));
                }
            }
            Pipe::Var(Slot::Local(r, Holds::List)) => self.read(r),
            Pipe::Var(Slot::Local(r, Holds::Fn(_))) => self.read_as(r, FUNCTION),
            Pipe::Bind(Slot::Local(r, Holds::Fn(t)), p) => {
                if t.is_step() { self.walk(p) } else { self.expr(p) }
                self.bound_as(r, FUNCTION);
            }
            Pipe::Bind(Slot::Local(r, h @ (Holds::Num | Holds::Text)), e) => {
                self.expr(e);
                self.bound_as(r, if *h == Holds::Num { NUMBER } else { TEXT });
            }
            Pipe::Bind(Slot::Local(r, Holds::Tuple(_)), e) => {
                self.walk(e);
                self.bound_as(r, TUPLE);
            }
            Pipe::Bind(_, v) => self.expr(v),
            Pipe::Var(Slot::Local(r, Holds::Tuple(_))) if r != super::ast::INPUT => self.read_as(r, TUPLE),
            Pipe::Tuple(ps) => self.positions(ps),
            Pipe::Index(t, _) => self.walk(t),
            Pipe::Unpack(slots, e) => {
                self.walk(e);
                for x in slots.iter() {
                    match x {
                        Slot::Local(r, Holds::List) => self.bound(r),
                        Slot::Local(r, Holds::Num) => self.bound_as(r, NUMBER),
                        Slot::Local(r, Holds::Text) => self.bound_as(r, TEXT),
                        Slot::Local(r, Holds::Fn(_)) => self.bound_as(r, FUNCTION),
                        Slot::Local(r, Holds::Tuple(_)) => self.bound_as(r, TUPLE),
                        x => unreachable!("{x:?} is not a local variable"),
                    }
                }
            }
            Pipe::Seq(ps) => self.seq(ps),
            // An `@inline` body is checked as written out where it is called.
            Pipe::App(Fun::Def(c), args) if c.def.inline => {
                for (a, p) in args.iter().zip(&c.def.params) {
                    match (a, &p.ty) {
                        (a, t) if t.is_expr() => self.arg(|u| u.expr(a)),
                        (Pipe::Var(Slot::Local(r, Holds::List)), t) if t.is_list() => self.read(r),
                        _ => {}
                    }
                }
                match c.def.timed() {
                    true => self.arg(|u| u.walk(&expand(c, args))),
                    false => self.walk(&expand(c, args)),
                }
            }
            // A pipeline argument runs with the caller's list variables, at any point of the call
            // and any number of times.
            Pipe::App(Fun::Def(c), args) => {
                self.call_args(c, args);
            }
            Pipe::Var(Slot::Param(..)) => {}
            Pipe::Apply(a) => match &a.head {
                super::ast::Head::Value(f, args) if args.is_empty() => self.walk(f),
                _ => self.expr(p),
            },
            e => self.expr(e),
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
        // A value is dropped where a step that does not use its input follows a step that
        // gives one and nothing read it since.
        let mut unread = false;
        for p in ps {
            match super::eval::step_kind(p) {
                super::eval::StepKind::Nothing => unread &= !uses_input(p),
                _ => {
                    if unread && !uses_input(p) {
                        let s = show(p);
                        if !s.contains('#') {
                            self.dropping.push(s);
                        }
                    }
                    unread = true;
                }
            }
        }
        ps.iter().for_each(|p| self.walk(p));
        // The list arguments of the `@inline` calls written out are read there.
        for (c, args) in written.iter().filter_map(|p| p.call()).filter(|(c, _)| c.def.inline) {
            for (a, p) in args.iter().zip(&c.def.params) {
                if let (Pipe::Var(Slot::Local(r, Holds::List)), true) = (a, p.ty.is_list()) {
                    self.seen(r);
                }
            }
        }
        if let Some(a) = ps.last().filter(|p| binds(p)) {
            self.idle_assign.push(show(a));
        }
    }

    /// `f` on an argument of a call: what it binds counts in it only, since the call may not
    /// run it, or run it after the others.
    fn arg(&mut self, f: impl FnOnce(&mut Self)) {
        let n = self.saved.len();
        f(self);
        self.saved.truncate(n);
    }

    fn app(&mut self, b: &super::builtins::Builtin, args: &[Pipe]) {
        match b.name {
            "show" | "parse" | "union" => args.iter().for_each(|a| self.arg(|u| u.walk(a))),
            "first" => {
                self.arg(|u| u.walk(&args[0]));
                args[1..].iter().for_each(|p| self.maybe(p));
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
            "filter" | "assert" => self.arg(|u| u.expr(&args[0])),
            "print" => args.iter().for_each(|a| match a {
                Pipe::Var(Slot::Local(r, Holds::List)) => self.read(r),
                Pipe::Name(_) | Pipe::Text(_) => {}
                f if f.is_function_value() => {}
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
            match (b.sig.param(i), a) {
                (p, _) if p.ty.is_step() => self.repeated(a),
                (p, Pipe::Name(r)) if p.ty.is_list() => self.read(r),
                _ => {}
            }
        }
    }

    fn call_args(&mut self, c: &Call, args: &[Pipe]) {
        use super::types::Ty;
        for (a, p) in args.iter().zip(&c.def.params) {
            match (&p.ty, a) {
                (t, e) if t.is_expr() => self.arg(|u| u.expr(e)),
                (Ty::List(_), Pipe::Var(Slot::Local(r, _))) => self.read(r),
                (Ty::List(_), _) => {}
                (_, p) => self.repeated(p),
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

    /// What `r` is, for messages: a list variable unless bound or read as another kind.
    pub(crate) fn kind(&self, r: &str) -> &'static str {
        self.kinds.iter().find(|(n, _)| n == r).map_or(LIST, |(_, k)| k)
    }

    fn read(&mut self, r: &str) {
        self.seen(r);
        if self.unsaved.is_none() && !self.saved.iter().any(|s| s == r) {
            self.unsaved = Some(r.to_string());
        }
    }

    fn expr(&mut self, e: &Pipe) {
        match e {
            Pipe::App(Fun::Builtin(b), args) => {
                let args = match b.input_at(args) {
                    Some(k) => {
                        self.arg(|u| u.walk(&args[k]));
                        &args[..k]
                    }
                    None => &args[..],
                };
                for (i, a) in args.iter().enumerate() {
                    match a {
                        _ if b.sig.param(i).ty.is_step() => self.repeated(a),
                        Pipe::Name(r) => self.read(r),
                        a => self.arg(|u| u.expr(a)),
                    }
                }
            }
            Pipe::App(Fun::Op(..), args) => args.iter().for_each(|a| self.arg(|u| u.expr(a))),
            Pipe::Seq(ps) => {
                let (e, steps) = ps.split_last().expect("a sequence that gives a number has a last step");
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
            Pipe::Var(Slot::Local(r, Holds::Num)) => self.read_as(r, NUMBER),
            Pipe::Var(Slot::Local(r, Holds::Text)) => self.read_as(r, TEXT),
            Pipe::Var(Slot::Local(r, Holds::Tuple(_))) if r != super::ast::INPUT => self.read_as(r, TUPLE),
            Pipe::Tuple(ps) => self.positions(ps),
            Pipe::Index(t, _) => self.walk(t),
            _ => {}
        }
    }
}

/// The stages `p` stands for in a sequence, for `Uses`: those of an `@inline` body written
/// out, after a `filter` of each numeric argument (read at the call, a step there).
fn flat_stages(p: &Pipe) -> Vec<Pipe> {
    match p {
        Pipe::App(Fun::Def(c), args) if c.def.inline && !c.def.timed() => {
            let num = args.iter().zip(&c.def.params).filter(|(_, p)| p.ty.is_expr());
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
    let list = |p: &Pipe| matches!(p, Pipe::Var(Slot::Local(_, Holds::List)));
    match e {
        Pipe::Var(Slot::Global(j)) => *j == i,
        Pipe::App(Fun::Builtin(b), cs) => match b.input_at(cs) {
            Some(k) => !list(&cs[k]) && (!cs[k].picks() || reads_var(&cs[k], i)) || cs[..k].iter().any(|c| reads_var(c, i)),
            None => cs.iter().any(|c| reads_var(c, i)),
        },
        Pipe::App(Fun::Op(..), cs) => cs.iter().any(|c| reads_var(c, i)),
        Pipe::Seq(ps) => !matches!(&ps[..ps.len() - 1], [p] if list(p)) || reads_var(&ps[ps.len() - 1], i),
        Pipe::App(Fun::Def(c), args) => {
            let num = args.iter().zip(&c.def.params).filter(|(_, p)| p.ty.is_expr());
            c.def.steps || args.get(c.def.params.len()).is_some_and(|p| !list(p)) || num.into_iter().any(|(e, _)| reads_var(e, i))
        }
        _ => false,
    }
}

/// Whether the step `p` reads the value it is given.
fn uses_input(p: &Pipe) -> bool {
    match p {
        Pipe::Num(_) | Pipe::Text(_) | Pipe::Name(_) | Pipe::FnValue(_) => false,
        Pipe::Var(Slot::Local(n, Holds::Tuple(_))) => n == super::ast::INPUT,
        Pipe::Var(Slot::Global(_) | Slot::Local(_, Holds::Num | Holds::List)) => false,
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
        Pipe::App(Fun::Builtin(b), args) => match b.input_at(args) {
            Some(k) => uses_input(&args[k]),
            None => b.sig.input.is_some() && (!b.sig.from_text() || args.is_empty()),
        },
        Pipe::App(Fun::Def(c), args) => match args.get(c.def.params.len()) {
            Some(q) => uses_input(q),
            None if args.len() < c.def.params.len() => true,
            None => c.def.step() || c.def.implicit().is_some() || args.iter().zip(&c.def.params).any(|(a, q)| q.ty == super::types::Ty::Num && uses_input(a)),
        },
        _ => true,
    }
}
