//! The checks of the pipelines a run may use (`Compiled::check_uses`): local variables read before
//! they are bound; and what a pipeline uses, which the warnings read too.

use super::ast::{Elide, Fun, Holds, Pipe, Slot, show};
use super::defs::{Call, expand};
use super::program::Compiled;
use crate::interp::run::Gives;
use crate::sym::{Name, Sym};
use crate::interp::vars::var;

impl Compiled {
    /// Rejects pipelines that cannot run, given what each function's body uses (`uses`): a
    /// read of a local variable that is not bound on every way there. Gives the types the
    /// check of the top-level steps records.
    pub(crate) fn check_uses(&self, all: &[(String, Uses)]) -> Result<super::infer::Recorded, String> {
        let tops = self.seqs.len() + 1;
        lost_assignments(all)?;
        self.check_top(&all[..tops], 0)?;
        let recorded = super::select::scope(self.defs.iter(), || self.check_flow())?;
        unsaved_in_defs(&all[tops..])?;
        Ok(recorded)
    }

    /// The top-level steps of the program from `from` on, whose uses are `tops`, by sequence: a
    /// local variable read before a step binds it, and a variable read by a step that runs
    /// before the variable's definition, or by that definition.
    fn check_top(&self, tops: &[(String, Uses)], from: usize) -> Result<(), String> {
        let run: Vec<&crate::interp::run::Top> = self.program.iter().filter(|t| t.run).collect();
        let defined_at = |i: usize| run.iter().position(|t| matches!(*t.pipe, Pipe::Bind(Slot::Global(j), _, _) if t.defines && j == i));
        let first = self.program[..from].iter().filter(|t| t.run).count();
        for (k, t) in run.iter().enumerate().skip(first) {
            let (mut read, mut bound, mut seen) = (Vec::new(), Vec::new(), Seen::default());
            match &*t.pipe {
                Pipe::Bind(Slot::Global(_), e, _) if t.defines => globals_read(e, &self.defs, &mut read, &mut bound, &mut seen),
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
        for (name, top) in tops {
            if let Some(r) = &top.unsaved {
                let who = if name.is_empty() { "the program" } else { name };
                return Err(format!("{who} reads {} {r} where it may be unbound: {}", top.kind(*r), bind_before(top, *r)));
            }
        }
        Ok(())
    }

    /// What the top-level steps use, by sequence (`Top::seq`), each named as `seq_name` gives:
    /// the value of the steps before is dropped where it is in any sequence.
    fn top_uses(&self) -> Vec<(String, Uses)> {
        self.top_uses_from(0, None)
    }

    /// `top_uses` of the steps from `from` on; in a session (`top`, the program's own statements
    /// before), each of them runs, after the local variables those bound.
    fn top_uses_from(&self, from: usize, top: Option<&super::elab::TopNames>) -> Vec<(String, Uses)> {
        let mut all: Vec<(Uses, bool)> = (0..=self.seqs.len()).map(|_| (Uses::default(), false)).collect();
        for (n, is_fn) in top.map(super::elab::TopNames::names).unwrap_or_default() {
            let uses = &mut all[0].0;
            uses.saved.push(n.into());
            uses.bound.push(n.into());
            if is_fn {
                uses.kinds.entry(n.into()).or_insert(FUNCTION);
            }
        }
        let mut last: Vec<Option<&Pipe>> = vec![None; all.len()];
        let mut prev = Previous::default();
        for t in &self.program[from..] {
            let (uses, unread) = &mut all[t.seq];
            if uses.unsaved.is_some() {
                continue;
            }
            let run = t.run || top.is_some();
            if run && (t.gives == Gives::Fn || prev.kind(&t.pipe) != crate::interp::eval::StepKind::Nothing) {
                last[t.seq] = Some(&t.pipe);
            }
            if run {
                match t.gives {
                    Gives::Fn => *unread = true,
                    _ if t.pipe.call().is_some_and(|(c, _)| c.def.inline) => {
                        dropped_whole(&t.pipe, None, unread, &mut uses.dropping, &mut prev);
                        flat_stages(&t.pipe).iter().for_each(|(p, read)| dropped(p, None, *read, unread, &mut uses.dropping, &mut prev));
                    }
                    _ => dropped(&t.pipe, None, false, unread, &mut uses.dropping, &mut prev),
                }
            }
            uses.walk(&t.pipe);
        }
        let mut out: Vec<(String, Uses)> = Vec::new();
        for (seq, (mut uses, unread)) in all.into_iter().enumerate() {
            if seq > 0 && unread {
                uses.idle_value = last[seq].map(show);
            }
            out.push((self.seq_name(seq), uses));
        }
        out
    }

    /// The name of the sequence `seq` in messages: empty for the program's own, else
    /// `module NAME`.
    pub(crate) fn seq_name(&self, seq: usize) -> String {
        match seq {
            0 => String::new(),
            s => format!("module {}", self.seqs[s - 1]),
        }
    }

    /// What each step gives against what the next takes (`flow`) in the program's own top-level
    /// steps; each module's are checked where it is read (`check_module`), each function's body
    /// where it is defined.
    fn check_flow(&self) -> Result<super::infer::Recorded, String> {
        use crate::types::Ty;
        let cx = &mut super::infer::Infer::none();
        cx.record = true;
        let (mut t, mut before, mut started) = (Ty::Nothing, None, false);
        for top in self.program.iter().filter(|t| t.seq == 0) {
            let at_start = matches!(cx.resolve(&t), Ty::Nothing);
            if top.gives != Gives::Fn {
                t = super::flow::step(cx, &top.pipe, &t).map_err(|e| super::flow::fn_given(cx, before, e))?;
            }
            if crate::interp::eval::step_kind(&top.pipe) != crate::interp::eval::StepKind::Nothing {
                (before, started) = (Some(&*top.pipe), at_start);
            }
        }
        let value = match self.program.iter().rfind(|t| t.run && t.seq == 0).map(|t| (&*t.pipe, t.gives)) {
            Some((p @ Pipe::Var(Slot::Local(_, Holds::Fn(f, _))), Gives::Fn)) => Some((p, f.clone())),
            _ => before.map(|p| (p, t)),
        };
        if let Some((stage, t)) = value {
            cx.finish()?;
            let start = started.then(|| super::flow::no_output_note(cx));
            let who = format!("the program writes its value {}{}", show(stage), super::flow::unfed(cx, stage, &t, start.as_deref()));
            cx.checked.push((self.value_ty.clone(), t.clone()));
            let show = crate::types::traits::core_for(crate::types::traits::Core::Show, &who)?;
            cx.want(super::infer::Need::Trait(show), vec![t], self.shows.clone(), super::infer::Who::Text(who.into()));
        }
        cx.finish()?;
        let top = crate::types::traits::Owner { what: String::new(), wheres: Default::default(), obs: cx.top_needs(), before: None };
        let recorded = cx.write_checked();
        crate::types::traits::solve(&[top], &[])?;
        Ok(recorded)
    }

    /// The flow of the top-level steps of the module read as the sequence `seq`, checked once as
    /// it is read, with the junctions that apply in it (`select::scope`).
    pub(crate) fn check_module(&mut self, seq: usize, defs: &super::defs::Defs) -> Result<(), String> {
        use crate::types::Ty;
        let recorded = super::select::scope(defs.roles(), || {
            let cx = &mut super::infer::Infer::none();
            cx.record = true;
            cx.module = Some(self.seqs[seq - 1]);
            let (mut t, mut before) = (Ty::Nothing, None);
            for top in self.program.iter().filter(|t| t.seq == seq) {
                if top.gives != Gives::Fn {
                    t = super::flow::step(cx, &top.pipe, &t).map_err(|e| super::flow::fn_given(cx, before, e))?;
                }
                if crate::interp::eval::step_kind(&top.pipe) != crate::interp::eval::StepKind::Nothing {
                    before = Some(&top.pipe);
                }
            }
            cx.finish()?;
            let top = crate::types::traits::Owner { what: String::new(), wheres: Default::default(), obs: cx.top_needs(), before: None };
            let recorded = cx.write_checked();
            crate::types::traits::solve(&[top], &[])?;
            Ok::<_, String>(recorded)
        })?;
        self.program.iter_mut().filter(|t| t.seq == seq).for_each(|t| t.recorded = recorded.clone());
        Ok(())
    }

    /// The check of the top-level steps from `from` on and of the functions at `changed` in
    /// `defs`, which a session read last: the program's own steps continue the statements
    /// before, whose local variables and value `top` gives; where `write`, the value they give
    /// last is written by its type's `show`. Its warnings are those of
    /// `Program::finish` but for variables defined and never read and steps that drop the value
    /// of the program's own steps before.
    pub(crate) fn check_new(&self, from: usize, changed: &[usize], top: &super::elab::TopNames, write: bool) -> Result<Checked, String> {
        let tops = self.seqs.len() + 1;
        let mut all = self.top_uses_from(from, Some(top));
        all[0].1.dropping.clear();
        let defs = changed.iter().map(|&k| &self.defs[k]).filter(|d| !d.has_names() && !d.inline);
        all.extend(defs.map(|d| (d.name.to_string(), body_uses(&d.body, d.bound()))));
        lost_assignments(&all)?;
        self.check_top(&all[..tops], from)?;
        unsaved_in_defs(&all[tops..])?;
        let (value, shows, recorded) = super::select::scope(self.defs.iter(), || self.check_flow_from(from, top, write))?;
        let warnings = self.warnings_new(&all[..tops], &all[tops..]);
        Ok(Checked { warnings, value, shows, recorded })
    }

    /// The flow of the top-level steps from `from` on (`check_new`): the type of the value the
    /// program's own steps among them give last, and the cell of its dictionary of `show`,
    /// where `write` and that value is no function and holds none.
    fn check_flow_from(&self, from: usize, top: &super::elab::TopNames, write: bool) -> Result<(Option<crate::types::Ty>, super::ast::Cell, super::infer::Recorded), String> {
        use crate::types::Ty;
        let cx = &mut super::infer::Infer::none();
        cx.record = true;
        for (n, t) in &top.types {
            let t = super::flow::fresh_vars(cx, t);
            cx.bind_local(*n, t);
        }
        let mut ty = top.previous.as_ref().map_or(Ty::Nothing, |t| super::flow::fresh_vars(cx, t));
        let mut before = None;
        let mut last = None;
        for t in self.program[from..].iter().filter(|t| t.seq == 0) {
            if t.gives != Gives::Fn {
                ty = super::flow::step(cx, &t.pipe, &ty).map_err(|e| super::flow::fn_given(cx, before, e))?;
            }
            if t.gives == Gives::Fn || crate::interp::eval::step_kind(&t.pipe) != crate::interp::eval::StepKind::Nothing {
                before = Some(&t.pipe);
                last = Some(t);
            }
        }
        let value = match last.map(|t| (&*t.pipe, t.gives)) {
            Some((Pipe::Var(Slot::Local(_, Holds::Fn(f, _))), Gives::Fn)) => Some(f.clone()),
            Some(_) => Some(ty),
            None => None,
        };
        cx.finish()?;
        let value = value.map(|t| cx.zonk(&t));
        let shows = super::ast::Cell::new();
        if let Some(t) = value.as_ref().filter(|t| write && !holds_fn(t)) {
            let who = "the session writes its value";
            let show = crate::types::traits::core_for(crate::types::traits::Core::Show, who)?;
            cx.want(super::infer::Need::Trait(show), vec![t.clone()], shows.clone(), super::infer::Who::Text(who.into()));
            cx.finish()?;
        }
        let top = crate::types::traits::Owner { what: String::new(), wheres: Default::default(), obs: cx.top_needs(), before: None };
        let recorded = cx.write_checked();
        crate::types::traits::solve(&[top], &[])?;
        Ok((value, shows, recorded))
    }

    /// What the top-level steps use, named by the empty name, then each function's body by
    /// name, with what it uses.
    pub(crate) fn uses(&self) -> Vec<(String, Uses)> {
        let roots: Vec<(Sym, &Pipe, Vec<Sym>)> = self.defs.iter().filter(|d| !d.has_names() && !d.inline).map(|d| (d.name, &*d.body, d.bound())).collect();
        let mut called = Vec::new();
        let walked = Default::default();
        roots.iter().for_each(|(_, p, _)| instances(p, &mut called, &walked));
        let mut out: Vec<(String, Uses)> = self.top_uses().into_iter().chain(roots.iter().map(|(name, p, bound)| (name.to_string(), body_uses(p, bound.clone())))).collect();
        out.extend(called.iter().map(|(name, _, body, bound)| (name.to_string(), body_uses(body, bound.clone()))));
        out
    }
}

/// What the body `p` of a function whose parameters are `bound` uses.
fn body_uses(p: &Pipe, bound: Vec<Sym>) -> Uses {
    let mut uses = Uses::default();
    let bound = bound.into_iter().map(Name::from);
    uses.saved.extend(bound.clone());
    uses.bound.extend(bound.clone());
    uses.reads.extend(bound);
    uses.walk(p);
    if binds(p) {
        uses.idle_assign.push(bound_name(p));
    }
    uses
}

/// A function variable of `all` bound to a closure that assigns a variable of the run where it
/// is bound, which the assignment would not reach.
fn lost_assignments(all: &[(String, Uses)]) -> Result<(), String> {
    for (name, uses) in all {
        if let Some((f, r)) = uses.lost_assignment() {
            let who = if name.is_empty() { "the program" } else { name };
            return Err(format!("{who} binds {f} to a function value that assigns {r}, a variable of the run where {f} is bound: {f} holds a copy of the variables it reads, so the assignment would not reach {r}; pass the pipeline as an argument instead"));
        }
    }
    Ok(())
}

/// A local variable a function's body of `defs` reads where it may be unbound.
fn unsaved_in_defs(defs: &[(String, Uses)]) -> Result<(), String> {
    for (name, uses) in defs {
        if let Some(r) = &uses.unsaved {
            return Err(format!("{name} reads {} {r} where it may be unbound: {}", uses.kind(*r), bind_before(uses, *r)));
        }
    }
    Ok(())
}

/// What the check of the items a session read last gives (`Compiled::check_new`): its warnings,
/// the type of the value they give (none where they give none), the cell of the dictionary
/// of `show` that writes it and the types recorded on the steps.
pub(crate) struct Checked {
    pub(crate) warnings: Vec<String>,
    pub(crate) value: Option<crate::types::Ty>,
    pub(crate) shows: super::ast::Cell,
    pub(crate) recorded: super::infer::Recorded,
}

/// Whether a value of type `t` is or holds a function value, which has no `show`.
pub(crate) fn holds_fn(t: &crate::types::Ty) -> bool {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| holds_fn(t));
    }
    use crate::types::Ty;
    match t {
        Ty::Fn(..) | Ty::Returned(_) => true,
        Ty::Foreign(_, ts) | Ty::Tuple(ts) => ts.iter().any(holds_fn),
        Ty::Sum(s) | Ty::Rec(s) => s.tags.iter().any(|(_, t)| t.as_ref().is_some_and(holds_fn)),
        Ty::Var(_) | Ty::Nothing | Ty::RecVar(_) => false,
    }
}

/// A call of a function with name parameters (`instances`).
type Instance = (Sym, Vec<Name>, std::sync::Arc<Pipe>, Vec<Sym>);

/// The calls in `p` of functions with name parameters, and those in the bodies they run, each
/// once per function and name arguments: the function's name, the name arguments, the body.
fn instances(p: &Pipe, out: &mut Vec<Instance>, walked: &super::ast::Walked) {
    p.each(walked, &mut |q| instances(q, out, walked));
    if let Some((c, _)) = p.call()
        && c.def.inline
    {
        instances(&c.body, out, walked);
    } else if let Pipe::App(super::ast::Fun::Def(c), args) = p
        && c.def.has_names()
    {
        let names: Vec<Name> = args.iter().filter_map(|a| if let Pipe::Name(n) = a { Some(*n) } else { None }).collect();
        if !out.iter().any(|(n, ns, ..)| *n == c.def.name && *ns == names) {
            out.push((c.def.name, names, c.body.clone(), c.def.bound()));
            instances(&c.body, out, walked);
        }
    }
}

/// The global variables `p` reads into `read` and binds into `bound`, also in the bodies of the
/// functions it calls (`seen`, each once, and each shared node once: `Pipe::shared`).
fn globals_read(p: &Pipe, defs: &[std::sync::Arc<super::defs::Def>], read: &mut Vec<usize>, bound: &mut Vec<usize>, seen: &mut Seen) {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| globals_read(p, defs, read, bound, seen));
    }
    if p.shared().is_some_and(|k| !seen.shared.insert(k)) {
        return;
    }
    let all = |ps: &[Pipe], read: &mut Vec<usize>, bound: &mut Vec<usize>, seen: &mut Seen| ps.iter().for_each(|q| globals_read(q, defs, read, bound, seen));
    match p {
        Pipe::Var(Slot::Global(i)) => read.push(*i),
        Pipe::Bind(x, q, _) => {
            globals_read(q, defs, read, bound, seen);
            if let Slot::Global(i) = x {
                bound.push(*i);
            }
        }
        Pipe::App(f, ps) => {
            all(ps, read, bound, seen);
            if let Fun::Def(c) = f
                && seen.names.insert(c.def.name)
            {
                let d = c.latest_def(defs);
                let body = if std::sync::Arc::ptr_eq(d, &c.def) { c.body.clone() } else { d.body.clone() };
                globals_read(&body, defs, read, bound, seen);
            }
        }
        Pipe::Seq(ps) => all(ps, read, bound, seen),
        Pipe::Unpack(_, q) => globals_read(q, defs, read, bound, seen),
        Pipe::FnValue(q) => globals_read(q, defs, read, bound, seen),
        Pipe::Tuple(ps, _) => ps.iter().for_each(|(q, _)| globals_read(q, defs, read, bound, seen)),
        Pipe::Apply(a) => match &a.head {
            super::ast::Head::Call { call, .. } => globals_read(call, defs, read, bound, seen),
            super::ast::Head::Value(f, args) => {
                globals_read(f, defs, read, bound, seen);
                args.iter().for_each(|(q, _)| globals_read(q, defs, read, bound, seen));
            }
        },
        Pipe::Choice(c) => c.readings.iter().flatten().for_each(|q| globals_read(q, defs, read, bound, seen)),
        Pipe::Lit(_) | Pipe::Name(_) | Pipe::Var(_) => {}
    }
}

/// The functions and the shared nodes `globals_read` walked.
#[derive(Default)]
struct Seen {
    names: rustc_hash::FxHashSet<Sym>,
    shared: rustc_hash::FxHashSet<usize>,
}

/// How to bind `r` before its read: outside the arguments of calls, which may not run.
fn bind_before(uses: &Uses, r: Name) -> String {
    let how = if uses.kind(r) == FUNCTION { format!("{r}:TYPE = ...") } else { format!("{r} = ...") };
    format!("bind it ({how}) before the read, not in an argument of a call")
}

/// Whether `p` only binds a global: an assignment.
fn binds(p: &Pipe) -> bool {
    matches!(p, Pipe::Bind(Slot::Global(_), _, _))
}

/// The global variable the assignment `p` binds, as the program writes it.
fn bound_name(p: &Pipe) -> String {
    match p {
        Pipe::Bind(Slot::Global(i), _, _) => crate::interp::vars::var(*i).shown(),
        p => show(p),
    }
}

/// What a pipeline uses, for `Compiled::check_uses` and `Compiled::warnings_of`.
#[derive(Default)]
pub(crate) struct Uses {
    /// The local variables bound by now on every way here: by a step before in the sequence
    /// or in one enclosing it, not in an argument of a call; each pipeline has its own.
    pub(crate) saved: crate::hash::ListSet<Name>,
    /// Every local variable bound, in order, also in arguments.
    pub(crate) bound: Vec<Name>,
    /// The first local variable read where it may be unbound.
    pub(crate) unsaved: Option<Name>,
    /// Every local variable read.
    pub(crate) reads: Vec<Name>,
    /// Where in `reads` each variable that `seen` records was read last.
    last_read: crate::hash::FastMap<Name, usize>,
    /// The global variables assigned as the last step of their sequence, a binding nothing reads.
    pub(crate) idle_assign: Vec<String>,
    /// The variables assigned twice in a sequence with no read or other step between.
    pub(crate) reassigned: Vec<String>,
    /// The local variables bound and not read since on every path that reaches this point,
    /// from bindings at the same level of `if`s and other parts that may not run.
    pub(crate) pending: rustc_hash::FxHashSet<Name>,
    /// The local variables bound again where they are `pending`: the earlier value is never
    /// read.
    pub(crate) dead: Vec<Name>,
    /// The steps that do not read the previous step's output after a step that gives a value, which
    /// is dropped.
    pub(crate) dropping: Vec<Dropped>,
    /// The sequences whose steps `dropping` finds by address (`Elide::key`), kept so that no
    /// other node takes one.
    kept: Vec<Pipe>,
    /// The local variables bound or read as function values; the others are value variables.
    pub(crate) kinds: crate::hash::FastMap<Name, &'static str>,
    /// Each function variable bound to a closure, with the positions in `bound` of the bindings
    /// in its body; inner ones first.
    pub(crate) closures: Vec<(Name, std::ops::Range<usize>)>,
    /// The `case`s whose `_` takes no tag.
    pub(crate) idle_cases: Vec<String>,
    /// The step whose value ends a module's statements, where nothing reads it.
    pub(crate) idle_value: Option<String>,
    previous: Previous,
}

/// A step that drops the value of the step before, and the key a warning of a step it is in
/// finds it by (`Elide`).
pub(crate) struct Dropped {
    step: Pipe,
    key: Option<(usize, usize)>,
}

/// What `Uses::lost_assignment` sees of each place in order: the closure that opens there (and
/// `usize::MAX`) or closes (and `None`), or the binding there and its innermost closure; and the
/// closures open.
type Visit<'v> = dyn FnMut(Option<usize>, &[usize], Option<usize>) + 'v;

const VALUE: &str = "variable";
const FUNCTION: &str = "function variable";

impl Uses {
    /// The steps of `dropping` as warnings write them: one that has a warning of its own written
    /// `(...)` in a step it is in.
    pub(crate) fn dropped_steps(&self) -> Vec<String> {
        let mut e = Elide::default();
        self.dropping.iter().filter_map(|d| d.key).for_each(|k| e.insert(k));
        self.dropping.iter().map(|d| e.show(&d.step, Elide::key(&d.step))).collect()
    }

    fn walk(&mut self, p: &Pipe) {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.walk(p));
        }
        match p {
            Pipe::App(Fun::Builtin(b), args) => self.app(b, args),
            Pipe::Bind(Slot::Local(r, Holds::Value), p, _) => {
                self.walk(p);
                self.bound(*r);
                if binds(p) {
                    self.idle_assign.push(bound_name(p));
                }
            }
            Pipe::Var(Slot::Local(r, Holds::Value)) => self.read(*r),
            Pipe::Var(Slot::Local(r, Holds::Fn(..))) => self.read_as(*r, FUNCTION),
            Pipe::Bind(Slot::Local(r, Holds::Fn(t, _)), p, _) => {
                let start = self.bound.len();
                self.walk(p);
                if t.reads_given() && !super::ast::is_given(p) {
                    self.closures.push((*r, start..self.bound.len()));
                }
                self.bound_as(*r, FUNCTION);
            }
            Pipe::Bind(_, v, _) => self.walk(v),
            Pipe::Tuple(ps, _) => self.positions(ps),
            Pipe::Unpack(slots, e) => {
                self.walk(e);
                for x in slots.iter() {
                    match x {
                        Slot::Local(r, Holds::Value) => self.bound(*r),
                        Slot::Local(r, Holds::Fn(..)) => self.bound_as(*r, FUNCTION),
                        x => unreachable!("{x:?} is not a local variable"),
                    }
                }
            }
            Pipe::Seq(ps) => self.seq(ps, p),
            // An `@inline` body is checked as written out where it is called.
            Pipe::App(Fun::Def(c), args) if c.def.inline => {
                let once = c.def.last.is_none() && !c.def.step();
                for (a, p) in args.iter().zip(c.params().iter()) {
                    match &p.ty {
                        crate::types::Ty::Fn(..) => {}
                        _ if once => self.walk(a),
                        _ => self.arg(|u| u.walk(a)),
                    }
                }
                // A value parameter no argument is written for is bound to the step's value.
                let left = c.def.params.iter().skip(args.len()).filter(|p| !p.ty.is_step());
                self.saved.extend(left.map(|p| Name::from(p.name)));
                self.walk(&expand(c, args));
            }
            // A pipeline argument runs with the caller's local variables, at any point of the call
            // and any number of times.
            Pipe::App(Fun::Def(c), args) => {
                args.get(c.def.sig.params.len()).filter(|_| c.def.step()).iter().for_each(|p| self.arg(|u| u.walk(p)));
                self.call_args(c, args);
            }
            Pipe::Var(Slot::Param(..)) => {}
            Pipe::Apply(a) => self.apply(a),
            _ => {}
        }
    }

    /// A function value applied or left with parameters: the function and the arguments
    /// written, which run where it is applied.
    fn apply(&mut self, a: &super::ast::Apply) {
        match &a.head {
            super::ast::Head::Call { call, .. } => self.arg(|u| u.walk(call)),
            super::ast::Head::Value(f, args) => {
                self.walk(f);
                args.iter().for_each(|(q, _)| self.arg(|u| u.walk(q)));
            }
        }
    }

    /// The positions of a tuple: expressions, and the others as steps.
    fn positions(&mut self, ps: &[(Pipe, crate::types::Ty)]) {
        for (q, _) in ps {
            self.walk(q);
        }
    }

    /// The steps `ps` of a sequence.
    fn seq(&mut self, ps: &[Pipe], whole: &Pipe) {
        let written = ps;
        let mut flat: Vec<(Pipe, bool)> = Vec::new();
        let mut ends = Vec::with_capacity(ps.len());
        let mut keys: Vec<Option<(usize, usize)>> = Vec::with_capacity(ps.len());
        let ps: Vec<(&Pipe, bool)> = match ps.iter().any(|p| p.call().is_some_and(|(c, _)| c.def.inline)) {
            true => {
                for p in ps {
                    let stages = flat_stages(p);
                    match p {
                        // The stages of a body written out are nowhere in the text but their own
                        // sequences and calls.
                        Pipe::App(Fun::Def(c), _) if c.def.inline => keys.extend(stages.iter().map(|(q, _)| matches!(q, Pipe::App(..) | Pipe::Seq(_)).then(|| Elide::key(q)))),
                        p => keys.push(Some(Elide::key(p))),
                    }
                    flat.extend(stages);
                    ends.push(flat.len());
                }
                flat.iter().map(|(p, read)| (p, *read)).collect()
            }
            false => {
                ends.extend(1..=ps.len());
                keys.extend(ps.iter().map(|p| Some(Elide::key(p))));
                ps.iter().map(|p| (p, false)).collect()
            }
        };
        let mut pending: Vec<usize> = Vec::new();
        for (p, read) in &ps {
            match p {
                Pipe::Bind(Slot::Global(i), v, _) if !read => {
                    if reads_var(v, *i) {
                        pending.retain(|j| j != i);
                    }
                    self.assigned(&mut pending, *i);
                }
                _ => pending.clear(),
            }
        }
        let mut unread = false;
        let mut at = 0;
        let before = self.dropping.len();
        for (w, &end) in written.iter().zip(&ends) {
            dropped_whole(w, Some(Elide::key(w)), &mut unread, &mut self.dropping, &mut self.previous);
            ps[at..end].iter().zip(&keys[at..end]).for_each(|((p, read), k)| dropped(p, *k, *read, &mut unread, &mut self.dropping, &mut self.previous));
            at = end;
        }
        if self.dropping.len() > before {
            self.kept.push(whole.clone());
        }
        for (p, read) in &ps {
            match read {
                true => self.arg(|u| u.walk(p)),
                false => self.walk(p),
            }
        }
        // The value arguments of the `@inline` calls written out are read there.
        for (c, args) in written.iter().filter_map(|p| p.call()).filter(|(c, _)| c.def.inline) {
            for (a, p) in args.iter().zip(c.params().iter()) {
                if let (Pipe::Var(Slot::Local(r, Holds::Value)), false) = (a, matches!(p.ty, crate::types::Ty::Fn(..))) {
                    self.seen(*r);
                }
            }
        }
        if let Some((a, _)) = ps.last().filter(|(p, read)| !read && binds(p)) {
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

    /// A call of `b`, by its signature alone: a function argument may run any number of times
    /// or not at all, a value argument runs once.
    fn app(&mut self, b: &crate::host::builtins::BuiltinRef, args: &[Pipe]) {
        if let Some(c) = crate::types::sums::cases(b) {
            if c.idle && args.len() >= c.branches.len() {
                self.idle_cases.push(super::ast::show(&Pipe::App(Fun::Builtin(b.clone()), args.into())));
            }
            if let Some(x) = args.get(c.branches.len()) {
                self.arg(|u| u.walk(x));
            }
            let (before, n) = (std::mem::take(&mut self.pending), self.reads.len());
            args.iter().take(c.branches.len()).for_each(|a| self.arg(|u| u.walk(a)));
            self.pending = self.unread_since(before, n);
            return;
        }
        if let Some(k) = super::flow::written_last_at(b, args) {
            self.arg(|u| u.walk(&args[k]));
            return self.app(b, &args[..k]);
        }
        for (i, a) in args.iter().enumerate() {
            match b.sig.param(i) {
                Some(p) if p.ty.is_step() => self.maybe(a),
                _ => self.arg(|u| u.walk(a)),
            }
        }
    }

    fn call_args(&mut self, c: &Call, args: &[Pipe]) {
        use crate::types::Ty;
        // An `@inline` call without a last parameter binds each value argument once, in order.
        let once = c.def.inline && c.def.last.is_none() && !c.def.step();
        for (a, p) in args.iter().zip(c.params().iter()) {
            match &p.ty {
                Ty::Fn(..) => self.maybe(a),
                _ if once => self.walk(a),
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

    /// A function argument `p`, which may run any number of times or not at all: a binding in
    /// `p` does not make an earlier one dead (`t = id |> (if c (t = id) id)` keeps a default),
    /// nor is it pending after the call.
    fn maybe(&mut self, p: &Pipe) {
        let (before, n) = (std::mem::take(&mut self.pending), self.reads.len());
        self.arg(|u| u.walk(p));
        self.pending = self.unread_since(before, n);
    }

    /// `pending` without the variables read since `reads` held `n`.
    fn unread_since(&self, mut pending: rustc_hash::FxHashSet<Name>, n: usize) -> rustc_hash::FxHashSet<Name> {
        match pending.len() < self.reads.len() - n {
            true => pending.retain(|r| self.last_read.get(r).is_none_or(|&at| at < n)),
            false => self.reads[n..].iter().for_each(|r| {
                pending.remove(r);
            }),
        }
        pending
    }

    fn bound(&mut self, r: Name) {
        self.saved.push(r);
        self.bound.push(r);
        if !self.pending.insert(r) {
            self.dead.push(r);
        }
    }

    fn seen(&mut self, r: Name) {
        self.last_read.insert(r, self.reads.len());
        self.reads.push(r);
        self.pending.remove(&r);
    }

    fn bound_as(&mut self, r: Name, kind: &'static str) {
        self.kinds.entry(r).or_insert(kind);
        self.bound(r);
    }

    fn read_as(&mut self, r: Name, kind: &'static str) {
        self.kinds.entry(r).or_insert(kind);
        self.read(r);
    }

    /// A function variable whose closure assigns a variable that the run it is bound in binds
    /// too, and that variable: the closure holds a copy, so the assignment is lost.
    /// A binding at `j` inside a closure counts for the closures around it below the outermost
    /// run, of those around it, whose own bindings (not those of its closures) bind that name too.
    fn lost_assignment(&self) -> Option<(Name, Name)> {
        let n = self.bound.len();
        // The closures that bind something, outer ones first where they start at one place.
        let mut order: Vec<usize> = (0..self.closures.len()).filter(|&k| !self.closures[k].1.is_empty()).collect();
        order.sort_by_key(|&k| (self.closures[k].1.start, std::cmp::Reverse(self.closures[k].1.end)));
        // Each binding's innermost closure (`None` for the run itself), found by a sweep.
        let sweep = |each: &mut Visit| {
            let (mut open, mut next) = (Vec::new(), 0);
            for i in 0..=n {
                while open.last().is_some_and(|&k: &usize| self.closures[k].1.end <= i) {
                    let k = open.pop().expect("an open closure");
                    each(Some(k), &open, None);
                }
                if i == n {
                    break;
                }
                while next < order.len() && self.closures[order[next]].1.start == i {
                    open.push(order[next]);
                    each(Some(order[next]), &open, Some(usize::MAX));
                    next += 1;
                }
                each(open.last().copied(), &open, Some(i));
            }
        };
        // The names each run binds itself: the closures' and, last, the outermost run's.
        let top = self.closures.len();
        let mut own: Vec<rustc_hash::FxHashSet<Name>> = (0..=top).map(|_| Default::default()).collect();
        sweep(&mut |k, _, at| {
            if let Some(i) = at.filter(|&i| i != usize::MAX) {
                own[k.unwrap_or(top)].insert(self.bound[i]);
            }
        });
        // For each name, the depths of the runs around the binding swept that bind it themselves.
        let mut depths: crate::hash::FastMap<Name, Vec<usize>> = Default::default();
        for r in &own[top] {
            depths.entry(*r).or_default().push(0);
        }
        let mut first: Vec<Option<usize>> = vec![None; self.closures.len()];
        let mut skip: Vec<usize> = vec![0];
        sweep(&mut |k, open, at| match (k, at) {
            (Some(k), Some(usize::MAX)) => {
                skip.push(open.len());
                for r in &own[k] {
                    depths.entry(*r).or_default().push(open.len());
                }
            }
            (Some(k), None) => {
                skip.pop();
                for r in &own[k] {
                    depths.get_mut(r).expect("a name bound").pop();
                }
            }
            (_, Some(j)) => {
                let outermost = depths[&self.bound[j]][0];
                let find = |skip: &mut Vec<usize>, mut e: usize| {
                    let mut path = Vec::new();
                    while skip[e] != e {
                        path.push(e);
                        e = skip[e];
                    }
                    path.into_iter().for_each(|p| skip[p] = e);
                    e
                };
                let mut e = find(&mut skip, open.len());
                while e > outermost {
                    first[open[e - 1]] = Some(j);
                    skip[e] = e - 1;
                    e = find(&mut skip, e - 1);
                }
            }
            _ => {}
        });
        self.closures.iter().zip(&first).find_map(|((f, _), j)| j.map(|j| (*f, self.bound[j])))
    }

    /// What `r` is, for messages: a value variable unless bound or read as another kind.
    pub(crate) fn kind(&self, r: Name) -> &'static str {
        self.kinds.get(&r).copied().unwrap_or(VALUE)
    }

    /// `kind` of the variable written `r`.
    pub(crate) fn kind_text(&self, r: &str) -> &'static str {
        Sym::find(r).and_then(|s| self.kinds.get(&Name::from(s))).copied().unwrap_or(VALUE)
    }

    fn read(&mut self, r: Name) {
        self.seen(r);
        if self.unsaved.is_none() && !self.saved.has(&r) {
            self.unsaved = Some(r);
        }
    }
}

/// The step `p` of a sequence, after steps that leave a value no step read since where
/// `unread`: a step that does not read the previous step's output drops that value, which
/// `dropping` records. `read`: `p` is a value argument read where the call is, which reads the
/// previous step's output.
fn dropped(p: &Pipe, key: Option<(usize, usize)>, read: bool, unread: &mut bool, dropping: &mut Vec<Dropped>, prev: &mut Previous) {
    match prev.kind(p) {
        _ if read => *unread = true,
        crate::interp::eval::StepKind::Nothing => *unread = *unread && !prev.uses(p),
        _ => {
            if *unread && !prev.uses(p) && !prev.reads_fresh(p) {
                dropping.push(Dropped { step: p.clone(), key });
            }
            *unread = true;
        }
    }
}

/// The call `p` of an `@inline` function that binds its value arguments first, checked as a
/// whole, since the stages it stands for read only those bindings.
fn dropped_whole(p: &Pipe, key: Option<(usize, usize)>, unread: &mut bool, dropping: &mut Vec<Dropped>, prev: &mut Previous) {
    if *unread
        && p.call().is_some_and(|(c, args)| c.def.inline && c.def.last.is_none() && !c.def.step() && args.iter().zip(c.params().iter()).any(|(_, q)| !matches!(q.ty, crate::types::Ty::Fn(..))))
        && prev.kind(p) != crate::interp::eval::StepKind::Nothing
        && !prev.uses(p)
    {
        dropping.push(Dropped { step: p.clone(), key });
        *unread = false;
    }
}

/// The stages `p` stands for in a sequence, for `Uses`, each with whether it is a value
/// argument read at the call: those of an `@inline` body written out, after each value
/// argument: bound first, once and in order, by a call without a last parameter, else read at the
/// call.
fn flat_stages(p: &Pipe) -> Vec<(Pipe, bool)> {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| flat_stages(p));
    }
    match p {
        Pipe::App(Fun::Def(c), args) if c.def.inline => {
            let params = c.params();
            let once = c.def.last.is_none() && !c.def.step();
            let num = args.iter().zip(params.iter()).filter(|(_, p)| !matches!(p.ty, crate::types::Ty::Fn(..)));
            let values = num.map(|(e, p)| match once {
                true => (Pipe::Bind(Slot::Local(Name::new(p.name, crate::sym::Fresh::Once), Holds::Value), e.clone().into(), Default::default()), false),
                false => (e.clone(), true),
            });
            let left = c.def.params.iter().skip(args.len()).filter(|p| !p.ty.is_step());
            let given: super::ast::Placed<Pipe> = super::ast::given_value().into();
            let bind = |n: Sym| {
                Pipe::Bind(Slot::Local(n.into(), Holds::Value), given.clone(), Default::default())
            };
            let left = left.map(|p| (bind(p.name), false));
            let body = expand(c, args);
            let body = match &*body {
                Pipe::Seq(ps) if c.def.flat => ps.iter().flat_map(flat_stages).collect(),
                q => flat_stages(q),
            };
            values.chain(left).chain(body).collect()
        }
        _ => vec![(p.clone(), false)],
    }
}

/// Whether `e` reads the variable at `i`.
fn reads_var(e: &Pipe, i: usize) -> bool {
    if crate::interp::eval::stack_low() {
        return crate::interp::eval::on_new_stack(|| reads_var(e, i));
    }
    let list = |p: &Pipe| matches!(p, Pipe::Var(Slot::Local(_, Holds::Value)));
    match e {
        Pipe::Var(Slot::Global(j)) => *j == i,
        Pipe::App(Fun::Builtin(b), cs) => match b.last_at(cs) {
            Some(k) => !list(&cs[k]) && (!cs[k].picks() || reads_var(&cs[k], i)) || cs[..k].iter().any(|c| reads_var(c, i)),
            None => cs.iter().any(|c| reads_var(c, i)),
        },
        Pipe::Seq(ps) => !matches!(&ps[..ps.len() - 1], [p] if list(p)) || reads_var(&ps[ps.len() - 1], i),
        Pipe::App(Fun::Def(c), args) => {
            let params = c.params();
            let num = args.iter().zip(params.iter()).filter(|(_, p)| !matches!(p.ty, crate::types::Ty::Fn(..)));
            c.def.expr && super::defs::has_steps(&c.def.body) || args.get(c.def.params.len()).is_some_and(|p| !list(p)) || num.into_iter().any(|(e, _)| reads_var(e, i))
        }
        _ => false,
    }
}

/// Whether one of the arguments `args` beside a written last parameter, for `params`, reads the
/// previous step's output where it is evaluated: a value, not a function the call applies.
pub(crate) fn reads_beside(args: &[Pipe], params: &[crate::types::Param]) -> bool {
    Previous::default().beside(args, params)
}

/// What steps read and give, found once for each node of a pass in which no cell of a call
/// changes.
#[derive(Default)]
pub(crate) struct Previous {
    uses: super::ast::Facts<bool>,
    kinds: super::ast::Facts<crate::interp::eval::StepKind>,
    fresh: super::ast::Facts<bool>,
}

impl Previous {
    /// Whether `p` reads a local variable a rename made (`Name::is_fresh`), not inside the bodies
    /// of the `@inline` calls: `defs::any` of it, found once for each node.
    fn reads_fresh(&mut self, p: &Pipe) -> bool {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.reads_fresh(p));
        }
        if let Some(b) = self.fresh.get(p) {
            return b;
        }
        let b = match p {
            Pipe::Var(Slot::Local(n, _)) => n.is_fresh(),
            Pipe::App(_, args) => args.iter().any(|q| self.reads_fresh(q)),
            Pipe::Seq(ps) => ps.iter().any(|q| self.reads_fresh(q)),
            Pipe::Tuple(ps, _) => ps.iter().any(|(q, _)| self.reads_fresh(q)),
            Pipe::Bind(_, q, _) | Pipe::Unpack(_, q) => self.reads_fresh(q),
            Pipe::FnValue(q) => self.reads_fresh(q),
            Pipe::Apply(a) => match &a.head {
                super::ast::Head::Call { call, .. } => self.reads_fresh(call),
                super::ast::Head::Value(h, args) => self.reads_fresh(h) || args.iter().any(|(q, _)| self.reads_fresh(q)),
            },
            Pipe::Choice(c) => c.readings.iter().flatten().any(|q| self.reads_fresh(q)),
            Pipe::Lit(_) | Pipe::Name(_) | Pipe::Var(_) => false,
        };
        self.fresh.put(p, b);
        b
    }

    pub(crate) fn kind(&mut self, p: &Pipe) -> crate::interp::eval::StepKind {
        crate::interp::eval::step_kind_in(p, &mut self.kinds)
    }

    /// `reads_beside`.
    pub(crate) fn beside(&mut self, args: &[Pipe], params: &[crate::types::Param]) -> bool {
        args.iter().zip(params).any(|(a, p)| !matches!(p.ty, crate::types::Ty::Fn(..)) && self.uses(a))
    }

    /// Whether the step `p` reads the value it is given.
    pub(crate) fn uses(&mut self, p: &Pipe) -> bool {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.uses(p));
        }
        if let Some(b) = self.uses.get(p) {
            return b;
        }
        let b = match p {
            Pipe::Name(n) => n == super::ast::GIVEN,
            Pipe::Lit(_) | Pipe::FnValue(_) => false,
            Pipe::Var(Slot::Global(_) | Slot::Local(_, Holds::Value)) => false,
            Pipe::Tuple(ps, _) => ps.iter().any(|(q, t)| !t.is_function() && self.uses(q)),
            Pipe::Unpack(_, t) => self.uses(t),
            Pipe::Seq(ps) => {
                let mut b = false;
                for q in ps.iter() {
                    if self.uses(q) {
                        b = true;
                        break;
                    }
                    if self.kind(q) != crate::interp::eval::StepKind::Nothing {
                        break;
                    }
                }
                b
            }
            Pipe::Bind(Slot::Local(_, Holds::Fn(..)), e, _) => super::ast::is_given(e),
            Pipe::Bind(_, e, _) => self.uses(e),
            Pipe::App(Fun::Builtin(b), args) if b.sig.gives_nothing() => args.iter().any(|a| self.uses(a)),
            Pipe::App(Fun::Builtin(b), args) => match b.last_at(args) {
                Some(k) => self.uses(&args[k]) || self.beside(&args[..k], &b.sig.params),
                None => b.sig.last.is_some() || args.iter().any(|a| self.uses(a)),
            },
            Pipe::App(Fun::Def(c), args) if c.def.sig.last.as_ref().is_some_and(|i| !matches!(i.ty, crate::types::Ty::Fn(..))) && args.len() > c.def.sig.params.len() => {
                let k = c.def.sig.params.len();
                self.uses(&args[k]) || self.beside(&args[..k], &c.def.sig.params)
            }
            Pipe::App(Fun::Def(c), args) => match args.get(c.def.params.len()) {
                Some(q) => self.uses(q),
                None if args.len() < c.def.params.len() => true,
                None => c.def.step() || c.def.implicit().is_some() || args.iter().zip(c.params().iter()).any(|(a, q)| !matches!(q.ty, crate::types::Ty::Fn(..)) && self.uses(a)),
            },
            _ => true,
        };
        self.uses.put(p, b);
        b
    }
}

/// Whether evaluating `e` gives the same value wherever the variables have the same values,
/// and does nothing else: literals, reads of global variables, value variables and parameters
/// (a parameter's argument is judged at the call), tuples, operators, calls of `@pure`
/// built-ins and of functions whose bodies are pure, all on pure arguments. A late-bound
/// function is judged by its definition in `defs`.
#[cfg(test)]
pub(crate) fn pure(e: &Pipe, defs: &[std::sync::Arc<super::defs::Def>]) -> bool {
    Reuse::default().pure_in(e, defs, &mut Vec::new(), false)
}

/// `pure` for the body of a function that runs on its own, whose local variables are its own.
pub(crate) fn pure_body(e: &Pipe, defs: &[std::sync::Arc<super::defs::Def>]) -> bool {
    Reuse::default().pure_in(e, defs, &mut Vec::new(), true)
}

/// Whether `x` is a local renamed apart for the expression that binds it (a branch of a `case`,
/// a copy of an `@inline` body), which nothing outside that expression reads.
fn own_local(x: &Slot) -> bool {
    matches!(x, Slot::Local(n, _) if crate::types::sums::branch_local(*n))
}

/// Whether the value of the argument `e` of a call may be kept for later evaluations of the
/// call (`ir::Stmt::keep`): pure, reading neither the previous step's output nor any variable but
/// global ones.
#[cfg(test)]
pub(crate) fn reusable(e: &Pipe, defs: &[std::sync::Arc<super::defs::Def>]) -> bool {
    Reuse::default().reusable(e, defs)
}

/// `reusable` of the nodes asked so far, for a pass in which no cell of a call and no definition
/// changes.
#[derive(Default)]
pub(crate) struct Reuse {
    pub(crate) previous: Previous,
    /// `pure_in` by `run`: false wherever found, true where found with no definition assumed pure.
    pure: [super::ast::Facts<bool>; 2],
    /// The nodes `reads_run` found to read nothing of the run with nothing bound, by `params`,
    /// which they do with any variables bound.
    alone: [super::ast::Facts<()>; 2],
}

impl Reuse {
    pub(crate) fn reusable(&mut self, e: &Pipe, defs: &[std::sync::Arc<super::defs::Def>]) -> bool {
        !self.previous.uses(e) && !self.reads_run(e, false, &mut Vec::new()) && self.pure_in(e, defs, &mut Vec::new(), false)
    }

    fn pure_in(&mut self, e: &Pipe, defs: &[std::sync::Arc<super::defs::Def>], seen: &mut Vec<*const super::defs::Def>, run: bool) -> bool {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.pure_in(e, defs, seen, run));
        }
        if let Some(b) = self.pure[run as usize].get(e) {
            return b;
        }
        let sure = seen.is_empty();
        let b = match e {
            Pipe::Lit(_) | Pipe::Name(_) => true,
            Pipe::Var(Slot::Global(_) | Slot::Local(_, Holds::Value) | Slot::Param(..)) => true,
            Pipe::Var(_) => false,
            Pipe::Tuple(ps, _) => ps.iter().all(|(q, _)| self.pure_in(q, defs, seen, run)),
            Pipe::FnValue(q) => self.pure_in(q, defs, seen, run),
            Pipe::Seq(ps) => ps.iter().all(|q| self.pure_in(q, defs, seen, run)),
            Pipe::App(Fun::Builtin(b), args) => b.sig.pure && args.iter().all(|q| self.pure_in(q, defs, seen, run)),
            Pipe::App(Fun::Def(c), args) => {
                let d = c.latest_def(defs);
                if !args.iter().all(|q| self.pure_in(q, defs, seen, run)) {
                    false
                } else if seen.contains(&std::sync::Arc::as_ptr(d)) {
                    true
                } else {
                    seen.push(std::sync::Arc::as_ptr(d));
                    match d.inline {
                        true => self.pure_in(&c.own, defs, seen, run),
                        false => self.pure_in(&d.body, defs, seen, true),
                    }
                }
            }
            Pipe::Apply(a) => match &a.head {
                super::ast::Head::Call { call, .. } => self.pure_in(call, defs, seen, run),
                super::ast::Head::Value(..) => false,
            },
            Pipe::Choice(c) => c.pick().and_then(|k| c.reading(k).ok()).is_some_and(|q| self.pure_in(q, defs, seen, run)),
            Pipe::Bind(x, q, _) if run && matches!(x, Slot::Local(..)) || own_local(x) => self.pure_in(q, defs, seen, run),
            Pipe::Unpack(xs, q) if run || xs.iter().all(own_local) => self.pure_in(q, defs, seen, run),
            Pipe::Bind(..) | Pipe::Unpack(..) => false,
        };
        if !b || sure {
            self.pure[run as usize].put(e, b);
        }
        b
    }

    /// Whether `e` reads a local variable it has not bound itself before (`bound`), a parameter
    /// (outside the body of an `@inline` call, where `params` its locals are its parameters, whose
    /// arguments are read on their own, or its own) or an argument given, which belong to the run
    /// it is evaluated in.
    fn reads_run(&mut self, e: &Pipe, params: bool, bound: &mut Vec<Name>) -> bool {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| self.reads_run(e, params, bound));
        }
        if self.alone[params as usize].get(e).is_some() {
            return false;
        }
        let read = match e {
            Pipe::Lit(_) | Pipe::Var(Slot::Global(_)) => false,
            Pipe::Name(n) => *n != super::ast::given(),
            Pipe::Var(Slot::Param(..)) => !params,
            Pipe::Var(Slot::Local(n, _)) => !params && !bound.contains(n),
            Pipe::Var(_) => true,
            Pipe::Tuple(ps, _) => ps.iter().any(|(q, _)| self.reads_run(q, params, bound)),
            Pipe::FnValue(q) => self.reads_run(q, params, bound),
            Pipe::Bind(_, q, _) | Pipe::Unpack(_, q) => self.reads_run(q, params, bound),
            Pipe::Seq(ps) => {
                let outer = bound.len();
                let read = ps.iter().any(|q| {
                    let read = self.reads_run(q, params, bound);
                    bound.extend(crate::interp::eval::bound_locals(q));
                    read
                });
                bound.truncate(outer);
                read
            }
            Pipe::App(Fun::Def(c), args) => args.iter().any(|q| self.reads_run(q, params, bound)) || c.def.inline && self.reads_run(&c.own, true, &mut Vec::new()),
            Pipe::App(_, args) => args.iter().any(|q| self.reads_run(q, params, bound)),
            Pipe::Apply(a) => match &a.head {
                super::ast::Head::Call { call, .. } => self.reads_run(call, params, bound),
                super::ast::Head::Value(..) => true,
            },
            Pipe::Choice(c) => c.pick().and_then(|k| c.reading(k).ok()).is_none_or(|q| self.reads_run(q, params, bound)),
        };
        if !read && bound.is_empty() {
            self.alone[params as usize].put(e, ());
        }
        read
    }
}
