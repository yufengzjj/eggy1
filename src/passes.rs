//! The program a simplification runs: a program read (`lang::Compiled`) and the egglog
//! schedule of its rounds. `Passes::default()` is the library `mba.pipe`; `--passes` changes
//! it with a spec such as `pre-=halve_input polish=push_not,factor extra=0`.

use crate::lang::defs::Defs;
use crate::lang::source::Program;
use crate::lang::{Compiled, Ran};
use crate::schedule::Schedule;

#[derive(Clone, Debug, PartialEq)]
pub struct Passes {
    /// The steps each of a round's `iter_limit` repetitions runs, in order.
    pub schedule: Schedule,
    pub compiled: Compiled,
}

impl std::ops::Deref for Passes {
    type Target = Compiled;
    fn deref(&self) -> &Compiled {
        &self.compiled
    }
}

impl std::ops::DerefMut for Passes {
    fn deref_mut(&mut self) -> &mut Compiled {
        &mut self.compiled
    }
}

/// The program `(import "mba")`: the default passes, and the names `mba.pipe`
/// defines for the items after it, which a program that starts with that import starts from.
pub(crate) static DEFAULT: std::sync::LazyLock<(Passes, Defs)> = std::sync::LazyLock::new(|| {
    crate::lang::builtins::all();
    let mut prog = Program::new();
    prog.read_registered("mba").unwrap_or_else(|e| panic!("src/{e}"));
    let defs = prog.defs().clone();
    let p = Passes::new(prog.passes);
    p.check().unwrap_or_else(|e| panic!("src/mba.pipe: {e}"));
    (p, defs)
});

/// `f` with the names a program sees after `(import "mba")`.
pub fn with_mba<R>(f: impl FnOnce() -> R) -> R {
    crate::lang::vars::parsing(&mut DEFAULT.0.globals.clone(), f)
}

/// Makes the names a program sees after `(import "mba")` those a lookup outside a parse sees
/// on this thread, for the rest of a test.
#[cfg(test)]
pub(crate) fn mba_names() {
    let names = DEFAULT.0.globals.clone();
    crate::lang::names::forget_all();
    crate::lang::vars::PARSED.with(|p| {
        p.borrow_mut().get_or_insert(names);
    });
}

impl Default for Passes {
    fn default() -> Passes {
        DEFAULT.0.clone()
    }
}

impl Passes {
    /// The program `c` with the default schedule.
    pub fn new(compiled: Compiled) -> Passes {
        Passes { schedule: crate::schedule::DEFAULT.to_vec(), compiled }
    }

    /// Runs the program, its egglog rounds with its schedule (`lang::execute`).
    pub fn execute(&self, globals: &[(&str, &str)]) -> Result<Ran, String> {
        crate::schedule::with(&self.schedule, || crate::lang::execute(&self.compiled, globals))
    }

}

/// `f` after the program `(import "mba")`, for code called outside any pipeline.
#[cfg(test)]
pub(crate) fn in_default_run<R>(f: impl FnOnce() -> R) -> R {
    crate::lang::run::within(&Passes::default(), f)
}

/// The number the variable `mba.NAME` holds on this thread, `inf` where it holds none.
#[cfg(test)]
pub(crate) fn mba_var(name: &str) -> u64 {
    crate::lang::vars::position(&format!("mba.{name}")).map_or(crate::lang::vars::INF, crate::lang::vars::get)
}

/// `f` with the variables `mba.NAME` bound to the values given, as `(NAME = V | ... | f)` would
/// run it.
#[cfg(test)]
pub(crate) fn with_vars<R>(vars: &[(&str, u64)], f: impl FnOnce() -> R) -> R {
    crate::lang::vars::in_scope(|| {
        vars.iter().for_each(|(n, v)| crate::lang::vars::bind(crate::lang::vars::position(&format!("mba.{n}")).expect("a variable of mba"), crate::lang::eval::Value::Word(*v)));
        f()
    })
}

/// The bodies of the functions `mba.pipe` defines without parameters, by the names of their
/// `--passes` items (`cli::passes::PIPELINES`).
#[cfg(test)]
impl Compiled {
    fn named(&self, item: &str) -> crate::lang::ast::Pipe {
        let (_, def) = crate::cli::passes::PIPELINES.iter().find(|(n, _)| *n == item).unwrap();
        self.body(def).unwrap_or_else(|| panic!("no {def}")).clone()
    }
    pub(crate) fn pipeline(&self) -> crate::lang::ast::Pipe {
        self.named("pipeline")
    }
    pub(crate) fn prepass(&self) -> crate::lang::ast::Pipe {
        self.named("prepass")
    }
    pub(crate) fn polish(&self) -> crate::lang::ast::Pipe {
        self.named("polish")
    }
    pub(crate) fn rewrite(&self) -> crate::lang::ast::Pipe {
        self.named("rewrite")
    }
    pub(crate) fn simba(&self) -> crate::lang::ast::Pipe {
        self.named("simba").clone()
    }
}

/// `p.prepass()` on `input`, after the program `p`.
#[cfg(test)]
pub(crate) fn prepass_of(p: &Compiled, input: crate::lang::Value) -> Result<Vec<crate::lang::Value>, crate::lang::Error> {
    crate::lang::run::within(p, || crate::lang::eval::run(&p.prepass(), crate::lang::Value::List(vec![input.clone()]), &crate::lang::eval::Env::new(p)).map(crate::lang::Value::into_elems))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::ast::{Lit, Pipe};
    use crate::lang::vars::get;
    use crate::schedule::Step;
    use crate::lang::rep::RepRef;
    use crate::cli::passes::polish;
    use crate::lang::ast::show;
    use crate::lang::elab::parse;
    use crate::lang::vars::{INF, VarKind, bind, epoch_ns, in_scope, kind, var_index, var_names};
    use crate::lang::vars::{DEADLINE, var};
    use super::{mba_var, with_vars};

    fn x() -> crate::lang::Value {
        crate::cand::Cand::new("(Sub (Var \"x\") (Var \"y\"))", "input", crate::cand::TermType::new(64, None))
    }

    /// `s` parsed with the names `mba.pipe` defines, as a pipeline on one term.
    fn parse_default(s: &str) -> Pipe {
        crate::lang::elab::parse_on(s, &DEFAULT.1, &mut Vec::new(), crate::lang::types::Ty::list(crate::lang::types::Ty::term())).unwrap()
    }

    /// The switches `off=` sets: those of `off` to 0, the others to 1.
    fn switches_off(off: &[&str]) -> Vec<Pipe> {
        with_mba(crate::cli::passes::switches).into_iter().map(|(i, n)| Pipe::assign(i, Pipe::Lit(Lit::Word(u64::from(!off.contains(&n)))))).collect()
    }

    /// Whether the pass `name` is off on this thread: its switch `mba.use_NAME` is 0.
    fn is_off(name: &str) -> bool {
        mba_var(&format!("use_{name}")) == 0
    }

    /// The position of the switch `mba.use_NAME`.
    fn switch(name: &str) -> usize {
        crate::lang::vars::position(&format!("mba.use_{name}")).unwrap()
    }

    /// The value of variable `name` after the program `p`.
    fn after_entry(p: &Passes, name: &str) -> u64 {
        let i = crate::lang::vars::parsing(&mut p.globals.clone(), || var_index(name)).unwrap();
        crate::lang::run::within(p, || get(i))
    }

    #[test]
    fn off_ends_with_its_scope() {
        crate::passes::mba_names();
        let p = Passes::parse("off+=relate").unwrap();
        crate::lang::run::within(&p, || {
            assert!(is_off("relate") && is_off("semi_peel_shapes"), "the program runs first");
            in_scope(|| {
                bind(switch("relate"), crate::lang::Value::Word(1));
                let env = crate::lang::eval::Env::new(&p);
                let r = crate::lang::eval::run(&parse("(if use_relate id empty)").unwrap(), crate::lang::Value::List(vec![x()]), &env).unwrap().into_elems();
                assert_eq!(r.len(), 1, "a run inside the program keeps the bindings of its caller");
                bind(switch("tfunc"), crate::lang::Value::Word(0));
            });
            assert!(!is_off("tfunc") && is_off("relate"), "a pass turned off in a scope is on again after it");
        });
        assert!(!is_off("relate") && !is_off("semi_peel_shapes"), "the bindings of the program end with it");
    }

    #[test]
    fn top_level_assignments() {
        crate::passes::mba_names();
        let p = Passes::parse("extra=5 split_runs=(extra + 1)*3 extra=6 off=relate,tfunc off+=simba off-=tfunc").unwrap();
        crate::lang::run::within(&p, || {
            assert!(is_off("relate") && is_off("simba") && !is_off("tfunc"));
            assert!(!is_off("semi_peel_shapes"), "off= turns every other pass on");
        });
        assert!(!is_off("relate") && get(var_index("extra").unwrap()) == INF, "nothing leaks out of a run");
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        assert!(Passes::parse("extra=extra+1").unwrap_err().contains("extra = extra + 1 reads extra, the name it defines"));
        assert!(p.to_string().contains(" extra=5 split_runs=(extra + 1) * 3 extra=6 off=relate,tfunc off+=simba off-=tfunc "), "{p}");
        let p = Passes::parse("off-=semi_peel_shapes keep=0 prove_minimal=0 restarts=7 match_limit=9").unwrap();
        assert!(crate::lang::run::within(&p, || !is_off("semi_peel_shapes")));
        assert_eq!([after_entry(&p, "keep"), after_entry(&p, "prove_minimal"), after_entry(&p, "restarts")], [0, 0, 7]);
        assert_eq!([after_entry(&p, "match_limit"), after_entry(&p, "ban_length")], [9, 3]);
        let p = Passes::parse("off=").unwrap();
        assert_eq!(p.program[p.shown_from..].iter().map(|t| t.pipe.clone()).collect::<Vec<_>>(), switches_off(&[]));
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        assert!(p.to_string().contains(" off= "), "{p}");
        let cli = crate::Cli { max_restarts: 5, iter_limit: 3, passes: "iter_limit=6".into(), ..Default::default() };
        let (passes, _, text) = crate::cli::parse(&cli, None).unwrap();
        let (m, i) = (after_entry(&passes, "restarts"), after_entry(&passes, "iter_limit"));
        assert_eq!((m, i), (5, 6), "a --passes item replaces the definition -i writes");
        let shown = crate::cli::comment_lines(&text);
        assert_eq!(shown, "# (import \"mba\")
# mba.num_type = \"i64\"
# mba.restarts = 5
# mba.iter_limit = 3
# mba.iter_limit = 6
", "{shown}");
        assert_eq!(Passes::parse(&passes.to_string()).unwrap().to_string(), passes.to_string());
    }

    #[test]
    fn default_pipe_assigns_every_variable() {
        crate::passes::mba_names();
        let p = Passes::default();
        let all = || p.globals.vars.iter().copied();
        let inf = |i: usize| matches!(crate::lang::vars::value(i), crate::lang::Value::Word(INF));
        let unset: Vec<&str> = crate::lang::run::within(&p, || all().filter(|&i| inf(i)).map(|i| var(i).name).collect());
        assert_eq!(unset, ["time_limit", "restarts", "iter_limit"]);
        let (cli, _, _) = crate::cli::parse(&crate::Cli::default(), None).unwrap();
        let unset: Vec<&str> = crate::lang::run::within(&cli, || all().filter(|&i| inf(i)).map(|i| var(i).name).collect());
        assert_eq!(unset, ["time_limit"], "-m and -i set restarts and iter_limit");
        assert_eq!(get(var_index("max_leaves").unwrap()), INF, "outside a run every variable is inf");
    }

    #[test]
    fn source_defines_every_variable() {
        crate::passes::mba_names();
        let p = Passes::default();
        let lims_fields: Vec<&str> = crate::lims::NAMES.iter().map(|n| crate::lang::builtins::get(&format!("new_{n}")).unwrap()).flat_map(|s| s.params.iter().chain(&s.last)).map(|p| p.name.as_str()).collect();
        let only_pipelines: Vec<&str> = p.globals.vars.iter().filter(|i| **i != DEADLINE).map(|i| var(*i).name).filter(|n| !lims_fields.contains(n)).collect();
        let pre = ["pre_unified", "pre_no_wide", "pre_split_bits", "pre_halve_first", "pre_over_products", "pre_over_const_bitwise", "pre_over_shared_bitwise", "pre_halve_input", "pre_unclustered"];
        let switches: Vec<&str> = with_mba(crate::cli::passes::switches).into_iter().map(|(_, n)| n).collect();
        assert_eq!(switches.len(), 34);
        let uses: Vec<String> = switches.iter().map(|n| format!("use_{n}")).collect();
        let uses: Vec<&str> = uses.iter().map(String::as_str).collect();
        let tail = ["rewrites", "bit_split_budget", "restarts", "iter_limit", "num_type", "trace", "unclustered_relate_leaves", "unclustered_rewrites", "unclustered_after", "unified_rewrites", "cand_bit_splits", "split_size", "polish_rewrites", "polish_wins", "tiny_size", "semi_leaves", "relate_leaves"];
        assert_eq!(only_pipelines, [&["keep", "extra", "printed", "rerun_input", "prove_minimal", "match_limit", "ban_length", "relate_parts"][..], &uses, &pre, &tail].concat());
        let mut all = p.clone();
        all.default_globals = 0;
        assert_eq!(all.unread_globals(), ["num_type"], "a pipeline reads each variable but num_type, which the programs that parse terms read");
        assert_eq!(Passes::parse_noting("").unwrap().1, Vec::<String>::new(), "mba.pipe gives no warnings");
        let kinds = [("use_relate", VarKind::Global), ("rerun_input", VarKind::Global), ("relate_leaves", VarKind::Global), ("max_leaves", VarKind::Global), ("memo_contexts", VarKind::Global), ("wide_blocks_cache_size", VarKind::Global), ("semi_leaves", VarKind::Global), ("keep", VarKind::Global), ("rewrites", VarKind::Global), ("bit_split_budget", VarKind::Global), ("time_limit", VarKind::Deadline), ("extra", VarKind::Global)];
        for (n, k) in kinds {
            assert_eq!(kind(var_index(n).unwrap()), k, "{n}");
        }
    }

    #[test]
    fn caps_reject_larger_values() {
        crate::passes::mba_names();
        assert_eq!(after_entry(&Passes::parse("max_leaves=5 max_wide_leaves=64").unwrap(), "max_leaves"), 5);
        let caps = [
            ("block_max_block", 5),
            ("max_leaves", crate::linear_mba::TABLE_LEAVES as u64),
            ("max_wide_leaves", 64),
            ("lowbits_max_bits", 63),
            ("lowbits_max_context_bits", 63),
            ("lowbits_max_refine_bits", 63),
            ("overlap_max_terms", 63),
            ("unify_operands_max_leaves", 63),
            ("decompose_max_free_classes", 63),
            ("wide_blocks_max_term_leaves", 63),
            ("wide_blocks_max_block", 63),
            ("shapes_max_size", 15),
            ("tfunc_max_vars", crate::tfunc::VARS_CAP as u64),
            ("tfunc_points", crate::tfunc::POINTS_CAP as u64),
            ("tfunc_max_carries", 128),
            ("minimal_lanes", crate::minimal::LANES_CAP as u64),
            ("minimal_max_vars", 31),
        ];
        let prepass = |spec: &str| {
            let (source, _) = crate::cli::passes::translate(spec).unwrap();
            crate::lang::run(&format!("(import \"mba\")\n{source}(parse num_type \"x - y\") | check_limits"), &[]).err()
        };
        for (name, cap) in caps {
            let msg = format!("{name} is at most {cap}");
            assert!(include_str!("mba.pipe").contains(&format!("(assert ({name} <= {cap}) \"{msg}\")")), "{name}");
            assert_eq!(prepass(&format!("{name}={cap}")), None, "{name}");
            for bad in [(cap + 1).to_string(), "inf".into()] {
                assert_eq!(prepass(&format!("{name}={bad}")).as_deref(), Some(msg.as_str()), "{name}={bad}");
            }
        }
    }

    #[test]
    fn any_number_of_globals() {
        crate::passes::mba_names();
        let dir = std::env::temp_dir().join(format!("eggy1-globals-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let f = dir.join("many.pipe");
        let mut text: String = (0..300).map(|i| format!("many_g{i} = {i}\n")).collect();
        text.push_str("(import \"mba\")\n(def (mba.prepass_steps g) g | (repeat (many_g299 - many_g298) rewrite) | (if many_g150 (lowbits lowbits_lims) id))\n");
        std::fs::write(&f, text).unwrap();
        let p = Passes::parse(&format!("file={}", f.display())).unwrap();
        std::fs::remove_dir_all(&dir).unwrap();
        assert_eq!([after_entry(&p, "many_g0"), after_entry(&p, "many_g150"), after_entry(&p, "many_g299")], [0, 150, 299]);
        let r = prepass_of(&p, x()).unwrap();
        assert_eq!(crate::cand::Cand::from_ref(&r[0]).term().to_string(), crate::cand::Cand::from_ref(&x()).term().to_string());
    }

    #[test]
    fn a_run_ends_the_bindings_made_in_it() {
        crate::passes::mba_names();
        let t = || crate::cand::Cand::new("(Var \"x\")", "input", crate::cand::TermType::new(8, None));
        let plain = Passes::default();
        crate::lang::run::within(&plain, || {
            assert_eq!(mba_var("lowbits_max_try"), 256);
            crate::lang::eval::run(&parse("lowbits_max_try = 1 | id").unwrap(), crate::lang::Value::List(vec![t()]), &crate::lang::eval::Env::new(&plain)).unwrap();
            assert_eq!(mba_var("lowbits_max_try"), 256, "a run ends the bindings made in it");
        });
    }

    #[test]
    fn time_limit_zero_is_a_deadline() {
        crate::passes::mba_names();
        let at = |spec: &str| crate::lang::run::within(&Passes::parse(spec).unwrap(), || (get(DEADLINE), epoch_ns()));
        assert_eq!(at("time_limit=inf").0, INF);
        let (deadline, now) = at("time_limit=0");
        assert!(deadline * 1_000_000 <= now, "0 is a deadline now");
        let (deadline, now) = at("time_limit=2000");
        assert!(deadline * 1_000_000 > now + 1_000_000_000 && deadline * 1_000_000 <= now + 2_000_000_000, "a deadline in ms of clock");
        assert_eq!(at("time_limit=1000 time_limit=inf").0, INF, "a later item wins");
    }

    #[test]
    fn spec_round_trip() {
        crate::passes::mba_names();
        assert_eq!(Passes::parse("").unwrap(), Passes::default());
        let p = Passes::parse("pre-=halve_input,unified;polish=factor,push_not,factor extra=0 keep=3 prove_minimal=0").unwrap();
        assert!(after_entry(&p, "pre_unified") == 0 && after_entry(&p, "pre_halve_input") == 0 && after_entry(&p, "pre_no_wide") == 1);
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        assert_eq!(p.polish(), parse_default(&polish(&["factor", "push_not", "factor"])));
        let p = Passes::parse("pre=no_wide,unified pre+=halve_input pre-=unified").unwrap();
        let on: Vec<&str> = var_names().into_iter().filter_map(|n| n.strip_prefix("pre_")).filter(|n| after_entry(&p, &format!("pre_{n}")) == 1).collect();
        assert_eq!(on, ["no_wide", "halve_input"], "pre= turns the others off, pre+= and pre-= one each");
        assert!(p.to_string().contains(" pre_unified=1 pre_no_wide=1 pre_split_bits=0"), "{p}");
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        assert_eq!(parse_default(&Passes::default().polish().to_string()), Passes::default().polish());
        let p = Passes::parse("rewrite=(memo \"rewrite\" memo_key rewrites region_lims (regions rewrite (best 1 (simba simba_steps) (poly_mba poly_lims memo_key use_poly_masked rewrite simba_steps))))").unwrap();
        assert_eq!(p.rewrite().to_string(), "(memo \"rewrite\" memo_key rewrites region_lims (regions rewrite (best 1 (simba simba_steps) (poly_mba poly_lims memo_key use_poly_masked rewrite simba_steps))))");
        assert_eq!(parse_default(&Passes::default().simba().to_string()), Passes::default().simba());
        let p = Passes::parse("(def (by_parts g) g | rewrite | (tfunc tfunc_lims)) simba=(best 1 (clustered wide_lims use_clustered by_parts) (semi_linear semi_lims semi_switches semi_leaves bit_split_budget rewrite))").unwrap();
        assert!(p.to_string().contains(" simba=(best 1 (clustered wide_lims use_clustered by_parts) (semi_linear semi_lims semi_switches semi_leaves bit_split_budget rewrite))"), "{p}");
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        let p = Passes::parse("(def (twice p g) g | p | p) (def (thrice p g) g | (twice p) | p) prepass=(thrice rewrite)").unwrap();
        assert!(p.to_string().contains(" (def (twice p g) g | p | p) (def (thrice p g) g | (twice p) | p) "), "a parameter whose type has a type variable is written without it: {p}");
        assert!(format!("{p:#}").contains("\n# (twice p:a->a g:a) a\n(def (twice p g) g | p | p)\n# (thrice p:a->a g:a) a\n"), "{p:#}");
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        let p = Passes::parse("off=semi_bit_split,relate").unwrap();
        assert_eq!(p.program[p.shown_from..].iter().map(|t| t.pipe.clone()).collect::<Vec<_>>(), switches_off(&["semi_bit_split", "relate"]));
        assert!(p.to_string().contains(" off=relate,semi_bit_split "), "{p}");
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        assert!(crate::lang::run::within(&p, || is_off("relate") && !is_off("simba")));
        assert!(!is_off("relate"));
        in_scope(|| {
            bind(switch("poly_mba"), crate::lang::Value::Word(0));
            assert!(is_off("poly_mba") && !is_off("lowbits"));
        });
        assert!(!is_off("poly_mba"));
        let p = Passes::parse("prepass=use_lowbits = use_lowbits && !((else 0 (mul main)) < 1 && (else 0 (size main)) >= 10 || (else 0 (vars main)) >= 3) | (lowbits lowbits_lims)").unwrap();
        assert_eq!(p.prepass().to_string(), "use_lowbits = use_lowbits && !((else 0 (mul main)) < 1 && (else 0 (size main)) >= 10 || (else 0 (vars main)) >= 3) | (lowbits lowbits_lims)");
        let p = Passes::parse("schedule-=sat:analysis schedule+=once:simplify,sat:analysis match_limit=128").unwrap();
        assert_eq!(p.schedule.last(), Some(&(Step::Saturate, "analysis")));
        assert_eq!(p.schedule.len(), 7);
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        let p = Passes::parse("split_runs=4 poly_builds=64").unwrap();
        assert!(p.to_string().contains(" split_runs=4 poly_builds=64 "));
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        assert_eq!(mba_var("split_runs"), INF, "outside a run every variable is inf");
        let got = crate::lang::run::within(&p, || (mba_var("split_runs"), mba_var("poly_builds"), mba_var("split_depth")));
        assert_eq!(got, (4, 64, 2));
        assert_eq!(mba_var("split_runs"), INF);
        let p = Passes::parse("keep=1 pipeline=(lowbits lowbits_lims) | (best 2 rewrite (use_relate = 0 | use_tfunc = 0 | (rebuild rewrite))) | (repeat 3 (egglog \"round\" iter_limit match_limit ban_length trace)) | polish_factor extra=0").unwrap();
        assert_eq!(p.pipeline().to_string(), "(lowbits lowbits_lims) | (best 2 rewrite (use_relate = 0 | use_tfunc = 0 | (rebuild rewrite))) | (repeat 3 (egglog \"round\" iter_limit match_limit ban_length trace)) | polish_factor");
        assert_eq!((after_entry(&p, "keep"), after_entry(&p, "extra")), (1, 0));
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        let p = Passes::parse("pipeline=(repeat restarts (retry ((else 0 (mixed main)) && !(minimal minimal_lims)) (prepass prepass_steps) (egglog \"later\" iter_limit match_limit ban_length trace))) | (if !(else 0 (mixed main)) (tag \"t\" trace (polish polish_steps)) id)").unwrap();
        assert_eq!(p.pipeline().to_string(), "(repeat restarts (retry ((else 0 (mixed main)) && !(minimal minimal_lims)) (prepass prepass_steps) (egglog \"later\" iter_limit match_limit ban_length trace))) | (if !(else 0 (mixed main)) (tag \"t\" trace (polish polish_steps)) id)");
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        assert_eq!(parse_default(&Passes::default().pipeline().to_string()), Passes::default().pipeline());
        assert_eq!(Passes::parse(&format!("prepass={}", Passes::default().prepass())).unwrap().prepass(), Passes::default().prepass());
        let d = Passes::default();
        assert_eq!(Passes::parse(&d.to_string()).unwrap(), d);
        assert_eq!(Passes::parse(&format!("{d:#}")).unwrap(), d);
        let p = Passes::parse("extra=0 prepass=(lowbits lowbits_lims) | (if (else 0 (mixed main)) rewrite id) # a comment\n| (polish polish_steps) keep=3;pipeline=(repeat 2 ((prepass prepass_steps) | (egglog \"round\" iter_limit match_limit ban_length trace)))").unwrap();
        assert_eq!((after_entry(&p, "extra"), after_entry(&p, "keep")), (0, 3));
        assert_eq!(p.prepass(), parse_default("(lowbits lowbits_lims) | (if (else 0 (mixed main)) rewrite id) | (polish polish_steps)"));
        assert_eq!(p.pipeline(), parse_default("(repeat 2 ((prepass prepass_steps) | (egglog \"round\" iter_limit match_limit ban_length trace)))"));
        assert_eq!(Passes::parse(&format!("{p:#}")).unwrap(), p);
        let p = Passes::parse("prepass=(scope (t = id | (rewrites = (counter unified_rewrites rewrites) | semi_leaves = 2 | rewrite) | (filter (size < (else 0 (size (main t))) || size <= (else 0 (size (main t))) * 3 / 4 && !tiny)) | (cand pre_halve_input \"halve_input\" t)))").unwrap();
        assert_eq!(p.prepass().to_string(), "(scope (t = id | (rewrites = (counter unified_rewrites rewrites) | semi_leaves = 2 | rewrite) | (filter (size < (else 0 (size (main t))) || size <= (else 0 (size (main t))) * 3 / 4 && !tiny)) | (cand pre_halve_input \"halve_input\" t)))");
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        assert_eq!(Passes::default().check(), Ok(()));
        assert_eq!(Passes::default().polish(), parse_default(&polish(&crate::linear_mba::POLISH.map(|(n, _)| n))));
        let p = Passes::parse("(def @inline (twice) (repeat 2 rewrite)) prepass=twice | (best 1 (twice | rewrite) (simba simba_steps)) pipeline=(repeat 1 (first_round (main | (prepass prepass_steps)) id)) | (polish polish_steps)").unwrap();
        assert_eq!(p.prepass().to_string(), "twice | (best 1 (twice | rewrite) (simba simba_steps))");
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        let dir = std::env::temp_dir().join(format!("eggy1-passes-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let f = dir.join("a.pipe");
        std::fs::write(&f, "# a file
(import \"mba\")
(def @inline (r2) rewrite | rewrite)
(def (r3 g) g | r2 | rewrite)
mba.extra = 1
times = extra + 1 # a new variable
(def (mba.prepass_steps g)
  g | (lowbits lowbits_lims) | r2 | r3 | (repeat times rewrite))
").unwrap();
        let (p, notes) = Passes::parse_noting(&format!("file={} keep=3", f.display())).unwrap();
        assert!(notes.is_empty(), "{notes:?}");
        assert_eq!((after_entry(&p, "extra"), after_entry(&p, "keep"), after_entry(&p, "times")), (1, 3, 2));
        assert_eq!(crate::lang::vars::parsing(&mut p.globals.clone(), || show(&p.prepass())), "(lowbits lowbits_lims) | r2 | r3 | (repeat times rewrite)", "as the program writes it");
        assert!(p.to_string().contains(&format!(" file={} keep=3 ", f.display())), "{p}");
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        assert_eq!(Passes::parse(&format!("{p:#}")).unwrap(), p);
        let p = Passes::parse("mba.extra = 5 (def (mba.rewrite g) g | (lowbits lowbits_lims)) newvar = 3 (def (r4 g) g | (repeat newvar rewrite)) prepass=r4").unwrap();
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p, "{p}");
        let spec = format!("extra=2 (import @qualified {}) rewrite=(best 1 a.r3 rewrite) (import {})", crate::lang::lexer::quoted(&f.display().to_string()), crate::lang::lexer::quoted(&f.display().to_string()));
        let p = Passes::parse(&spec).unwrap();
        assert!(p.to_string().contains(&format!(" extra=2 (import @qualified {}) file={} ", crate::lang::lexer::quoted(&f.display().to_string()), f.display())), "{p}");
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        let bad = [
            ("(import \"mba\")\noff=relate\n", "a variable holds one where its type is written"),
            ("(import \"mba\")\nlowbits | rewrite\n", "lowbits gives lowbits_lims->term->term here, where rewrite takes g:[term] (the program starts with no previous output)"),
            ("mba.prepass_steps = lowbits\n", "a source file defines it as (def (prepass_steps ...) ...)"),
            ("(def (mba.prepass_steps)\n  lowbits\n", "unclosed form"),
            ("(extern (x g:[term]) [term])\n", "only read from the sources the language and the host register"),
        ];
        for (text, msg) in bad {
            std::fs::write(&f, text).unwrap();
            let e = Passes::parse(&format!("file={}", f.display())).unwrap_err();
            assert!(e.contains(msg), "{text}: {e}");
        }
        std::fs::write(&f, "unused_one = 3\nkep = 1\n").unwrap();
        let (_, notes) = Passes::parse_noting(&format!("file={}", f.display())).unwrap();
        assert_eq!(notes, ["unused_one is defined and never read", "kep is defined and never read; did you mean keep?"]);
        std::fs::remove_dir_all(&dir).unwrap();
        assert_eq!(Passes::default().warnings(), Vec::<String>::new());
        let mut prog = crate::lang::Program::named("mba");
        let (defs, _externs) = include_str!("mba.pipe").split_once("# The built-in functions of the library").unwrap();
        prog.read(defs).unwrap();
        let unused: Vec<String> = prog.finish().unwrap().1.into_iter().filter(|w| w.contains("never used")).collect();
        assert_eq!(unused, ["(def (simplify) ...) is never used: it runs only where a later item calls it"], "mba.pipe uses its definitions but the one a program calls");
        let p = Passes::parse("prepass=rewrite | time_limit = 500 | (relate relate_lims memo_key rewrite) | time_limit = (else 0 (size main))-1 * 2 | (tfunc tfunc_lims) | time_limit = inf | (lowbits lowbits_lims)").unwrap();
        assert_eq!(p.prepass().to_string(), "rewrite | time_limit = 500 | (relate relate_lims memo_key rewrite) | time_limit = (else 0 (size main)) - 1 * 2 | (tfunc tfunc_lims) | time_limit = inf | (lowbits lowbits_lims)");
        assert_eq!(p, Passes::parse(&p.prepass().to_string().replace("rewrite |", "prepass=rewrite |")).unwrap());
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        let flat = Passes::parse("(def @inline (g) (relate relate_lims memo_key rewrite) | (tfunc tfunc_lims)) (def @inline (h) ((relate relate_lims memo_key rewrite) | (tfunc tfunc_lims))) prepass=(lowbits lowbits_lims) | g | (finish rewrite) rewrite=(lowbits lowbits_lims) | h | (finish rewrite)").unwrap();
        assert_eq!((flat.prepass().to_string(), flat.rewrite().to_string()), ("(lowbits lowbits_lims) | g | (finish rewrite)".into(), "(lowbits lowbits_lims) | h | (finish rewrite)".into()), "@inline calls as written");
        let p = Passes::parse("prepass=use_relate = 0 | use_tfunc = 0 | rewrite time_limit=500").unwrap();
        assert_eq!(p.prepass().to_string(), "use_relate = 0 | use_tfunc = 0 | rewrite");
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        with_vars(&[("use_relate", 0)], || {
            assert!(is_off("relate") && crate::lang::run::within(&Passes::default(), || !is_off("relate")), "a program defines the switches anew");
        });
        assert!(!is_off("relate"));
    }

    #[test]
    fn assignment_items_and_warnings() {
        crate::passes::mba_names();
        let p = Passes::parse("prepass=(lowbits lowbits_lims) | split_runs=4 | rewrite").unwrap();
        assert_eq!(p.prepass().to_string(), "(lowbits lowbits_lims) | split_runs = 4 | rewrite");
        assert_eq!(p.program, Passes::default().program, "an assignment after | stays in the pipeline");
        let p = Passes::parse("prepass=(lowbits lowbits_lims) split_runs=4").unwrap();
        assert_eq!((p.prepass().to_string().as_str(), after_entry(&p, "split_runs")), ("(lowbits lowbits_lims)", 4));
        let p = Passes::parse("prepass=(lowbits lowbits_lims) | split_runs = (else 0 (vars main)) * 2 | rewrite extra=0").unwrap();
        assert_eq!((p.prepass().to_string().as_str(), after_entry(&p, "extra")), ("(lowbits lowbits_lims) | split_runs = (else 0 (vars main)) * 2 | rewrite", 0));
        let p = Passes::parse("time_limit=2000 cand_bit_splits=3").unwrap();
        assert_eq!(after_entry(&p, "cand_bit_splits"), 3);
        assert!(p.to_string().contains(" time_limit=2000 cand_bit_splits=3 "), "{p}");
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        assert_eq!(after_entry(&Passes::parse("unified_rewrites=8").unwrap(), "unified_rewrites"), 8, "any variable is an item");
        let p = Passes::parse("fresh = 3 prepass=(repeat fresh rewrite)").unwrap();
        assert_eq!(after_entry(&p, "fresh"), 3);
        assert!(p.to_string().contains(" fresh = 3 "), "{p}");
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
    }

    #[test]
    fn def_items() {
        crate::passes::mba_names();
        let d = Passes::default();
        for (name, def) in crate::cli::passes::PIPELINES {
            let short = Passes::parse(&format!("{name}=(lowbits lowbits_lims) | (tfunc tfunc_lims)")).unwrap();
            assert_eq!(Passes::parse(&format!("(def ({def} g) g | (lowbits lowbits_lims) | (tfunc tfunc_lims))")).unwrap(), short, "{name}");
            assert_eq!(crate::cli::passes::translate(&format!("{name}=rewrite")).unwrap().0, format!("(def ({def} g) g | rewrite)\n"), "{name}");
            assert_ne!(short, d);
        }
        let (source, _) = crate::cli::passes::translate("(def (g h) h | rewrite) prepass=g | (repeat 2 g)").unwrap();
        assert!(source.ends_with("(def (mba.prepass_steps g1) g1 | g | (repeat 2 g))\n"), "the input is named apart from the names the program writes: {source}");
        assert_eq!(Passes::parse("polish=factor,push_not").unwrap().polish(), parse_default(&polish(&["factor", "push_not"])));
        let p = Passes::parse("(def (twice g) g | rewrite | rewrite) (def (more g) g | twice | (relate relate_lims memo_key rewrite)) prepass=(lowbits lowbits_lims) | more | twice").unwrap();
        assert_eq!(p.defs.len(), p.default_defs + 2);
        assert_eq!(p.prepass().to_string(), "(lowbits lowbits_lims) | more | twice");
        assert_eq!(p.defs[p.default_defs + 1].body.to_string(), "g | twice | (relate relate_lims memo_key rewrite)");
        assert!(p.to_string().contains(" (def (twice g:[term]) g | rewrite | rewrite) (def (more g:[term]) g | twice | (relate relate_lims memo_key rewrite)) pipeline="), "{p}");
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        assert!(format!("{p:#}").contains("\n# (twice g:[term]) [term]\n(def (twice g:[term]) g | rewrite | rewrite)\n"));
        assert_eq!(Passes::parse(&format!("{p:#}")).unwrap(), p);
        assert_eq!(Passes::parse("(def @inline (g) (relate relate_lims memo_key rewrite) | (tfunc tfunc_lims)) prepass=(lowbits lowbits_lims) | g").unwrap(), Passes::parse("(def @inline (g) (relate relate_lims memo_key rewrite) | (tfunc tfunc_lims)) prepass=(lowbits lowbits_lims) | g").unwrap());
    }

    #[test]
    fn explicit_parameters() {
        crate::passes::mba_names();
        let spec = "(def (f p:[term]->[term] g:[term]) g | p) (def (twice p g:[term]) (p (p g))) (def (big k g:[term]) (else 0 (size (main g))) > k) prepass=(f rewrite) | t = id | u = (twice (relate relate_lims memo_key rewrite) t) | (if (big 3) u id)";
        let p = Passes::parse(spec).unwrap();
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        assert_eq!(Passes::parse(&format!("{p:#}")).unwrap(), p);
        assert!(p.to_string().contains("(def (big k:num g:[term]) (else 0 (size (main g))) > k)"), "{p}");
    }

    #[test]
    fn pipelines_that_give_a_number() {
        crate::passes::mba_names();
        let spec = "(def (f g) g | rewrite | main | size | (else 0)) (def (h g:[term]) g | (lowbits lowbits_lims) | main | size | (else 0) > 3) (def @inline (k p:[term]->[term] g:[term]) g | p | (union id g)) prepass=split_runs = (rewrite | main | size | (else 0)) | n = (t = rewrite | main | size | (else 0)) | (if (n < f) (k (t | rewrite)) id) | (filter (h ((lowbits lowbits_lims) | unshift)))";
        let p = Passes::parse(spec).unwrap();
        let s = p.to_string();
        for part in ["(def (f g:[term]) g | rewrite | main | size | (else 0))", "(def (h g:[term]) g | (lowbits lowbits_lims) | main | size | (else 0) > 3)", "(def @inline (k p:[term]->[term] g:[term]) g | p | (union id g))", "split_runs = (rewrite | main | size | (else 0))", "n = (t = rewrite | main | size | (else 0)) | (if (n < f) (k (t | rewrite)) id)", "(filter (h ((lowbits lowbits_lims) | unshift)))"] {
            assert!(s.contains(part), "{part}: {s}");
        }
        assert_eq!(Passes::parse(&s).unwrap(), p);
        assert_eq!(Passes::parse(&format!("{p:#}")).unwrap(), p);
    }

    #[test]
    fn def_parameters() {
        crate::passes::mba_names();
        let spec = "(def (try_without p g) g | (best 1 p (use_relate = 0 | p))) (def (hold r:[term] p:[term]->[term] g) g | p | (union id r)) prepass=(try_without rewrite) | t = id | (hold t ((lowbits lowbits_lims) | rewrite))";
        let p = Passes::parse(spec).unwrap();
        assert_eq!(p.prepass().to_string(), "(try_without rewrite) | t = id | (hold t ((lowbits lowbits_lims) | rewrite))");
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        assert!(format!("{p:#}").contains("
# (hold r:[term] p:[term]->[term] g:[term]) [term]
(def (hold r:[term] p:[term]->[term] g:[term]) g | p | (union id r))
"), "{p:#}");
        assert_eq!(Passes::parse(&format!("{p:#}")).unwrap(), p);
        let inline = Passes::parse("(def @inline (g r:[term] p:[term]->[term]) p | r) prepass=(t = id) | (g t rewrite) | u = id | (g u (if ((else 0 (size main)) > 1) id id))").unwrap();
        assert_eq!(inline.prepass().to_string(), "t = id | (g t rewrite) | u = id | (g u (if ((else 0 (size main)) > 1) id id))", "an @inline call as written");
    }

    #[test]
    fn numeric_parameters() {
        crate::passes::mba_names();
        let spec = "(def (with_budget n p:[term]->[term] x) x | rewrites = (counter n rewrites) | p) (def (if_small k p x) x | (if ((else 0 (size main)) <= k) p id)) (def (gq q:[term]->[term] x) x | q | rewrite)             (def (f n x) x | (if_small (n * 2) (gq ((filter (size <= n)) | (with_budget (n + 1) rewrite)))))             (def @inline (lim n p:[term]->[term]) split_runs = n | p) (def @inline (lim2 n p:[term]->[term]) (split_runs = n | p))             prepass=(f 3) | (lim inf id) | (lim2 ((else 0 (size main)) - 1) (with_budget 8 rewrite))";
        let p = Passes::parse(spec).unwrap();
        assert_eq!(p.prepass().to_string(), "(f 3) | (lim inf id) | (lim2 ((else 0 (size main)) - 1) (with_budget 8 rewrite))");
        assert!(p.to_string().contains(" (def @inline (lim n p:[term]->[term]) split_runs = n | p) (def @inline (lim2 n p:[term]->[term]) split_runs = n | p) "), "{p}");
        assert_eq!(Passes::parse(&p.to_string()).unwrap_or_else(|e| panic!("{e}: {p}")), p);
        assert_eq!(Passes::parse(&format!("{p:#}")).unwrap(), p);
    }
}
