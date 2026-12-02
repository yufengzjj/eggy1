//! The program a simplification runs: a program read (`lang::Compiled`) and the egglog
//! schedule of its rounds. `Passes::default()` is the library `mba.pipe`; `--passes` changes
//! it with a spec such as `pre-=halve_input polish=push_not,factor extra=0`.

use crate::lang::{Compiled, Program, Ran};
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

/// The program `(import "mba")`, the default passes, read and checked.
pub(crate) static DEFAULT: std::sync::LazyLock<Passes> = std::sync::LazyLock::new(|| {
    crate::install();
    let mut prog = Program::new();
    prog.read("(import \"mba\")").unwrap_or_else(|e| panic!("src/{e}"));
    let (compiled, _) = prog.finish().unwrap_or_else(|e| panic!("src/mba.pipe: {e}"));
    Passes::new(compiled)
});

impl Default for Passes {
    fn default() -> Passes {
        DEFAULT.clone()
    }
}

impl Passes {
    /// The program `c` with the default schedule.
    pub fn new(compiled: Compiled) -> Passes {
        Passes { schedule: crate::schedule::DEFAULT.to_vec(), compiled }
    }

    /// Runs the program, its egglog rounds with its schedule (`lang::execute`).
    pub fn execute(&self, options: &crate::lang::Options) -> Result<Ran, crate::lang::Error> {
        crate::schedule::with(&self.schedule, || crate::lang::execute(&self.compiled, options))
    }
}

/// `f` after the program `p`, in its outermost scope.
#[cfg(test)]
pub(crate) fn after<R>(p: &Compiled, f: impl FnOnce() -> R) -> R {
    let ran = crate::lang::execute_then(p, &crate::lang::Options::default(), f);
    ran.unwrap_or_else(|e| panic!("{e}")).1
}

/// `f` after the program `(import "mba")`, for code called outside any pipeline.
#[cfg(test)]
pub(crate) fn in_default_run<R>(f: impl FnOnce() -> R) -> R {
    after(&DEFAULT, f)
}

/// The variable `mba.NAME`.
#[cfg(test)]
fn mba_global(name: &str) -> crate::lang::Global {
    DEFAULT.global(&format!("mba.{name}")).expect("a variable of mba")
}

/// The number the variable `mba.NAME` holds on this thread, `inf` outside a run.
#[cfg(test)]
pub(crate) fn mba_var(name: &str) -> u64 {
    mba_global(name).word()
}

/// `f` with the variable `mba.NAME` holding `v`, as `(NAME = V | f)` would run it.
#[cfg(test)]
pub(crate) fn with_value<R>(name: &str, v: crate::lang::Value, f: impl FnOnce() -> R) -> R {
    mba_global(name).with(v, f)
}

/// `with_value` of each of the numbers `vars` gives.
#[cfg(test)]
pub(crate) fn with_vars<R>(vars: &[(&str, u64)], f: impl FnOnce() -> R) -> R {
    match vars.split_first() {
        None => f(),
        Some(((n, v), rest)) => with_value(n, crate::lang::Value::Word(*v), || with_vars(rest, f)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cli::passes::{PIPELINES, polish};
    use crate::lang::{INF, Item, RepRef, Value, quoted};
    use crate::schedule::Step;

    fn x() -> Value {
        crate::cand::Cand::new("(Sub (Var \"x\") (Var \"y\"))", "input", crate::cand::TermType::new(64, None))
    }

    /// The body of the function `mba.pipe` defines by the `--passes` item `item` in `p`, as
    /// `p` writes it.
    fn body(p: &Compiled, item: &str) -> String {
        let (_, def) = PIPELINES.iter().find(|(n, _)| *n == item).unwrap();
        p.def_body(def).unwrap_or_else(|| panic!("no {def}")).text()
    }

    /// The pipeline `s` read with the names `mba.pipe` defines and written back.
    fn reread(s: &str) -> String {
        body(&Passes::parse(&format!("prepass={s}")).unwrap(), "prepass")
    }

    /// The variables the items of `p` past `mba.pipe` assign, and the numbers written.
    fn assigned(p: &Compiled) -> Vec<(String, Option<u64>)> {
        let items = p.items().into_iter().filter_map(|i| match i {
            Item::Assign { full, value, .. } => Some((full, value.word())),
            _ => None,
        });
        items.collect()
    }

    /// The assignments `off=` writes: those of `off` to 0, the others to 1.
    fn switches_off(off: &[&str]) -> Vec<(String, Option<u64>)> {
        let switches = crate::cli::passes::switches(&DEFAULT).into_iter();
        switches.map(|n| (format!("mba.use_{n}"), Some(u64::from(!off.contains(&n))))).collect()
    }

    /// Whether the pass `name` is off on this thread: its switch `mba.use_NAME` is 0.
    fn is_off(name: &str) -> bool {
        mba_var(&format!("use_{name}")) == 0
    }

    /// The value of variable `name` after the program `p`.
    fn after_entry(p: &Compiled, name: &str) -> u64 {
        let full = p.full_names(name).into_iter().find(|f| p.global(f).is_some());
        let g = p.global(&full.expect("a variable")).unwrap();
        after(p, || g.word())
    }

    #[test]
    fn top_level_assignments() {
        let p = Passes::parse("extra=5 split_runs=(extra + 1)*3 extra=6 off=relate,tfunc off+=simba off-=tfunc").unwrap();
        after(&p, || {
            assert!(is_off("relate") && is_off("simba") && !is_off("tfunc"));
            assert!(!is_off("semi_peel_shapes"), "off= turns every other pass on");
        });
        assert!(!is_off("relate") && mba_var("extra") == INF, "nothing leaks out of a run");
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        assert!(Passes::parse("extra=extra+1").unwrap_err().contains("extra = extra + 1 reads extra, the name it defines"));
        assert!(p.to_string().contains(" extra=5 split_runs=(extra + 1) * 3 extra=6 off=relate,tfunc off+=simba off-=tfunc "), "{p}");
        let p = Passes::parse("off-=semi_peel_shapes keep=0 prove_minimal=0 restarts=7 match_limit=9").unwrap();
        assert!(after(&p, || !is_off("semi_peel_shapes")));
        assert_eq!([after_entry(&p, "keep"), after_entry(&p, "prove_minimal"), after_entry(&p, "restarts")], [0, 0, 7]);
        assert_eq!([after_entry(&p, "match_limit"), after_entry(&p, "ban_length")], [9, 3]);
        let p = Passes::parse("off=").unwrap();
        assert_eq!(assigned(&p), switches_off(&[]));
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
        let unset = |p: &Compiled| {
            let all: Vec<&str> = DEFAULT.variables("mba");
            let inf = |n: &&str| matches!(mba_global(n).value(), Value::Word(INF));
            after(p, || all.into_iter().filter(inf).collect::<Vec<_>>())
        };
        assert_eq!(unset(&Passes::default()), ["restarts", "iter_limit", "time_limit"]);
        let (cli, _, _) = crate::cli::parse(&crate::Cli::default(), None).unwrap();
        assert_eq!(unset(&cli), ["time_limit"], "-m and -i set restarts and iter_limit");
        assert_eq!(mba_var("max_leaves"), INF, "outside a run every variable is inf");
    }

    #[test]
    fn caps_reject_larger_values() {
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
            crate::lang::run(&format!("(import \"mba\")\n{source}(parse num_type \"x - y\") | check_limits"), &crate::lang::Options::default()).err()
        };
        for (name, cap) in caps {
            let msg = format!("{name} is at most {cap}");
            assert!(include_str!("mba.pipe").contains(&format!("(assert ({name} <= {cap}) \"{msg}\")")), "{name}");
            assert_eq!(prepass(&format!("{name}={cap}")), None, "{name}");
            for bad in [(cap + 1).to_string(), "inf".into()] {
                let e = prepass(&format!("{name}={bad}"));
                assert_eq!(e.as_ref().map(|e| e.message()), Some(msg.as_str()), "{name}={bad}");
            }
        }
    }

    #[test]
    fn any_number_of_globals() {
        let dir = std::env::temp_dir().join(format!("eggy1-globals-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let f = dir.join("many.pipe");
        let mut text: String = (0..300).map(|i| format!("many_g{i} = {i}\n")).collect();
        text.push_str("(import \"mba\")\n(def (mba.prepass_steps g) g | (repeat (many_g299 - many_g298) rewrite) | (if many_g150 (lowbits lowbits_lims) id))\n");
        std::fs::write(&f, text).unwrap();
        let p = Passes::parse(&format!("file={}", f.display())).unwrap();
        std::fs::remove_dir_all(&dir).unwrap();
        assert_eq!([after_entry(&p, "many_g0"), after_entry(&p, "many_g150"), after_entry(&p, "many_g299")], [0, 150, 299]);
        let prepass = crate::lang::Fun::named(&p, "mba.prepass_steps");
        let r = after(&p, || prepass.call(Value::Seq(vec![x()]))).unwrap().into_elems();
        assert_eq!(crate::cand::Cand::from_ref(&r[0]).term().to_string(), crate::cand::Cand::from_ref(&x()).term().to_string());
    }

    #[test]
    fn time_limit_zero_is_a_deadline() {
        let at = |spec: &str| after(&Passes::parse(spec).unwrap(), || (mba_var("time_limit"), crate::lang::clock_ns()));
        assert_eq!(at("time_limit=inf").0, INF);
        let (deadline, now) = at("time_limit=0");
        assert!(deadline * 1_000_000 <= now, "0 is a deadline now");
        let (deadline, now) = at("time_limit=2000");
        assert!(deadline * 1_000_000 > now + 1_000_000_000 && deadline * 1_000_000 <= now + 2_000_000_000, "a deadline in ms of clock");
        assert_eq!(at("time_limit=1000 time_limit=inf").0, INF, "a later item wins");
    }

    #[test]
    fn spec_round_trip() {
        assert_eq!(Passes::parse("").unwrap(), Passes::default());
        let p = Passes::parse("pre-=halve_input,unified;polish=factor,push_not,factor extra=0 keep=3 prove_minimal=0").unwrap();
        assert!(after_entry(&p, "pre_unified") == 0 && after_entry(&p, "pre_halve_input") == 0 && after_entry(&p, "pre_no_wide") == 1);
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        assert_eq!(body(&p, "polish"), reread(&polish(&["factor", "push_not", "factor"])));
        let p = Passes::parse("pre=no_wide,unified pre+=halve_input pre-=unified").unwrap();
        let pre = DEFAULT.variables("mba").into_iter().filter_map(|n| n.strip_prefix("pre_"));
        let on: Vec<&str> = pre.filter(|n| after_entry(&p, &format!("pre_{n}")) == 1).collect();
        assert_eq!(on, ["no_wide", "halve_input"], "pre= turns the others off, pre+= and pre-= one each");
        assert!(p.to_string().contains(" pre_unified=1 pre_no_wide=1 pre_split_bits=0"), "{p}");
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        let d = Passes::default();
        assert_eq!(reread(&body(&d, "polish")), body(&d, "polish"));
        let p = Passes::parse("rewrite=(memo \"rewrite\" memo_key rewrites region_lims (regions rewrite (best 1 (simba simba_steps) (poly_mba poly_lims memo_key use_poly_masked rewrite simba_steps))))").unwrap();
        assert_eq!(body(&p, "rewrite"), "(memo \"rewrite\" memo_key rewrites region_lims (regions rewrite (best 1 (simba simba_steps) (poly_mba poly_lims memo_key use_poly_masked rewrite simba_steps))))");
        assert_eq!(reread(&body(&d, "simba")), body(&d, "simba"));
        let p = Passes::parse("(def (by_parts g) g | rewrite | (tfunc tfunc_lims)) simba=(best 1 (clustered wide_lims use_clustered by_parts) (semi_linear semi_lims semi_switches semi_leaves bit_split_budget rewrite))").unwrap();
        assert!(p.to_string().contains(" simba=(best 1 (clustered wide_lims use_clustered by_parts) (semi_linear semi_lims semi_switches semi_leaves bit_split_budget rewrite))"), "{p}");
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        let p = Passes::parse("(def (twice p g) g | p | p) (def (thrice p g) g | (twice p) | p) prepass=(thrice rewrite)").unwrap();
        assert!(p.to_string().contains(" (def (twice p g) g | p | p) (def (thrice p g) g | (twice p) | p) "), "a parameter whose type has a type variable is written without it: {p}");
        assert!(format!("{p:#}").contains("\n# (twice p:a->a g:a) a\n(def (twice p g) g | p | p)\n# (thrice p:a->a g:a) a\n"), "{p:#}");
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        let p = Passes::parse("off=semi_bit_split,relate").unwrap();
        assert_eq!(assigned(&p), switches_off(&["semi_bit_split", "relate"]));
        assert!(p.to_string().contains(" off=relate,semi_bit_split "), "{p}");
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        assert!(after(&p, || is_off("relate") && !is_off("simba")));
        assert!(!is_off("relate"));
        with_vars(&[("use_poly_mba", 0)], || assert!(is_off("poly_mba") && !is_off("lowbits")));
        assert!(!is_off("poly_mba"));
        let p = Passes::parse("prepass=use_lowbits = use_lowbits && !((else 0 (mul main)) < 1 && (else 0 (size main)) >= 10 || (else 0 (vars main)) >= 3) | (lowbits lowbits_lims)").unwrap();
        assert_eq!(body(&p, "prepass"), "use_lowbits = use_lowbits && !((else 0 (mul main)) < 1 && (else 0 (size main)) >= 10 || (else 0 (vars main)) >= 3) | (lowbits lowbits_lims)");
        let p = Passes::parse("schedule-=sat:analysis schedule+=once:simplify,sat:analysis match_limit=128").unwrap();
        assert_eq!(p.schedule.last(), Some(&(Step::Saturate, "analysis")));
        assert_eq!(p.schedule.len(), 7);
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        let p = Passes::parse("split_runs=4 poly_builds=64").unwrap();
        assert!(p.to_string().contains(" split_runs=4 poly_builds=64 "));
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        assert_eq!(mba_var("split_runs"), INF, "outside a run every variable is inf");
        let got = after(&p, || (mba_var("split_runs"), mba_var("poly_builds"), mba_var("split_depth")));
        assert_eq!(got, (4, 64, 2));
        assert_eq!(mba_var("split_runs"), INF);
        let p = Passes::parse("keep=1 pipeline=(lowbits lowbits_lims) | (best 2 rewrite (use_relate = 0 | use_tfunc = 0 | (rebuild rewrite))) | (repeat 3 (egglog \"round\" iter_limit match_limit ban_length trace)) | polish_factor extra=0").unwrap();
        assert_eq!(body(&p, "pipeline"), "(lowbits lowbits_lims) | (best 2 rewrite (use_relate = 0 | use_tfunc = 0 | (rebuild rewrite))) | (repeat 3 (egglog \"round\" iter_limit match_limit ban_length trace)) | polish_factor");
        assert_eq!((after_entry(&p, "keep"), after_entry(&p, "extra")), (1, 0));
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        let p = Passes::parse("pipeline=(repeat restarts (retry ((else 0 (mixed main)) && !(minimal minimal_lims)) (prepass prepass_steps) (egglog \"later\" iter_limit match_limit ban_length trace))) | (if !(else 0 (mixed main)) (tag \"t\" trace (polish polish_steps)) id)").unwrap();
        assert_eq!(body(&p, "pipeline"), "(repeat restarts (retry ((else 0 (mixed main)) && !(minimal minimal_lims)) (prepass prepass_steps) (egglog \"later\" iter_limit match_limit ban_length trace))) | (if !(else 0 (mixed main)) (tag \"t\" trace (polish polish_steps)) id)");
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        assert_eq!(reread(&body(&d, "pipeline")), body(&d, "pipeline"));
        assert_eq!(body(&Passes::parse(&format!("prepass={}", body(&d, "prepass"))).unwrap(), "prepass"), body(&d, "prepass"));
        assert_eq!(Passes::parse(&d.to_string()).unwrap(), d);
        assert_eq!(Passes::parse(&format!("{d:#}")).unwrap(), d);
        let p = Passes::parse("extra=0 prepass=(lowbits lowbits_lims) | (if (else 0 (mixed main)) rewrite id) # a comment\n| (polish polish_steps) keep=3;pipeline=(repeat 2 ((prepass prepass_steps) | (egglog \"round\" iter_limit match_limit ban_length trace)))").unwrap();
        assert_eq!((after_entry(&p, "extra"), after_entry(&p, "keep")), (0, 3));
        assert_eq!(body(&p, "prepass"), reread("(lowbits lowbits_lims) | (if (else 0 (mixed main)) rewrite id) | (polish polish_steps)"));
        let pipeline = "(repeat 2 ((prepass prepass_steps) | (egglog \"round\" iter_limit match_limit ban_length trace)))";
        assert_eq!(body(&p, "pipeline"), body(&Passes::parse(&format!("pipeline={pipeline}")).unwrap(), "pipeline"));
        assert_eq!(Passes::parse(&format!("{p:#}")).unwrap(), p);
        let p = Passes::parse("prepass=(scope (t = id | (rewrites = (counter unified_rewrites rewrites) | semi_leaves = 2 | rewrite) | (filter (size < (else 0 (size (main t))) || size <= (else 0 (size (main t))) * 3 / 4 && !tiny)) | (cand pre_halve_input \"halve_input\" t)))").unwrap();
        assert_eq!(body(&p, "prepass"), "(scope (t = id | (rewrites = (counter unified_rewrites rewrites) | semi_leaves = 2 | rewrite) | (filter (size < (else 0 (size (main t))) || size <= (else 0 (size (main t))) * 3 / 4 && !tiny)) | (cand pre_halve_input \"halve_input\" t)))");
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        assert_eq!(body(&d, "polish"), reread(&polish(&crate::linear_mba::POLISH.map(|(n, _)| n))));
        let p = Passes::parse("(def @inline (twice) (repeat 2 rewrite)) prepass=twice | (best 1 (twice | rewrite) (simba simba_steps)) pipeline=(repeat 1 (first_round (main | (prepass prepass_steps)) id)) | (polish polish_steps)").unwrap();
        assert_eq!(body(&p, "prepass"), "twice | (best 1 (twice | rewrite) (simba simba_steps))");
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
        assert_eq!(body(&p, "prepass"), "(lowbits lowbits_lims) | r2 | r3 | (repeat times rewrite)", "as the program writes it");
        assert!(p.to_string().contains(&format!(" file={} keep=3 ", f.display())), "{p}");
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        assert_eq!(Passes::parse(&format!("{p:#}")).unwrap(), p);
        let p = Passes::parse("mba.extra = 5 (def (mba.rewrite g) g | (lowbits lowbits_lims)) newvar = 3 (def (r4 g) g | (repeat newvar rewrite)) prepass=r4").unwrap();
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p, "{p}");
        let path = quoted(&f.display().to_string());
        let spec = format!("extra=2 (import @qualified {path}) rewrite=(best 1 a.r3 rewrite) (import {path})");
        let p = Passes::parse(&spec).unwrap();
        assert!(p.to_string().contains(&format!(" extra=2 (import @qualified {path}) file={} ", f.display())), "{p}");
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
        let mut prog = Program::new();
        prog.read("(import \"mba\")").unwrap();
        assert_eq!(prog.finish().unwrap().1, Vec::<String>::new(), "mba.pipe gives no warnings");
        let mut prog = Program::named("mba");
        let (defs, _externs) = include_str!("mba.pipe").split_once("# The built-in functions of the library").unwrap();
        prog.read(defs).unwrap();
        let unused: Vec<String> = prog.finish().unwrap().1.into_iter().filter(|w| w.contains("never used")).collect();
        assert_eq!(unused, ["(def (simplify) ...) is never used: it runs only where a later item calls it"], "mba.pipe uses its definitions but the one a program calls");
        let p = Passes::parse("prepass=rewrite | time_limit = 500 | (relate relate_lims memo_key rewrite) | time_limit = (else 0 (size main))-1 * 2 | (tfunc tfunc_lims) | time_limit = inf | (lowbits lowbits_lims)").unwrap();
        assert_eq!(body(&p, "prepass"), "rewrite | time_limit = 500 | (relate relate_lims memo_key rewrite) | time_limit = (else 0 (size main)) - 1 * 2 | (tfunc tfunc_lims) | time_limit = inf | (lowbits lowbits_lims)");
        assert_eq!(p, Passes::parse(&body(&p, "prepass").replace("rewrite |", "prepass=rewrite |")).unwrap());
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        let flat = Passes::parse("(def @inline (g) (relate relate_lims memo_key rewrite) | (tfunc tfunc_lims)) (def @inline (h) ((relate relate_lims memo_key rewrite) | (tfunc tfunc_lims))) prepass=(lowbits lowbits_lims) | g | (finish rewrite) rewrite=(lowbits lowbits_lims) | h | (finish rewrite)").unwrap();
        assert_eq!((body(&flat, "prepass"), body(&flat, "rewrite")), ("(lowbits lowbits_lims) | g | (finish rewrite)".into(), "(lowbits lowbits_lims) | h | (finish rewrite)".into()), "@inline calls as written");
        let p = Passes::parse("prepass=use_relate = 0 | use_tfunc = 0 | rewrite time_limit=500").unwrap();
        assert_eq!(body(&p, "prepass"), "use_relate = 0 | use_tfunc = 0 | rewrite");
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        with_vars(&[("use_relate", 0)], || {
            assert!(is_off("relate") && after(&Passes::default(), || !is_off("relate")), "a program defines the switches anew");
        });
        assert!(!is_off("relate"));
    }

    #[test]
    fn assignment_items_and_warnings() {
        let p = Passes::parse("prepass=(lowbits lowbits_lims) | split_runs=4 | rewrite").unwrap();
        assert_eq!(body(&p, "prepass"), "(lowbits lowbits_lims) | split_runs = 4 | rewrite");
        let steps = p.items().into_iter().filter(|i| matches!(i, Item::Assign { .. } | Item::Statement(_)));
        assert_eq!(steps.count(), 0, "an assignment after | stays in the pipeline");
        let p = Passes::parse("prepass=(lowbits lowbits_lims) split_runs=4").unwrap();
        assert_eq!((body(&p, "prepass").as_str(), after_entry(&p, "split_runs")), ("(lowbits lowbits_lims)", 4));
        let p = Passes::parse("prepass=(lowbits lowbits_lims) | split_runs = (else 0 (vars main)) * 2 | rewrite extra=0").unwrap();
        assert_eq!((body(&p, "prepass").as_str(), after_entry(&p, "extra")), ("(lowbits lowbits_lims) | split_runs = (else 0 (vars main)) * 2 | rewrite", 0));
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
        let d = Passes::default();
        for (name, def) in PIPELINES {
            let short = Passes::parse(&format!("{name}=(lowbits lowbits_lims) | (tfunc tfunc_lims)")).unwrap();
            assert_eq!(Passes::parse(&format!("(def ({def} g) g | (lowbits lowbits_lims) | (tfunc tfunc_lims))")).unwrap(), short, "{name}");
            assert_eq!(crate::cli::passes::translate(&format!("{name}=rewrite")).unwrap().0, format!("(def ({def} g) g | rewrite)\n"), "{name}");
            assert_ne!(short, d);
        }
        let (source, _) = crate::cli::passes::translate("(def (g h) h | rewrite) prepass=g | (repeat 2 g)").unwrap();
        assert!(source.ends_with("(def (mba.prepass_steps g1) g1 | g | (repeat 2 g))\n"), "the last parameter is named apart from the names the program writes: {source}");
        assert_eq!(body(&Passes::parse("polish=factor,push_not").unwrap(), "polish"), reread(&polish(&["factor", "push_not"])));
        let p = Passes::parse("(def (twice g) g | rewrite | rewrite) (def (more g) g | twice | (relate relate_lims memo_key rewrite)) prepass=(lowbits lowbits_lims) | more | twice").unwrap();
        let defs = p.items().into_iter().filter(|i| matches!(i, Item::Def { .. })).count();
        assert_eq!(defs, 2, "twice and more");
        assert_eq!(body(&p, "prepass"), "(lowbits lowbits_lims) | more | twice");
        assert_eq!(p.def_body("program.more").unwrap().text(), "twice | (relate relate_lims memo_key rewrite)");
        assert!(p.to_string().contains(" (def (twice g:[term]) g | rewrite | rewrite) (def (more g:[term]) g | twice | (relate relate_lims memo_key rewrite)) pipeline="), "{p}");
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        assert!(format!("{p:#}").contains("\n# (twice g:[term]) [term]\n(def (twice g:[term]) g | rewrite | rewrite)\n"));
        assert_eq!(Passes::parse(&format!("{p:#}")).unwrap(), p);
        assert_eq!(Passes::parse("(def @inline (g) (relate relate_lims memo_key rewrite) | (tfunc tfunc_lims)) prepass=(lowbits lowbits_lims) | g").unwrap(), Passes::parse("(def @inline (g) (relate relate_lims memo_key rewrite) | (tfunc tfunc_lims)) prepass=(lowbits lowbits_lims) | g").unwrap());
    }

    #[test]
    fn explicit_parameters() {
        let spec = "(def (f p:[term]->[term] g:[term]) g | p) (def (twice p g:[term]) (p (p g))) (def (big k g:[term]) (else 0 (size (main g))) > k) prepass=(f rewrite) | t = id | u = (twice (relate relate_lims memo_key rewrite) t) | (if (big 3) u id)";
        let p = Passes::parse(spec).unwrap();
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        assert_eq!(Passes::parse(&format!("{p:#}")).unwrap(), p);
        assert!(p.to_string().contains("(def (big k:num g:[term]) (else 0 (size (main g))) > k)"), "{p}");
    }

    #[test]
    fn pipelines_that_give_a_number() {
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
        let spec = "(def (try_without p g) g | (best 1 p (use_relate = 0 | p))) (def (hold r:[term] p:[term]->[term] g) g | p | (union id r)) prepass=(try_without rewrite) | t = id | (hold t ((lowbits lowbits_lims) | rewrite))";
        let p = Passes::parse(spec).unwrap();
        assert_eq!(body(&p, "prepass"), "(try_without rewrite) | t = id | (hold t ((lowbits lowbits_lims) | rewrite))");
        assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
        assert!(format!("{p:#}").contains("
# (hold r:[term] p:[term]->[term] g:[term]) [term]
(def (hold r:[term] p:[term]->[term] g:[term]) g | p | (union id r))
"), "{p:#}");
        assert_eq!(Passes::parse(&format!("{p:#}")).unwrap(), p);
        let inline = Passes::parse("(def @inline (g r:[term] p:[term]->[term]) p | r) prepass=(t = id) | (g t rewrite) | u = id | (g u (if ((else 0 (size main)) > 1) id id))").unwrap();
        assert_eq!(body(&inline, "prepass"), "t = id | (g t rewrite) | u = id | (g u (if ((else 0 (size main)) > 1) id id))", "an @inline call as written");
    }

    #[test]
    fn numeric_parameters() {
        let spec = "(def (with_budget n p:[term]->[term] x) x | rewrites = (counter n rewrites) | p) (def (if_small k p x) x | (if ((else 0 (size main)) <= k) p id)) (def (gq q:[term]->[term] x) x | q | rewrite)             (def (f n x) x | (if_small (n * 2) (gq ((filter (size <= n)) | (with_budget (n + 1) rewrite)))))             (def @inline (lim n p:[term]->[term]) split_runs = n | p) (def @inline (lim2 n p:[term]->[term]) (split_runs = n | p))             prepass=(f 3) | (lim inf id) | (lim2 ((else 0 (size main)) - 1) (with_budget 8 rewrite))";
        let p = Passes::parse(spec).unwrap();
        assert_eq!(body(&p, "prepass"), "(f 3) | (lim inf id) | (lim2 ((else 0 (size main)) - 1) (with_budget 8 rewrite))");
        assert!(p.to_string().contains(" (def @inline (lim n p:[term]->[term]) split_runs = n | p) (def @inline (lim2 n p:[term]->[term]) split_runs = n | p) "), "{p}");
        assert_eq!(Passes::parse(&p.to_string()).unwrap_or_else(|e| panic!("{e}: {p}")), p);
        assert_eq!(Passes::parse(&format!("{p:#}")).unwrap(), p);
    }
}
