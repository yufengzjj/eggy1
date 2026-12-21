//! Helpers of the tests: the program `(import mba)`, the default passes, read once, other
//! programs after it, and code run after them.

use tenon_lang::{Compiled, Program};

/// The program `(import mba)`, the default passes, read and checked.
pub(crate) static DEFAULT: std::sync::LazyLock<Compiled> = std::sync::LazyLock::new(|| {
    crate::install();
    let mut prog = Program::new();
    prog.read("(import mba)").unwrap_or_else(|e| panic!("src/{e}"));
    prog.finish().unwrap_or_else(|e| panic!("src/mba.tn: {e}")).0
});

/// The program `source` after `(import mba)`, read and checked.
pub(crate) fn read(source: &str) -> Result<Compiled, String> {
    crate::install();
    let mut prog = Program::new();
    prog.read(format!("(import mba)\n{source}")).map_err(|e| e.report())?;
    prog.finish().map(|(c, _)| c).map_err(|e| e.report())
}

/// `f` after the program `p`, in its outermost scope.
pub(crate) fn after<R>(p: &Compiled, f: impl FnOnce() -> R) -> R {
    let ran = tenon_lang::execute_then(p, &tenon_lang::Options::default(), f);
    ran.unwrap_or_else(|e| panic!("{e}")).1
}

/// `f` after the program `(import mba)`, for code called outside any pipeline.
pub(crate) fn in_default_run<R>(f: impl FnOnce() -> R) -> R {
    after(&DEFAULT, f)
}

/// The variable `mba.NAME`.
fn mba_global(name: &str) -> tenon_lang::Global {
    DEFAULT.global(&format!("mba.{name}")).expect("a variable of mba")
}

/// The number the variable `mba.NAME` holds on this thread, `None` outside a run.
pub(crate) fn mba_var(name: &str) -> Option<i64> {
    mba_global(name).word().map(|w| w as i64)
}

/// `f` with the variable `mba.NAME` holding `v`, as `(NAME = V |> f)` would run it.
pub(crate) fn with_value<R>(name: &str, v: tenon_lang::Value, f: impl FnOnce() -> R) -> R {
    mba_global(name).with(v, f)
}

/// `with_value` of each of the numbers `vars` gives.
pub(crate) fn with_vars<R>(vars: &[(&str, u64)], f: impl FnOnce() -> R) -> R {
    match vars.split_first() {
        None => f(),
        Some(((n, v), rest)) => with_value(n, tenon_lang::Value::Word(*v), || with_vars(rest, f)),
    }
}

mod tests {
    use super::*;
    use crate::UNLIMITED;
    use tenon_lang::{RepRef, Value};

    fn x() -> Value {
        tenon_lang::Rep::into_value(crate::cand::Cand::new("(Sub (Var \"x\") (Var \"y\"))", "input", crate::cand::TermType::new(64, None)))
    }

    /// Whether the pass `name` is off on this thread: its switch `mba.use_NAME` is 0.
    fn is_off(name: &str) -> bool {
        mba_var(&format!("use_{name}")) == Some(0)
    }

    /// The value of variable `name` after the program `p`.
    fn after_entry(p: &Compiled, name: &str) -> u64 {
        let full = p.full_names(name).into_iter().find(|f| p.global(f).is_some());
        let g = p.global(&full.expect("a variable")).unwrap();
        after(p, || g.word()).expect("a number")
    }

    /// The program the command line `cli` writes, without a statement.
    fn command(cli: &crate::Cli) -> Compiled {
        crate::cli::parse(cli, None).unwrap().0
    }

    #[test]
    fn definitions_replace_those_of_mba() {
        let p = read("mba.extra = 5\nmba.use_relate = 0\nmba.use_simba = 0").unwrap();
        after(&p, || {
            assert!(is_off("relate") && is_off("simba") && !is_off("tfunc"));
            assert!(is_off("semi_peel_shapes"), "a switch not defined again keeps its value in mba.tn");
        });
        assert_eq!(after_entry(&p, "extra"), 5);
        assert!(!is_off("relate") && mba_var("extra").is_none(), "nothing leaks out of a run");
        assert!(read("mba.extra = extra + 1").unwrap_err().contains("extra = extra + 1 reads extra, the name it defines"));
        let p = read("mba.keep = 0\nmba.prove_minimal = 0\nmba.restarts = 7\nmba.match_limit = 9").unwrap();
        assert_eq!([after_entry(&p, "keep"), after_entry(&p, "prove_minimal"), after_entry(&p, "restarts")], [0, 0, 7]);
        assert_eq!([after_entry(&p, "match_limit"), after_entry(&p, "ban_length")], [9, 3]);
        let cli = crate::Cli { max_restarts: 5, iter_limit: 3, program: Some("mba.iter_limit = 6".into()), ..Default::default() };
        let p = command(&cli);
        assert_eq!((after_entry(&p, "restarts"), after_entry(&p, "iter_limit")), (5, 6), "a --program item replaces the definition -i writes");
    }

    #[test]
    fn default_pipe_assigns_every_variable() {
        let unset = |p: &Compiled| {
            let all: Vec<&str> = DEFAULT.variables("mba");
            let unlimited = |n: &&str| matches!(mba_global(n).value(), Value::Word(w) if w as i64 == UNLIMITED);
            after(p, || all.into_iter().filter(unlimited).collect::<Vec<_>>())
        };
        assert_eq!(unset(&DEFAULT), ["restarts", "iter_limit", "time_limit"]);
        assert_eq!(unset(&command(&crate::Cli::default())), ["time_limit"], "-m and -i set restarts and iter_limit");
        assert_eq!(mba_var("max_leaves"), None, "outside a run no variable holds a value");
    }

    #[test]
    fn caps_reject_larger_values() {
        assert_eq!(after_entry(&read("mba.max_leaves = 5\nmba.max_wide_leaves = 64").unwrap(), "max_leaves"), 5);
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
        let checked = |name: &str, value: &str| {
            tenon_lang::run(format!("(import mba)\nmba.{name} = {value}\n(parse num_type \"x - y\") |> check_limits"), &tenon_lang::Options::default()).err()
        };
        for (name, cap) in caps {
            let msg = format!("{name} is at most {cap}");
            assert!(include_str!("mba.tn").contains(&format!("(assert ({name} <= {cap}) \"{msg}\")")), "{name}");
            assert_eq!(checked(name, &cap.to_string()), None, "{name}");
            for bad in [(cap + 1).to_string(), "unlimited".into()] {
                let e = checked(name, &bad);
                assert_eq!(e.as_ref().map(|e| e.message()), Some(msg.as_str()), "{name} = {bad}");
            }
        }
    }

    #[test]
    fn any_number_of_globals() {
        let mut text: String = (0..300).map(|i| format!("many_g{i} = {i}\n")).collect();
        text.push_str("(def (mba.prepass_steps g) g |> (repeat (many_g299 - many_g298) rewrite) |> (if many_g150 (lowbits lowbits_lims) id))\n");
        let p = read(&text).unwrap();
        assert_eq!([after_entry(&p, "many_g0"), after_entry(&p, "many_g150"), after_entry(&p, "many_g299")], [0, 150, 299]);
        let prepass = "mba.prepass_steps";
        let r = crate::builtin_passes::with_fns_in(&p, [prepass, prepass], |s| s[0].call(tenon_lang::Rep::into_value(tenon_std::List(vec![x()])))).unwrap();
        let r = tenon_std::List::of_value(&r).expect("a list");
        assert_eq!(crate::cand::Cand::from_ref(&r[0]).term().to_string(), crate::cand::Cand::from_ref(&x()).term().to_string());
    }

    #[test]
    fn time_limit_zero_is_a_deadline() {
        let at = |cli: crate::Cli| after(&command(&cli), || (mba_var("time_limit").expect("a number"), crate::builtin_passes::clock_ns() as i64));
        let limit = |ms: i64| crate::Cli { time_limit: Some(ms), ..Default::default() };
        assert_eq!(at(limit(UNLIMITED)).0, UNLIMITED);
        let (deadline, now) = at(limit(0));
        assert!(deadline * 1_000_000 <= now, "0 is a deadline now");
        let (deadline, now) = at(limit(2000));
        assert!(deadline * 1_000_000 > now + 1_000_000_000 && deadline * 1_000_000 <= now + 2_000_000_000, "a deadline in ms of clock");
        let replaced = crate::Cli { program: Some("mba.time_limit = unlimited".into()), ..limit(1000) };
        assert_eq!(at(replaced).0, UNLIMITED, "a --program definition replaces the one of --time-limit");
    }

    #[test]
    fn mba_tn_gives_no_warnings() {
        let mut prog = Program::new();
        prog.read("(import mba)").unwrap();
        assert_eq!(prog.finish().unwrap().1, Vec::<String>::new(), "mba.tn gives no warnings");
        let mut prog = Program::new();
        let (defs, _externs) = include_str!("mba.tn").split_once("# The built-in functions of the library").unwrap();
        let own = |l: &&str| !l.starts_with("(import") && !l.contains("@junction") && !l.contains("@convert");
        let defs: String = defs.lines().filter(own).map(|l| format!("{l}\n")).collect();
        prog.read(format!("(import mba)\n{defs}")).unwrap();
        let unused: Vec<String> = prog.finish().unwrap().1.into_iter().filter(|w| w.contains("never used")).collect();
        assert_eq!(unused, ["(def (simplify g) ...) is never used: it runs only where a later item calls it"], "mba.tn uses its definitions but the one a program calls");
        let (_, warnings) = crate::cli::parse(&crate::Cli::default(), Some(crate::cli::statement("x"))).unwrap();
        assert_eq!(warnings, Vec::<String>::new(), "nor does the program of the command line");
    }

    #[test]
    fn switches_are_variables() {
        with_vars(&[("use_poly_mba", 0)], || assert!(is_off("poly_mba") && !is_off("lowbits")));
        assert!(!is_off("poly_mba"));
        with_vars(&[("use_relate", 0)], || {
            assert!(is_off("relate") && after(&DEFAULT, || !is_off("relate")), "a program defines the switches anew");
        });
        assert!(!is_off("relate"));
        let p = read("mba.use_relate = 0").unwrap();
        assert!(after(&p, || is_off("relate") && !is_off("simba")));
        assert!(!is_off("relate"));
    }

    #[test]
    fn definitions_check() {
        let p = read("(def (twice g) g |> rewrite |> rewrite)\n(def (more g) g |> twice |> (relate relate_lims memo_key rewrite))\n(def (mba.prepass_steps g) g |> (lowbits lowbits_lims) |> more |> twice)").unwrap();
        assert_eq!(p.signature("more").as_deref(), Some("(more g:[term]) [term]"));
        let p = read("(def (f p:[term]->[term] g:[term]) g |> p)\n(def (twice p g:[term]) (p (p g)))\n(def (big k g:[term]) (on_main 0 size g) > k)\n(def (mba.prepass_steps g0) g0 |> (f rewrite) |> t = all_of |> u = (twice (relate relate_lims memo_key rewrite) t) |> (if (big 3) u id))").unwrap();
        assert_eq!(p.signature("big").as_deref(), Some("(big k:num g:[term]) num"));
        assert_eq!(p.signature("twice").as_deref(), Some("(twice p:[term]->[term] g:[term]) [term]"));
        for source in [
            "(def (f g) g |> rewrite |> (on_main 0 size))\n(def (h g:[term]) g |> (lowbits lowbits_lims) |> (on_main 0 size) > 3)\n(def @inline (k p:[term]->[term] g:[term]) g |> p |> (union id g))\n(def (mba.prepass_steps g0) g0 |> split_runs = (rewrite |> (on_main 0 size)) |> n = (t = rewrite |> (on_main 0 size)) |> (if (n < f) (k (t |> rewrite)) id) |> (filter (h ((lowbits lowbits_lims) |> unshift))))",
            "(def (try_without p g) g |> (best 1 p (use_relate = 0 |> p)))\n(def (hold r:[term] p:[term]->[term] g) g |> p |> (union id r))\n(def (mba.prepass_steps g0) g0 |> (try_without rewrite) |> t = all_of |> (hold t ((lowbits lowbits_lims) |> rewrite)))",
            "(def @inline (g r:[term] p:[term]->[term]) p |> r)\n(def (mba.prepass_steps g0) g0 |> (t = all_of) |> (g t rewrite) |> u = all_of |> (g u (if ((on_main 0 size) > 1) id id)))",
            "(def (with_budget n p:[term]->[term] x) x |> rewrites = (counter n rewrites) |> p)\n(def (if_small k p x) x |> (if ((on_main 0 size) <= k) p id))\n(def (gq q:[term]->[term] x) x |> q |> rewrite)\n(def (f n x) x |> (if_small (n * 2) (gq ((filter (size <= n)) |> (with_budget (n + 1) rewrite)))))\n(def @inline (lim n p:[term]->[term]) split_runs = n |> p)\n(def (mba.prepass_steps g0) g0 |> (f 3) |> (lim unlimited id) |> (lim ((on_main 0 size) - 1) (with_budget 8 rewrite)))",
            "(def (mba.pipeline g) g |> (lowbits lowbits_lims) |> (best 2 rewrite (use_relate = 0 |> use_tfunc = 0 |> (rebuild rewrite))) |> (repeat 3 (egglog \"round\" iter_limit match_limit ban_length trace)) |> polish_factor)",
            "(def (mba.prepass_steps g) g |> rewrite |> time_limit = 500 |> (relate relate_lims memo_key rewrite) |> time_limit = (on_main 0 size) - 1 * 2 |> (tfunc tfunc_lims) |> time_limit = unlimited |> (lowbits lowbits_lims))",
        ] {
            read(source).unwrap_or_else(|e| panic!("{source}: {e}"));
        }
    }
}
