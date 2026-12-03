use super::{elems, value, written_list};
use crate::cand::Cand;
use tenon_lang::RepRef;
use crate::passes::{DEFAULT, Passes, after, mba_var, with_vars};

#[test]
fn print_and_assert_read_back() {
    let p = Passes::parse("prepass=all_of | (print \"a \\\"b\\\" c\" 1) | (assert 1 \"x;y z\")").unwrap();
    assert_eq!(p.def_body("mba.prepass_steps").unwrap().text(), "all_of | (print \"a \\\"b\\\" c\" 1) | (assert 1 \"x;y z\")");
    assert_eq!(Passes::parse(&p.to_string()).unwrap(), p, "strings are written back as read");
    assert_eq!(written_list("n = (on_main 0 size) | (print n rewrite)").unwrap(), "n = (on_main 0 size) | (print n rewrite)");
}

#[test]
fn time_limit_ends_with_its_sequence() {
    let v = value("inner = (time_limit = 0 | x = (time_limit = inf | past) | (past, x, past))\n(inner, past)");
    assert_eq!(v.unwrap().as_deref(), Some("((1, 0, 1), 0)"), "the innermost binding is in force, and ends with its sequence");
}

#[test]
fn switches_reach_the_runs_started_inside() {
    let is_off = |name: &str| mba_var(&format!("use_{name}")) == 0;
    let v = value("inner = (use_tfunc = 0 | (use_tfunc, use_relate))\n(inner, use_tfunc)");
    assert_eq!(v.unwrap().as_deref(), Some("((0, 1), 1)"), "an assignment binds for the steps after it, to the end of its sequence");
    after(&DEFAULT, || {
        with_vars(&[("use_relate", 0)], || {
            assert!(is_off("relate"));
            assert!(after(&DEFAULT, || !is_off("relate") && !is_off("tfunc")), "a program started here defines them as mba.tn does");
            assert!(is_off("relate"));
        });
        assert!(!is_off("relate"));
    });
}

/// The origins of the terms `(parse "u32" "x - y") | P` gives, `P` a pipeline on a list.
fn origins(p: &str) -> Vec<String> {
    let out = elems(&format!("(parse \"u32\" \"x - y\") | (all_of | {p})"));
    out.iter().map(|c| Cand::from_ref(c).origin.to_string()).collect()
}

#[test]
fn cand_is_defined_in_the_language() {
    assert_eq!(origins("(cand pre_unified \"unified\" rewrite)"), ["unified"]);
    assert!(origins("pre_unified = 0 | (cand pre_unified \"unified\" (print 1))").is_empty(), "a switch at 0 gives none");
    assert_eq!(origins("(cand 1 \"first\" id) | (origin \"second\" id)"), ["second"]);
    for off in ["1", "0"] {
        assert_eq!(origins(&format!("pre_unified = {off} | time_limit = 0 | (cand pre_unified \"unified\" empty)")), ["input"], "skipped past the time limit, as a step");
    }
    let p = Passes::parse("pre=no_wide").unwrap();
    let on = |n: &str| after(&p, || mba_var(n));
    assert_eq!((on("pre_unified"), on("pre_no_wide"), on("pre_halve_input")), (0, 1, 0), "pre= is an assignment to the pre_ switches");
}

#[test]
fn run_settings_come_from_the_command_line() {
    let extra = || mba_var("extra");
    assert_eq!(after(&Passes::parse("extra=0").unwrap(), extra), 0);
    assert_eq!(extra(), tenon_lang::INF, "the bindings of the program end with it");
    let mut cli = crate::Cli { max_restarts: 4, iter_limit: 7, ..Default::default() };
    let counts = |cli: &crate::Cli| after(&crate::cli::parse(cli, None).unwrap().0, || (mba_var("restarts"), mba_var("iter_limit"), extra()));
    assert_eq!(counts(&cli), (4, 7, 2));
    cli.passes = "extra=9 restarts=3".into();
    assert_eq!(counts(&cli), (3, 7, 9), "--passes items replace the definitions of -m and mba.tn");
    cli.passes = String::new();
    assert_eq!(counts(&cli), (4, 7, 2), "nothing leaks between programs");
}

#[test]
fn restarts_less_one_counts_the_later_rounds() {
    let rounds = |m: usize| {
        let cli = crate::Cli { max_restarts: m, ..Default::default() };
        let (p, _, _) = crate::cli::parse(&cli, Some("restarts - 1\n")).unwrap();
        match p.execute(&tenon_lang::Options::default()).unwrap().value {
            Some(tenon_lang::Value::Word(n)) => n,
            _ => panic!("not a number"),
        }
    };
    for m in [0, 1, 2, 5] {
        assert_eq!(rounds(m), (m.max(1) - 1) as u64, "-m {m}: the later rounds, as when restarts read as -m less 1");
    }
}

#[test]
fn steps_past_the_limit_are_counted() {
    let skipped = |s: &str| tenon_lang::run(&format!("(import \"mba\")\n{s}"), &tenon_lang::Options::default()).map(|_| crate::builtin_passes::skips()).unwrap();
    assert_eq!(skipped("(parse num_type \"x\") | rewrite | (time_limit = 0 | all_of)"), 0, "a step past the limit that is no mba built-in runs");
    assert_eq!(skipped("(parse num_type \"x\") | time_limit = 0 | rewrite | rewrite"), 2, "each step skipped past the limit counts");
    assert_eq!(skipped("(parse num_type \"x\") | (time_limit = 0 | rewrite)"), 1, "a program counts the steps it skipped");
    assert_eq!(skipped("(parse num_type \"x\") | rewrite"), 0, "and starts with none");
}

#[test]
fn a_name_parameter_names_the_origin() {
    let out = elems("(def (named n p g) g | (tag n trace p))\n(parse \"u32\" \"(x | y) - (x & y)\") | (named \"mine\" rewrite)");
    assert_eq!(Cand::from_ref(&out[0]).origin, "mine", "a name parameter as a stats name");
}

#[test]
fn locals_and_function_values_read_back() {
    let p = Passes::parse("prepass=n = (on_main 0 size) * 2 | f:term->num = (size <= n) | (repeat n (filter f))").unwrap();
    assert_eq!(p.def_body("mba.prepass_steps").unwrap().text(), "n = (on_main 0 size) * 2 | f:term->num = size <= n | (repeat n (filter f))");
    assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
    let spec = "(def (pick pred t) t | (if ((pred t) > 5) rewrite id)) (def (under k t) (size t) <= k) (def (each f:term->term g:[term]) g | f) (def (keep_if pred g:[term]) g | (filter pred)) prepass=f:term->num = (size <= 5) | g:term->term = (rewrite_top rewrite) | (each g) | (keep_if f) | (filter (under 5)) | (pick (on_main 0 size))";
    let p = Passes::parse(spec).unwrap();
    assert_eq!(Passes::parse(&p.to_string()).unwrap(), p, "{p}");
}

#[test]
fn time_limit_skips_only_mba_built_ins() {
    let steps = "x = (parse \"u32\" \"(x | y) - (x & y)\") | a = (x | rewrite) | time_limit = 0 | b = (x | rewrite) | c = (x | (t = all_of) | empty | t | (filter 1)) | d = (x | time_limit = inf | rewrite) | e = (x | rewrite) | time_limit = inf | f = (x | rewrite) | (a, b, c, d, e, f)";
    let v = value(&format!("({steps})")).unwrap().unwrap();
    let (rewritten, input) = ("[(x ^ y)]", "[((x | y) - (x & y))]");
    let want = [rewritten, input, input, rewritten, input, rewritten].join(", ");
    assert_eq!(v, format!("({want})"), "work past the limit is skipped, other functions still run, an inner clear holds in its sequence and the outer limit after it");
}
