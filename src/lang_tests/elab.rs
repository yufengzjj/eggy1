use super::{probe_on, same, written};
use crate::passes::Passes;

#[test]
fn defaults_read_back() {
    let d = Passes::default();
    for name in ["pipeline", "prepass", "polish", "rewrite", "simba"] {
        let (_, def) = crate::cli::passes::PIPELINES.iter().find(|(n, _)| *n == name).unwrap();
        let body = d.def_body(def).unwrap_or_else(|| panic!("no {def}"));
        for s in [body.text(), body.pretty()] {
            assert_eq!(Passes::parse(&format!("{name}={s}")).unwrap(), d, "{s}");
        }
    }
}

#[test]
fn number_pipelines_and_explicit_values() {
    assert_eq!(written("(if ((unshift | size) > 3) id id)").unwrap(), "(if ((unshift | size) > 3) id id)");
    same("(if (mixed (unshift)) id id)", "(if (mixed unshift) id id)");
    for s in ["(if (((lowbits lowbits_lims) | size) > 3) id id)", "(if (rewrite | (minimal minimal_lims)) id id)", "(if (on_main 0 size) id id)", "(prepass id)"] {
        assert_eq!(written(s).unwrap(), s, "{s}");
    }
    for s in ["g = all_of | (if (on_main 0 mixed g) id id)", "g = all_of | (if ((on_main 0 mixed g) + (minimal minimal_lims g)) id id)", "g = all_of | (if (same (main g) main) id id)", "g = all_of | (if (same main (main g)) id id)", "(filter (same main))"] {
        assert_eq!(written(s).unwrap(), s, "{s}");
    }
}

#[test]
fn forms_and_conditions() {
    same("(lowbits lowbits_lims) | rewrite | (tfunc tfunc_lims)", "((lowbits lowbits_lims) | rewrite | (tfunc tfunc_lims))");
    same("(if (on_main 0 mixed) rewrite (union id) all_of)", "(if (on_main 0 mixed) rewrite (union id) all_of)");
    same("(if (!(minimal minimal_lims) || (on_main 0 tiny)) (rewrite | (tfunc tfunc_lims)) (union id) all_of)", "(if (!(minimal minimal_lims) || ((on_main 0 tiny))) (rewrite | (tfunc tfunc_lims)) (union id) all_of)");
    same("use_lowbits = 0 | use_relate = 0", "(use_lowbits = 0) | (use_relate = 0)");
    same("(repeat restarts (prepass prepass_steps) | (egglog \"round\" iter_limit match_limit ban_length trace))", "((repeat restarts (prepass prepass_steps)) | (egglog \"round\" iter_limit match_limit ban_length trace))");
    same("# comment\n(best 2 rewrite (scope (map unshift))) # more", "(best 2 rewrite (scope (map unshift)))");
    let list = |a: &str, b: &str| assert_eq!(written(a).unwrap(), written(b).unwrap(), "{a}");
    list("(filter (mul >= 4 && vars < 3))", "(filter ((mul >= 4) && (vars < 3)))");
    list("f = all_of | r = all_of | (filter (size > (on_main 0 size f) * 3/4 || (same (main r))))", "f = all_of | r = all_of | (filter ((size > (((on_main 0 size f) * 3) / 4)) || (same (main r))))");
    for ok in [
        "(if !((minimal minimal_lims) && (on_main 0 tiny)) id id)",
        "(repeat (restarts - 1) (prepass prepass_steps))",
        "(best (keep + 1) id)",
        "(if ((on_main inf size) < split_size) id id)",
        "(repeat_smaller (2 * 4) id)",
        "(if (on_main 0 mul) id id)",
        "(repeat (on_main 0 mixed) id)",
        "(if (((on_main 0 mul) >= 4) + 1) id id)",
        "(best ((on_main 0 size) > 3) id)",
        "(if (inf > (on_main 0 size)) id id)",
        "(repeat (time_limit / 2 - ((on_main 0 mul) < 1)) id)",
        "(if !((on_main 0 mul) < 1 || (on_main 0 tiny)) id id)",
        "(repeat (2 * (keep + 1)) id)",
    ] {
        written(ok).unwrap_or_else(|e| panic!("{ok}: {e}"));
    }
    for ok in ["(filter (any (mul >= 2)))", "t = all_of | (filter (all !tiny && size * 2 + 1 <= (on_main 0 size t) - vars))", "r = all_of | (filter !(same (main r)))", "(filter (mul + tiny))"] {
        written(ok).unwrap_or_else(|e| panic!("{ok}: {e}"));
    }
    assert_eq!(written("(if !((on_main 0 mul) < 1 || (on_main 0 tiny)) id id)").unwrap(), "(if !((on_main 0 mul) < 1 || (on_main 0 tiny)) id id)");
    assert_eq!(written("(repeat (2 * (keep + 1)) id)").unwrap(), "(repeat (2 * (keep + 1)) id)");
}

#[test]
fn numbers_and_hyphens() {
    same("id | split_runs = size-mul", "id | split_runs = (size - mul)");
    same("id | (if (restarts-1 > size-mul) id id)", "id | (if (restarts - 1 > size - mul) id id)");
    for ok in ["(if 1 empty rewrite all_of)", "(if (1 && (on_main 0 mixed)) id id)"] {
        written(ok).unwrap_or_else(|e| panic!("{ok}: {e}"));
    }
    for ok in ["(filter !0)", "(if (any 1) empty rewrite all_of)"] {
        written(ok).unwrap_or_else(|e| panic!("{ok}: {e}"));
    }
    assert_eq!(written("(if 1 empty distinct all_of)").unwrap(), "(if 1 empty distinct all_of)");
    assert_eq!(written("(if 1 empty rewrite all_of)").unwrap(), "(if 1 empty rewrite all_of)");
}

#[test]
fn assignments() {
    same("split_runs=4 | rewrite", "split_runs = 4 | rewrite");
    same("(split_runs=4)", "split_runs   =   4");
    same("split_runs = vars * 2 + 1 | (split_bits split_lims rewrite)", "split_runs = ((vars * 2) + 1) | (split_bits split_lims rewrite)");
    let e = probe_on("term", "rewrites = inf").unwrap_err();
    assert!(e.contains("rewrites holds counter, so it cannot be bound to num: inf gives num"), "{e}");
    assert_eq!(written("use_relate = inf").unwrap(), "use_relate = inf");
    assert_eq!(written("split_runs = inf + 1").unwrap(), "split_runs = inf + 1");
    same("(if mixed split_runs = 3 id)", "(if mixed (split_runs = 3) id)");
    same("(union split_runs = 3 rewrite)", "(union (split_runs = 3) rewrite)");
    same("semi_leaves = split_runs - 1 | rewrite", "semi_leaves = (split_runs - 1) | rewrite");
    for ok in [
        "split_runs = 4 | rewrite",
        "split_runs = vars * 2 | (split_bits split_lims rewrite)",
        "rewrites = (counter 8 rewrites) | use_relate = 0 | relate_parts = 1 | time_limit = (on_main 0 size t) * 10 | rewrite",
        "(if mixed semi_leaves = 2 (time_limit = inf | (lowbits lowbits_lims)))",
        "(best 1 (bit_split_budget = (counter cand_bit_splits bit_split_budget) | rewrite) (time_limit = time_limit / 2 | rewrite))",
        "semi_shapes = 0 | rewrite",
        "keep = 1 | restarts = restarts - 1 | iter_limit = 3 | match_limit = 8 | prove_minimal = 0 | rewrite",
        "(if (rerun_input && printed && !use_relate) id id)",
        "split_runs = use_relate + relate_parts | rewrite",
    ] {
        let s = ok.replace("(on_main 0 size t)", "(on_main 0 size u)").replace("rewrites = (", "u = all_of | rewrites = (");
        let p = probe_on("term", &s).unwrap_or_else(|e| panic!("{s}: {e}"));
        let pretty = p.def_body("program.probe").unwrap().pretty();
        assert_eq!(probe_on("term", &pretty).unwrap().def_body("program.probe").unwrap().text(), written(&s).unwrap(), "{s}: {pretty}");
    }
    assert_eq!(written("split_runs=vars*2|rewrite").unwrap(), "split_runs = vars * 2 | rewrite");
}

#[test]
fn calls_follow_signatures() {
    let list = |a: &str, b: &str| assert_eq!(written(a).unwrap(), written(b).unwrap(), "{a}");
    list("(repeat 3 (lowbits lowbits_lims) | rewrite)", "(repeat 3 (lowbits lowbits_lims)) | rewrite");
    list("(tag \"t\" 0 (lowbits lowbits_lims) | rewrite)", "(tag \"t\" 0 (lowbits lowbits_lims)) | rewrite");
    list("(union (lowbits lowbits_lims) | rewrite)", "(union (lowbits lowbits_lims)) | rewrite");
    list("(filter (any mul > 1 && tiny))", "(filter (any (mul > 1 && tiny)))");
    same("(if (size) id id)", "(if size id id)");
    same("(use_relate = 0 | rewrite)", "use_relate = 0 | rewrite");
    same("(rewrite | unshift)", "rewrite | unshift");
    same("(if (size + 1) id id)", "(if ((size) + 1) id id)");
    assert_eq!(written("(if use_lowbits id id)").unwrap(), "(if use_lowbits id id)");
    assert_eq!(written("(egglog \"later\" 1 match_limit ban_length 0)").unwrap(), "(egglog \"later\" 1 match_limit ban_length 0)");
    let e = probe_on("term", "(save t)").unwrap_err();
    assert!(e.contains("unknown name save"), "{e}");
}

#[test]
fn a_slash_between_names_divides() {
    same("split_runs = split_runs/2 | rewrite", "split_runs = split_runs / 2 | rewrite");
    same("(if (size/2 > vars/3) id id)", "(if (size / 2 > vars / 3) id id)");
    same("semi_shapes = 1 | rewrite", "semi_shapes = 1 | rewrite");
}

#[test]
fn list_assignments() {
    assert_eq!(written("(u = all_of) | t = (u | unshift)").unwrap(), "u = all_of | t = (u | unshift)");
    for s in ["t = ((lowbits lowbits_lims) | unshift) | (t | rewrite)", "t = rewrite | unshift", "t = all_of | (if mixed (t = rewrite) id) | u = (v = t) | (filter (same (main u)))", "u = all_of | t = u | rewrite"] {
        assert_eq!(written(s).unwrap(), s, "{s}");
    }
    for ok in ["t = (use_relate = 0 | rewrite)", "t = (best 1 id rewrite)", "keep = keep + 1", "use_relate = (size > 3)", "t = unshift"] {
        written(ok).unwrap_or_else(|e| panic!("{ok}: {e}"));
    }
    let p = Passes::parse("(def (f p:[term]->[term] g:[term]) g | p)").unwrap();
    assert_eq!(p.signature("f").as_deref(), Some("(f p:[term]->[term] g:[term]) [term]"), "a last list parameter the body starts with is kept as its last");
}

#[test]
fn nested_assignments_parse_once() {
    let (mut list, mut number) = ("rewrite".to_string(), "keep = 1".to_string());
    for i in 0..24 {
        list = format!("t{i} = ({list} | unshift)");
        number = format!("keep = (use_relate = 0 | ({number}) | size) + 1");
    }
    let start = std::time::Instant::now();
    for s in [&list, &number] {
        written(s).unwrap_or_else(|e| panic!("{s}: {e}"));
    }
    assert!(start.elapsed() < std::time::Duration::from_secs(4), "{:?}", start.elapsed());
    for (s, msg) in [("keep = (((lowbits lowbits_lims) | size) + 1)", ""), ("t = (((lowbits lowbits_lims) | unshift) | (tfunc tfunc_lims))", ""), ("t = (((lowbits lowbits_lims) | size) | (tfunc tfunc_lims))", "t holds term->term, a function value"), ("u = all_of | t = (u)", "")] {
        match probe_on("term", s) {
            Ok(_) => assert!(msg.is_empty(), "{s}"),
            Err(e) => assert!(!msg.is_empty() && e.contains(msg), "{s}: {e}"),
        }
    }
}

#[test]
fn operators_are_applications_of_builtins() {
    assert_eq!(written("(filter (size + 1 > 2 && !mixed || vars == 3))").unwrap(), "(filter (size + 1 > 2 && !mixed || vars == 3))", "printed infix as written");
    let gt = Passes::parse("(def (gt a:num b:num) a > b)").unwrap();
    assert_eq!(gt.def_body("program.gt").unwrap().text(), "a > b", "> is the @inline def of num, written infix");
    assert!(probe_on("term", "(+ 1 2)").is_err(), "an operator is written infix only");
}

#[test]
fn every_variable_binds_with_one_node() {
    let s = "keep = 2 | n = (size * 2) | t = rewrite | f:term->num = (size <= n) | (filter f) | (repeat n t)";
    assert_eq!(written(s).unwrap(), "keep = 2 | n = size * 2 | t = rewrite | f:term->num = size <= n | (filter f) | (repeat n t)");
}
