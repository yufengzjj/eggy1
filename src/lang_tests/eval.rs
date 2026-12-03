use crate::lang::eval::*;
use crate::cand::{self, Cand};
use crate::lang::rep::RepRef;
use crate::lang::ast::{Fun, Holds, Lit, Pipe, Slot};
use crate::lang::vars::INF;
use crate::passes::Passes;
use crate::builtin_passes::past_deadline;
use crate::lang::builtins::PRINTED;

/// The type of the terms the tests run on.
const T32: cand::TermType = cand::TermType { bits: 32, signed: None };

/// `p` on the list `set`.
fn run_on(p: &Pipe, set: Vec<Value>, env: &Env) -> Result<Vec<Value>, crate::lang::Error> {
    apply_arg(p, Value::Seq(set), env).map(Value::into_elems)
}

/// `s` parsed with the names `mba.pipe` defines, as a pipeline on one term.
fn parse_default(s: &str) -> Pipe {
    let terms = crate::lang::types::Ty::parse("[term]").unwrap();
    crate::lang::elab::parse_on(s, &crate::lang_tests::MBA_DEFS, &mut Vec::new(), terms).unwrap()
}

#[test]
fn print_and_assert_read_back() {
    crate::lang_tests::mba_names();
    let p = Passes::parse("prepass=all_of | (print \"a \\\"b\\\" c\" 1) | (assert 1 \"x;y z\")").unwrap();
    assert_eq!(crate::lang::ast::show(&p.prepass()), "all_of | (print \"a \\\"b\\\" c\" 1) | (assert 1 \"x;y z\")");
    assert_eq!(Passes::parse(&p.to_string()).unwrap(), p, "strings are written back as read");
    let p = Passes::parse("prepass=all_of | n = (on_main 0 size) | (print n rewrite)").unwrap();
    let Pipe::Seq(steps) = &p.prepass() else { panic!() };
    let Pipe::App(_, args) = &steps[2] else { panic!() };
    assert!(matches!(&args[0], Pipe::Var(Slot::Local(n, Holds::Value)) if n == "n") && matches!(&args[1], Pipe::App(Fun::Def(c), a) if c.def.name == "rewrite" && a.is_empty()));
}

#[test]
fn time_limit_ends_with_its_sequence() {
    crate::lang_tests::mba_names();
    let passes = Passes::default();
    let env = Env::new(&passes);
    let at = crate::lang::vars::var_index("time_limit").unwrap();
    let limit = |ms: Option<u64>| Pipe::assign(at, Pipe::Lit(Lit::Word(ms.unwrap_or(INF))));
    crate::passes::in_default_run(|| {
        run_on(&limit(Some(0)), vec![], &env).unwrap();
        assert!(past_deadline(0.0), "a deadline at 0 ms of clock is past");
        scoped(|| {
            run_on(&limit(None), vec![], &env).unwrap();
            assert!(!past_deadline(0.0), "the innermost binding is in force, later than the outer one or not");
        });
        assert!(past_deadline(0.0), "and ends with its sequence");
        run_on(&limit(None), vec![], &env).unwrap();
        assert!(!past_deadline(0.0));
        run_on(&limit(Some(0)), vec![], &env).unwrap();
    });
    assert!(!past_deadline(0.0), "a limit ends with its sequence");
}

#[test]
fn switches_reach_the_runs_started_inside() {
    crate::lang_tests::mba_names();
    let passes = Passes::default();
    let env = Env::new(&passes);
    let step = |p: &str| run_on(&parse_default(p), vec![Cand::new("(Var \"x\")", "input", T32)], &env).unwrap();
    let is_off = |name: &str| crate::passes::mba_var(&format!("use_{name}")) == 0;
    crate::passes::in_default_run(|| {
        step("use_tfunc = 0");
        assert!(is_off("tfunc"), "an assignment alone binds in the enclosing scope");
        assert_eq!(step("(filter !use_tfunc)").len(), 1, "the steps after it read it");
        assert!(crate::lang::run::within(&passes, || !is_off("relate") && !is_off("tfunc")), "a program started here defines them as mba.pipe does");
        crate::passes::with_vars(&[("use_relate", 0)], || {
            assert!(is_off("relate"));
            step("use_relate = 1");
            assert!(!is_off("relate"));
        });
        assert!(!is_off("relate"));
    });
    assert!(!is_off("tfunc"));
}

#[test]
fn cand_is_defined_in_the_language() {
    crate::lang_tests::mba_names();
    let x = "(Sub (Var \"x\") (Var \"y\"))";
    let run = |spec: &str| {
        let p = Passes::parse(&format!("prepass={spec}")).unwrap();
        let env = Env::new(&p);
        PRINTED.with(|l| l.borrow_mut().clear());
        let out = crate::lang::run::within(&p, || run_on(&p.prepass(), vec![Cand::new(x, "input", T32)], &env).unwrap());
        (out.iter().map(|c| Cand::from_ref(c).origin.to_string()).collect::<Vec<_>>(), PRINTED.with(|l| l.take()))
    };
    assert_eq!(run("(cand pre_unified \"unified\" ((print (left bit_split_budget)) | rewrite))"), (vec!["unified".to_string()], vec!["8".to_string()]), "origin n, a bit_split_budget of cand_bit_splits inside");
    assert_eq!(run("(cand pre_unified \"unified\" (print bit_split_budget)) | (print bit_split_budget)"), (vec!["unified".to_string()], vec!["counter(8)".to_string(), "counter(inf)".to_string()]), "the budget ends with cand");
    assert_eq!(run("pre_unified = 0 | (cand pre_unified \"unified\" (print 1))"), (vec![], vec![]), "a switch at 0 gives none and runs nothing");
    assert_eq!(run("(cand 1 \"first\" id) | (origin \"second\" id)"), (vec!["second".to_string()], vec![]));
    for off in ["1", "0"] {
        assert_eq!(run(&format!("pre_unified = {off} | time_limit = 0 | (cand pre_unified \"unified\" empty)")).0, ["input"], "skipped past the time limit, as a step");
    }
    let p = Passes::parse("pre=no_wide").unwrap();
    let on = |n: &str| crate::lang::run::within(&p, || crate::lang::vars::get(crate::lang::vars::var_index(n).unwrap()));
    assert_eq!((on("pre_unified"), on("pre_no_wide"), on("pre_halve_input")), (0, 1, 0), "pre= is an assignment to the pre_ switches");
}

#[test]
fn run_settings_come_from_the_command_line() {
    crate::lang_tests::mba_names();
    use crate::lang::vars::{INF, get, var_index};
    let passes = Passes::default();
    let x = "(Sub (Var \"x\") (Var \"y\"))";
    let env = Env::new(&passes);
    let extra = var_index("extra").unwrap();
    crate::lang::run::within(&passes, || {
        run_on(&parse_default("extra = 0"), vec![Cand::new(x, "input", T32)], &env).unwrap();
        assert_eq!(get(extra), 0);
    });
    assert_eq!(get(extra), INF, "the bindings of the program end with it");
    let mut cli = crate::Cli { max_restarts: 4, iter_limit: 7, ..Default::default() };
    let counts = |cli: &crate::Cli| crate::lang::run::within(&crate::cli::parse(cli, None).unwrap().0, || (get(var_index("restarts").unwrap()), get(var_index("iter_limit").unwrap()), get(extra)));
    assert_eq!(counts(&cli), (4, 7, 2));
    cli.passes = "extra=9 restarts=3".into();
    assert_eq!(counts(&cli), (3, 7, 9), "--passes items replace the definitions of -m and mba.pipe");
    cli.passes = String::new();
    assert_eq!(counts(&cli), (4, 7, 2), "nothing leaks between programs");
}

#[test]
fn restarts_less_one_counts_the_later_rounds() {
    crate::lang_tests::mba_names();
    let passes = Passes::default();
    let x = "(Var \"x\")";
    let env = Env::new(&passes);
    let input = || Cand::new(x, "input", T32);
    let checked = Passes::parse("prepass=(best (restarts - 1) id)").unwrap();
    let Pipe::App(_, args) = checked.prepass() else { unreachable!() };
    let count = &args[0];
    let rounds = |m: usize| {
        let cli = crate::Cli { max_restarts: m, ..Default::default() };
        crate::lang::run::within(&crate::cli::parse(&cli, None).unwrap().0, || env.word(count, &Value::Seq(vec![input()])).unwrap())
    };
    for m in [0, 1, 2, 5] {
        assert_eq!(rounds(m), (m.max(1) - 1) as u64, "-m {m}: the later rounds, as when restarts read as -m less 1");
    }
}

#[test]
fn steps_past_the_limit_are_counted() {
    crate::lang_tests::mba_names();
    let passes = Passes::default();
    let env = Env::new(&passes);
    let step = |p: &str| run_on(&parse_default(p), vec![Cand::new("(Var \"x\")", "input", T32)], &env).unwrap();
    crate::passes::in_default_run(|| {
        step("rewrite | (time_limit = 0 | all_of)");
        assert_eq!(crate::builtin_passes::skips(), 0, "a step past the limit that is no mba built-in runs");
        step("time_limit = 0 | rewrite | rewrite");
        assert_eq!(crate::builtin_passes::skips(), 2, "each step skipped past the limit counts");
    });
    let skipped = |s: &str| crate::lang::run(s, &crate::lang::Options::default()).map(|_| crate::builtin_passes::skips()).unwrap();
    assert_eq!(skipped("(import \"mba\")\n(parse num_type \"x\") | (time_limit = 0 | rewrite)"), 1, "a program counts the steps it skipped");
    assert_eq!(skipped("(import \"mba\")\n(parse num_type \"x\") | rewrite"), 0, "and starts with none");
}

const SUB: &str = "(Sub (Or (Var \"x\") (Var \"y\")) (And (Var \"x\") (Var \"y\")))";

/// The elements `prepass` gives for `SUB` where `spec` defines it.
fn prepass_of(spec: &str) -> Vec<Value> {
    let passes = Passes::parse(spec).unwrap_or_else(|e| panic!("{spec}: {e}"));
    let env = Env::new(&passes);
    crate::passes::in_default_run(|| run_on(&passes.prepass(), vec![Cand::new(SUB, "input", T32)], &env).unwrap())
}

#[test]
fn a_name_parameter_names_the_origin() {
    crate::lang_tests::mba_names();
    let out = prepass_of("(def (named n p g) g | (tag n trace p)) prepass=(named \"mine\" rewrite)");
    assert_eq!(Cand::from_ref(&out[0]).origin, "mine", "a name parameter as a stats name");
}

#[test]
fn locals_and_function_values_read_back() {
    crate::lang_tests::mba_names();
    let p = Passes::parse("prepass=n = (on_main 0 size) * 2 | f:term->num = (size <= n) | (repeat n (filter f))").unwrap();
    assert_eq!(p.prepass().to_string(), "n = (on_main 0 size) * 2 | f:term->num = size <= n | (repeat n (filter f))");
    assert_eq!(Passes::parse(&p.to_string()).unwrap(), p);
    let spec = "(def (pick pred t) t | (if ((pred t) > 5) rewrite id)) (def (under k t) (size t) <= k) (def (each f:term->term g:[term]) g | f) (def (keep_if pred g:[term]) g | (filter pred)) prepass=f:term->num = (size <= 5) | g:term->term = (rewrite_top rewrite) | (each g) | (keep_if f) | (filter (under 5)) | (pick (on_main 0 size))";
    let p = Passes::parse(spec).unwrap();
    assert_eq!(Passes::parse(&p.to_string()).unwrap(), p, "{p}");
}

#[test]
fn time_limit_skips_only_mba_built_ins() {
    crate::lang_tests::mba_names();
    let passes = Passes::default();
    let x = "(Sub (Or (Var \"x\") (Var \"y\")) (And (Var \"x\") (Var \"y\")))";
    let env = Env::new(&passes);
    let step = |p: &str, set: Vec<Value>| -> Vec<String> {
        run_on(&parse_default(p), set, &env).unwrap().iter().map(|c| Cand::from_ref(c).term().to_string()).collect()
    };
    let input = || vec![Cand::new(x, "input", T32)];
    crate::passes::in_default_run(|| {
        assert_eq!(step("rewrite", input()), ["(Xor (Var \"x\") (Var \"y\"))"]);
        step("(t = all_of)", input());
        step("time_limit = 0", input());
        assert_eq!(step("rewrite", input()), [x], "work past the limit is skipped");
        assert_eq!(step("(t = all_of) | empty | t | (filter 1)", input()), [x], "other functions still run");
        assert_eq!(step("time_limit = inf | rewrite", input()), ["(Xor (Var \"x\") (Var \"y\"))"], "an inner clear holds in its sequence");
        assert_eq!(step("rewrite", input()), [x], "and the outer limit after it");
        step("time_limit = inf", input());
        assert_eq!(step("rewrite", input()), ["(Xor (Var \"x\") (Var \"y\"))"], "a clear lets the rest run");
    });
}

#[test]
fn pure_arguments() {
    crate::lang_tests::mba_names();
    let defs = &crate::passes::DEFAULT.compiled.defs;
    let arg = |s: &str| match parse_default(&format!("(memo \"rewrite\" memo_key rewrites {s} rewrite)")) {
        Pipe::App(_, args) => args[3].clone(),
        p => panic!("{p:?}"),
    };
    for (s, pure) in [("region_lims", true), ("(new_region_lims max_leaves 2 3 (4 + clock))", false), ("(new_region_lims max_leaves 2 3 (time_limit - 1))", true)] {
        assert_eq!(crate::lang::check::pure(&arg(s), defs), pure, "{s}");
    }
    let key = match parse_default("(memo \"rewrite\" memo_key rewrites region_lims rewrite)") {
        Pipe::App(_, args) => args[1].clone(),
        p => panic!("{p:?}"),
    };
    assert!(crate::lang::check::reusable(&key, defs));
}

#[test]
fn an_inline_call_reads_the_names_it_binds_as_its_own() {
    crate::lang_tests::mba_names();
    let p = parse_default("r = all_of | (best 1 (on_main empty rewrite) (on_main r rewrite))");
    let mut args = Vec::new();
    crate::lang::defs::any(&p, false, &mut |q| {
        if let Pipe::App(Fun::Builtin(b), a) = q
            && b.name == "best"
        {
            args = a.to_vec();
        }
        false
    });
    let closed: Vec<bool> = args[1..3].iter().map(crate::lang::fun::closed).collect();
    assert_eq!(closed, [true, false], "the second reads r, a variable of the run");
}
