use crate::lang::elab::parse;
use crate::lang::vars::{bind, in_scope, position, var};
use crate::passes::{Passes, mba_var};

fn x() -> crate::lang::Value {
    crate::cand::Cand::new("(Sub (Var \"x\") (Var \"y\"))", "input", crate::cand::TermType::new(64, None))
}

/// Whether the pass `name` is off on this thread: its switch `mba.use_NAME` is 0.
fn is_off(name: &str) -> bool {
    mba_var(&format!("use_{name}")) == 0
}

/// The position of the switch `mba.use_NAME`.
fn switch(name: &str) -> usize {
    position(&format!("mba.use_{name}")).unwrap()
}

#[test]
fn off_ends_with_its_scope() {
    super::mba_names();
    let p = Passes::parse("off+=relate").unwrap();
    crate::lang::run::within(&p, || {
        assert!(is_off("relate") && is_off("semi_peel_shapes"), "the program runs first");
        in_scope(|| {
            bind(switch("relate"), crate::lang::Value::Word(1));
            let env = crate::lang::eval::Env::new(&p);
            let r = crate::lang::eval::run(&crate::lang::elab::parse_on("(if use_relate id empty all_of)", &super::MBA_DEFS, &mut Vec::new(), crate::lang::types::Ty::parse("[term]").unwrap()).unwrap(), crate::lang::Value::Seq(vec![x()]), &env).unwrap().into_elems();
            assert_eq!(r.len(), 1, "a run inside the program keeps the bindings of its caller");
            bind(switch("tfunc"), crate::lang::Value::Word(0));
        });
        assert!(!is_off("tfunc") && is_off("relate"), "a pass turned off in a scope is on again after it");
    });
    assert!(!is_off("relate") && !is_off("semi_peel_shapes"), "the bindings of the program end with it");
}

#[test]
fn source_defines_every_variable() {
    super::mba_names();
    let p = Passes::default();
    let lims_fields: Vec<&str> = crate::lims::NAMES.iter().map(|n| crate::lang::builtins::get(&format!("new_{n}")).unwrap()).flat_map(|s| s.params.iter().chain(&s.last)).map(|p| p.name.as_str()).collect();
    let only_pipelines: Vec<&str> = p.globals.vars.iter().map(|i| var(*i).name).filter(|n| !lims_fields.contains(n)).collect();
    let pre = ["pre_unified", "pre_no_wide", "pre_split_bits", "pre_halve_first", "pre_over_products", "pre_over_const_bitwise", "pre_over_shared_bitwise", "pre_halve_input", "pre_unclustered"];
    let switches = crate::cli::passes::switches(&p);
    assert_eq!(switches.len(), 34);
    let uses: Vec<String> = switches.iter().map(|n| format!("use_{n}")).collect();
    let uses: Vec<&str> = uses.iter().map(String::as_str).collect();
    let tail = ["rewrites", "bit_split_budget", "restarts", "iter_limit", "num_type", "trace", "time_limit", "unclustered_relate_leaves", "unclustered_rewrites", "unclustered_after", "unified_rewrites", "cand_bit_splits", "split_size", "polish_rewrites", "polish_wins", "tiny_size", "semi_leaves", "relate_leaves"];
    assert_eq!(only_pipelines, [&["keep", "extra", "printed", "rerun_input", "prove_minimal", "match_limit", "ban_length", "relate_parts"][..], &uses, &pre, &tail].concat());
    let mut all = p.compiled.clone();
    all.default_globals = 0;
    all.globals.space.own = "mba".into();
    assert_eq!(all.unread_globals(), ["num_type"], "a pipeline reads each variable but num_type, which the programs that parse terms read");
}

#[test]
fn a_run_ends_the_bindings_made_in_it() {
    super::mba_names();
    let t = || crate::cand::Cand::new("(Var \"x\")", "input", crate::cand::TermType::new(8, None));
    let plain = Passes::default();
    crate::lang::run::within(&plain, || {
        assert_eq!(mba_var("lowbits_max_try"), 256);
        crate::lang::eval::run(&parse("lowbits_max_try = 1 | id").unwrap(), crate::lang::Value::Seq(vec![t()]), &crate::lang::eval::Env::new(&plain)).unwrap();
        assert_eq!(mba_var("lowbits_max_try"), 256, "a run ends the bindings made in it");
    });
}
