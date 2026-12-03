use super::value;
use crate::passes::{Passes, after, mba_var};

/// Whether the pass `name` is off on this thread: its switch `mba.use_NAME` is 0.
fn is_off(name: &str) -> bool {
    mba_var(&format!("use_{name}")) == 0
}

#[test]
fn off_ends_with_its_scope() {
    let p = Passes::parse("off+=relate").unwrap();
    after(&p, || assert!(is_off("relate") && is_off("semi_peel_shapes"), "the program runs first"));
    assert!(!is_off("relate") && !is_off("semi_peel_shapes"), "the bindings of the program end with it");
    let scoped = "mba.use_relate = 0\nu = (use_relate = 1 | use_tfunc = 0 | (use_relate, use_tfunc))\n(u, (use_relate, use_tfunc))";
    assert_eq!(value(scoped).unwrap().as_deref(), Some("((1, 0), (0, 1))"), "a switch bound in a sequence is bound again after it");
}

#[test]
fn source_defines_every_variable() {
    let p = Passes::default();
    let lims_fields: Vec<String> = crate::lims::NAMES
        .iter()
        .flat_map(|n| {
            let b = tenon_lang::installed().builtins().iter().find(|b| b.module == "mba" && b.name == format!("new_{n}")).unwrap();
            b.sig.params.iter().chain(&b.sig.last).map(|p| p.name.clone()).collect::<Vec<_>>()
        })
        .collect();
    let only_pipelines: Vec<&str> = p.variables("mba").into_iter().filter(|n| !lims_fields.iter().any(|f| f == n)).collect();
    let pre = ["pre_unified", "pre_no_wide", "pre_split_bits", "pre_halve_first", "pre_over_products", "pre_over_const_bitwise", "pre_over_shared_bitwise", "pre_halve_input", "pre_unclustered"];
    let switches = crate::cli::passes::switches(&p);
    assert_eq!(switches.len(), 34);
    let uses: Vec<String> = switches.iter().map(|n| format!("use_{n}")).collect();
    let uses: Vec<&str> = uses.iter().map(String::as_str).collect();
    let tail = ["rewrites", "bit_split_budget", "restarts", "iter_limit", "num_type", "trace", "time_limit", "unclustered_relate_leaves", "unclustered_rewrites", "unclustered_after", "unified_rewrites", "cand_bit_splits", "split_size", "polish_rewrites", "polish_wins", "tiny_size", "semi_leaves", "relate_leaves"];
    assert_eq!(only_pipelines, [&["keep", "extra", "printed", "rerun_input", "prove_minimal", "match_limit", "ban_length", "relate_parts"][..], &uses, &pre, &tail].concat());
}

#[test]
fn a_run_ends_the_bindings_made_in_it() {
    let ran = value("inner = (lowbits_max_try = 1 | lowbits_max_try)\n(inner, lowbits_max_try)");
    assert_eq!(ran.unwrap().as_deref(), Some("(1, 256)"), "a run ends the bindings made in it");
}
