use super::read;
use crate::passes::{DEFAULT, after, mba_var};

/// Whether the pass `name` is off on this thread: its switch `mba.use_NAME` is 0.
fn is_off(name: &str) -> bool {
    mba_var(&format!("use_{name}")) == Some(0)
}

#[test]
fn off_ends_with_its_scope() {
    let p = read("mba.use_relate = 0").unwrap();
    after(&p, || assert!(is_off("relate") && is_off("semi_peel_shapes"), "the program runs first"));
    assert!(!is_off("relate") && !is_off("semi_peel_shapes"), "the bindings of the program end with it");
}

#[test]
fn source_defines_every_variable() {
    crate::install();
    let lims_fields: Vec<String> = crate::lims::NAMES
        .iter()
        .flat_map(|n| {
            let b = tenon_lang::installed().builtins().iter().find(|b| b.module == "mba" && b.name == format!("new_{n}").as_str()).unwrap();
            b.sig.params.iter().chain(&b.sig.last).map(|p| p.name.to_string()).collect::<Vec<_>>()
        })
        .collect();
    let only_pipelines: Vec<&str> = DEFAULT.variables("mba").into_iter().filter(|n| !lims_fields.iter().any(|f| f == n)).collect();
    let pre = ["pre_unified", "pre_no_wide", "pre_split_bits", "pre_halve_first", "pre_over_products", "pre_over_const_bitwise", "pre_over_shared_bitwise", "pre_halve_input", "pre_unclustered"];
    let uses: Vec<&str> = only_pipelines.iter().copied().filter(|n| n.starts_with("use_")).collect();
    assert_eq!(uses.len(), 35);
    let tail = ["rewrites", "bit_split_budget", "restarts", "iter_limit", "num_type", "trace", "time_limit", "unclustered_relate_leaves", "unclustered_rewrites", "unclustered_after", "unified_rewrites", "cand_bit_splits", "split_size", "polish_rewrites", "polish_wins", "tiny_size", "semi_leaves", "relate_leaves"];
    assert_eq!(only_pipelines, [&["keep", "extra", "printed", "rerun_input", "prove_minimal", "match_limit", "ban_length", "relate_parts"][..], &uses, &pre, &tail].concat());
}
