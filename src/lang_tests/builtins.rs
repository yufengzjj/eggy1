use tenon_lang::Builtin;

/// The built-in `module.name`.
fn builtin(full: &str) -> &'static Builtin {
    crate::install();
    let (module, name) = full.split_once('.').unwrap();
    tenon_lang::installed().builtins().iter().find(|b| b.module == module && b.name == name).unwrap_or_else(|| panic!("no {full}"))
}

#[test]
fn declarations() {
    for (full, sig) in [
        ("mba.best", "(mba.best k:num p:[term]->[term]... g:[term]) [term]"),
        ("mba.retry", "(mba.retry c:[term]->num a:[term]->[term] b:[term]->[term] g:[term]) [term]"),
        ("mba.label", "(mba.label trace:num r:[term] g:[term]) [term]"),
        ("mba.relate", "(mba.relate lim:relate_lims k:(num, num, num, num, num) sub:[term]->[term] t:term) term"),
        ("mba.simba", "(mba.simba p:[term]->[term] t:term) term?"),
        ("mba.prepass", "(mba.prepass p:[term]->[term] t:term) [term]"),
    ] {
        assert_eq!(builtin(full).sig.to_string(), sig);
    }
    assert!(!builtin("mba.egglog").sig.params.is_empty(), "a call of egglog writes its arguments");
}

#[test]
fn every_pass_over_one_term_takes_a_term() {
    let alternative = |n: &str| crate::linear_mba::ALTERNATIVES.iter().any(|(a, _)| *a == n);
    for n in crate::builtin_passes::PASSES {
        let s = &builtin(&format!("mba.{n}")).sig;
        assert!(s.last.as_ref().is_some_and(|i| i.ty.to_string() == "term"), "{s}: a pass over one term takes a term");
        assert_eq!(s.result.to_string(), if alternative(n) { "term?" } else { "term" }, "{s}: an alternative gives term?, any other pass term");
    }
}

#[test]
fn the_installed_libraries_pass_the_checks_and_install_once() {
    crate::install();
    tenon_lang::check(&[crate::builtin_passes::library()]).unwrap();
    tenon_lang::install(vec![tenon_lang::std::library(), crate::builtin_passes::library()]).unwrap();
    let e = tenon_lang::install(vec![tenon_lang::std::library()]).unwrap_err().to_string();
    assert_eq!(e, "the libraries std mba are installed; std cannot be installed too");
}
