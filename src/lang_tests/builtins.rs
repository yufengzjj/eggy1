use crate::lang::builtins::*;
use crate::lang::ast::Pipe;
use crate::lang::types::{Kind, Ty};
use crate::linear_mba;
use crate::lang::eval::timed;

#[test]
fn declarations() {
    crate::passes::mba_names();
    let s = get("if").unwrap();
    assert_eq!(s.to_string(), "(if c:group->num a:group->group b:group->group g:group) group");
    assert_eq!(s.arity(), "4 arguments; | gives the last");
    assert_eq!(get("best").unwrap().arity(), "3 or more arguments; | gives the last");
    assert_eq!(get("retry").unwrap().arity(), "4 arguments; | gives the last");
    assert_eq!(get("id").unwrap().arity(), "1 argument; | gives the last");
    assert_eq!(get("print").unwrap().arity(), "1 or more arguments");
    assert_eq!(get("label").unwrap().decl(), "(extern (label r:group g:group) group)");
    assert_eq!(get("relate").unwrap().decl(), "(extern @timed (relate sub:group->group t:term) term)");
    assert_eq!(get("print").unwrap().to_string(), "(print x:any...)");
    assert_eq!(get("assert").unwrap().kind(), Kind::Effect);
    assert!(get("load").is_none() && get("main").is_none());
    assert_eq!(get("&&").unwrap().decl(), "(extern (&& a:num b:group->num...) num)");
    assert_eq!(get("!").unwrap().kind(), Kind::Op);
    assert_eq!(all().iter().filter(|s| s.is_op()).map(|s| s.name.as_str()).collect::<Vec<_>>(), OPERATORS);
    assert_eq!(get("simba").unwrap().kind(), Kind::Alt);
    assert_eq!(get("prepass").unwrap().kind(), Kind::Join);
    assert!(get("egglog").unwrap().required());
    assert!(all().iter().all(|s| !s.doc.is_empty()));
    let ok = "# The input.\n(extern (x g:group) group)\n\n# Two lines\n# The second describes it.\n(extern @timed (y n:text\n  t:term) term?)";
    let sigs = parse(ok, "").unwrap();
    assert_eq!(sigs[1].doc, "The second describes it.");
    assert_eq!(sigs[1].decl(), "(extern @timed (y n:text t:term) term?)");
    let tuples = parse("# A tuple.\n(extern (z lims:(num, (num, group->group)) g:group) (group, num))", "").unwrap();
    assert_eq!(tuples[0].decl(), "(extern (z lims:(num, (num, group->group)) g:group) (group, num))");
    assert_eq!(tuples[0].kind(), Kind::Tuple);
    for (bad, msg) in [
        ("# a\n(extern (x g:group) (group, term))", "a tuple holds"),
        ("(extern (x g:group) group)", "no description"),
        ("# a\n(extern (x g:group) group)\n# b\n(extern (x g:group) group)", "declared twice"),
        ("# a\n(extern (x g:group) term)", "no calling kind"),
        ("# a\n(extern (x n:num) num)", "must be term or group"),
        ("# a\n(extern (x t:term g:group) group)", "only the input"),
        ("# a\n(extern (x n:num... g:group) group)", "only group->group and any take"),
        ("# a\n(extern (x n:int g:group) group)", "unknown type int"),
        ("# a\n(extern @pure (x g:group) group)", "unknown attribute"),
        ("# a\n(extern @uncounted (x g:group) group)", "unknown attribute @uncounted"),
        ("# a\n(extern @switch (x g:group) group)", "unknown attribute @switch"),
        ("# a\n(extern (x g:group) group", "unclosed"),
        ("# a
(extern @timed (+ a:num b:num) num)", "an operator takes"),
        ("# a\n(extern @pipe (x g:group) group)", "unknown attribute"),
        ("# a\n(extern (x g:group))", "a function without a result has no input"),
        ("# a
(extern (+ a:num g:group) num)", "an operator takes"),
        ("# a
(extern (+ a:group->num... b:num) num)", "an operator takes"),
    ] {
        let e = parse(bad, "").unwrap_err();
        assert!(e.contains(msg), "{bad}: {e}");
    }
}

#[test]
fn condition_signatures() {
    crate::passes::mba_names();
    let ty = |f: &str| get(f).unwrap().params[0].ty.clone();
    for f in ["filter", "any", "all"] {
        assert_eq!(ty(f), Ty::parse("term->num").unwrap(), "{f}");
    }
    for f in ["if", "retry"] {
        assert_eq!(ty(f), Ty::parse("group->num").unwrap(), "{f}");
    }
    assert_eq!(ty("best"), Ty::Num);
    assert_eq!(get("filter").unwrap().arity(), "2 arguments; | gives the last");
    let sigs = parse("# a\n(extern (x c:term->num p:group->group... g:group) group)", "").unwrap();
    assert_eq!(sigs[0].to_string(), "(x c:term->num p:group->group... g:group) group");
    assert_eq!(parse("# a\n(extern (x f:term->term g:group) group)", "").unwrap()[0].to_string(), "(x f:term->term g:group) group");
    assert!(Ty::parse("term->term").unwrap().fits(&Ty::pipe()) && !Ty::parse("term->num").unwrap().fits(&Ty::parse("group->num").unwrap()) && !Ty::pipe().fits(&Ty::parse("term->term").unwrap()));
    for (bad, msg) in [
        ("# a\n(extern (x p:any->term g:group) group)", "a function takes numbers, terms, groups"),
        ("# a\n(extern (x c:term->num... g:group) group)", "only group->group and any take ..."),
        ("# a\n(extern (x p:group->group? g:group) group)", "unknown type group->group?"),
        ("# a\n(extern (x g:group) term->num)", "a function gives num"),
    ] {
        let e = parse(bad, "").unwrap_err();
        assert!(e.contains(msg), "{bad}: {e}");
    }
}

#[test]
fn every_builtin_has_an_implementation_and_every_implementation_an_extern() {
    crate::passes::mba_names();
    use crate::lang::types::{Kind, Rep};
    for b in BUILTINS.iter() {
        let kind = b.sig.kind();
        let runs_as_declared = match b.imp {
            Impl::Missing => false,
            Impl::Group(_) => matches!(kind, Kind::Group | Kind::Pick | Kind::Effect | Kind::Value),
            Impl::Join(_) => kind == Kind::Join,
            Impl::Each(_) | Impl::Polish(_) | Impl::EachCand(_) => kind == Kind::Each,
            Impl::Alt(..) => kind == Kind::Alt,
            Impl::Num(_) => b.sig.is_number() && !b.sig.is_op() && (!b.sig.params.is_empty() || kind == Kind::Value),
            Impl::Operator(o) => {
                let reps: Vec<Rep> = b.sig.params.iter().map(|p| p.rep).collect();
                let arity: &[Rep] = match o {
                    Operator::Not => &[Rep::One],
                    Operator::Arith(_) | Operator::Cmp(_) => &[Rep::One, Rep::One],
                    Operator::And | Operator::Or => &[Rep::One, Rep::Many],
                };
                kind == Kind::Op && reps == arity
            }
            Impl::TermNum(_) => kind == Kind::TermNum && b.sig.params.is_empty(),
            Impl::GroupNum(_) => kind == Kind::GroupNum && b.sig.params.is_empty(),
            Impl::Tuple(_) => kind == Kind::Tuple,
            Impl::FromText(_) => kind == Kind::FromText && b.sig.params.is_empty(),
            Impl::TermText(_) => kind == Kind::TermText && b.sig.params.is_empty(),
        };
        assert!(runs_as_declared, "{}: no implementation for its calling kind", b.sig.decl());
    }
    let term = linear_mba::TERM_PASSES.iter().map(|(n, _)| n.to_string());
    let polish = linear_mba::POLISH.iter().map(|(n, _)| format!("polish_{n}"));
    let mut rust: Vec<String> = IMPLS.iter().chain(crate::builtin_passes::IMPLS).map(|(n, _)| n.to_string()).chain(term).chain(polish).collect();
    for n in &rust {
        assert!(builtin(n).is_some(), "{n} has no extern in a registered source");
    }
    rust.sort();
    rust.dedup();
    assert_eq!(rust.len(), BUILTINS.len(), "an implementation is given twice");
    assert!(linear_mba::ALTERNATIVES.iter().all(|(a, _)| matches!(builtin(a).map(|b| b.imp), Some(Impl::Alt(..)))));
}

#[test]
fn timed_matches_the_attribute() {
    crate::passes::mba_names();
    for s in crate::lang::builtins::all().iter().filter(|s| !s.is_number() && !s.is_text()) {
        let call = crate::lang::builtins::sample(s);
        let p = match s.result.positions() {
            Some(_) => match crate::lang::elab::parse(&format!("{call} | (tuple.index 0)")).unwrap() {
                Pipe::Seq(ps) => ps[0].clone(),
                p => panic!("{p:?}"),
            },
            None => crate::lang::elab::parse(&call).unwrap(),
        };
        assert_eq!(timed(&p), s.timed, "{}", s.decl());
    }
}
