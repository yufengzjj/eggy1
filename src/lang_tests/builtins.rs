use crate::lang::builtins::*;
use crate::lang::ast::Pipe;
use crate::lang::types::{Kind, Ty};
use crate::linear_mba;
use crate::lang::eval::timed;

#[test]
fn declarations() {
    crate::passes::mba_names();
    let s = get("if").unwrap();
    assert_eq!(s.to_string(), "(if c:[term]->num a:[term]->[term] b:[term]->[term] g:[term]) [term]");
    assert_eq!(s.arity(), "4 arguments; | gives the last");
    assert_eq!(get("best").unwrap().arity(), "3 or more arguments; | gives the last");
    assert_eq!(get("retry").unwrap().arity(), "4 arguments; | gives the last");
    assert_eq!(get("id").unwrap().arity(), "1 argument; | gives the last");
    assert_eq!(get("print").unwrap().arity(), "1 or more arguments");
    assert_eq!(get("label").unwrap().decl(), "(extern (label r:[term] g:[term]) [term])");
    assert_eq!(get("relate").unwrap().decl(), "(extern @timed (relate sub:[term]->[term] t:term) term)");
    assert_eq!(get("print").unwrap().to_string(), "(print x:any...)");
    assert_eq!(get("assert").unwrap().kind(), Kind::Effect);
    assert!(get("load").is_none() && get("main").is_none());
    assert_eq!(get("&&").unwrap().decl(), "(extern (&& a:num b:[term]->num...) num)");
    assert_eq!(get("!").unwrap().kind(), Kind::Op);
    assert_eq!(all().iter().filter(|s| s.is_op()).map(|s| s.name.as_str()).collect::<Vec<_>>(), OPERATORS);
    assert_eq!(get("simba").unwrap().kind(), Kind::Alt);
    assert_eq!(get("prepass").unwrap().kind(), Kind::Join);
    assert!(get("egglog").unwrap().required());
    assert!(all().iter().all(|s| !s.doc.is_empty()));
    let ok = "# The input.\n(extern (x g:[term]) [term])\n\n# Two lines\n# The second describes it.\n(extern @timed (y n:text\n  t:term) term?)";
    let sigs = parse(ok, "").unwrap();
    assert_eq!(sigs[1].doc, "The second describes it.");
    assert_eq!(sigs[1].decl(), "(extern @timed (y n:text t:term) term?)");
    let tuples = parse("# A tuple.\n(extern (z lims:(num, (num, [term]->[term])) g:[term]) ([term], num))", "").unwrap();
    assert_eq!(tuples[0].decl(), "(extern (z lims:(num, (num, [term]->[term])) g:[term]) ([term], num))");
    assert_eq!(tuples[0].kind(), Kind::Tuple);
    for (bad, msg) in [
        ("# a\n(extern (x g:[term]) ([term], term))", "a tuple holds"),
        ("(extern (x g:[term]) [term])", "no description"),
        ("# a\n(extern (x g:[term]) [term])\n# b\n(extern (x g:[term]) [term])", "declared twice"),
        ("# a\n(extern (x g:[term]) term)", "no calling kind"),
        ("# a\n(extern (x n:num) num)", "must be term or [term]"),
        ("# a\n(extern (x t:term g:[term]) [term])", "only the input"),
        ("# a\n(extern (x n:num... g:[term]) [term])", "only [term]->[term] and any take"),
        ("# a\n(extern (x n:int g:[term]) [term])", "unknown type int"),
        ("# a\n(extern @pure (x g:[term]) [term])", "unknown attribute"),
        ("# a\n(extern @uncounted (x g:[term]) [term])", "unknown attribute @uncounted"),
        ("# a\n(extern @switch (x g:[term]) [term])", "unknown attribute @switch"),
        ("# a\n(extern (x g:[term]) [term]", "unclosed"),
        ("# a
(extern @timed (+ a:num b:num) num)", "an operator takes"),
        ("# a\n(extern @pipe (x g:[term]) [term])", "unknown attribute"),
        ("# a\n(extern (x g:[term]))", "a function without a result has no input"),
        ("# a
(extern (+ a:num g:[term]) num)", "an operator takes"),
        ("# a
(extern (+ a:[term]->num... b:num) num)", "an operator takes"),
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
        assert_eq!(ty(f), Ty::parse("[term]->num").unwrap(), "{f}");
    }
    assert_eq!(ty("best"), Ty::Num);
    assert_eq!(get("filter").unwrap().arity(), "2 arguments; | gives the last");
    let sigs = parse("# a\n(extern (x c:term->num p:[term]->[term]... g:[term]) [term])", "").unwrap();
    assert_eq!(sigs[0].to_string(), "(x c:term->num p:[term]->[term]... g:[term]) [term]");
    assert_eq!(parse("# a\n(extern (x f:term->term g:[term]) [term])", "").unwrap()[0].to_string(), "(x f:term->term g:[term]) [term]");
    assert!(Ty::parse("term->term").unwrap().fits(&Ty::pipe()) && !Ty::parse("term->num").unwrap().fits(&Ty::parse("[term]->num").unwrap()) && !Ty::pipe().fits(&Ty::parse("term->term").unwrap()));
    for (bad, msg) in [
        ("# a\n(extern (x p:any->term g:[term]) [term])", "a function takes numbers, terms, lists"),
        ("# a\n(extern (x c:term->num... g:[term]) [term])", "only [term]->[term] and any take ..."),
        ("# a\n(extern (x p:[term]->[term]? g:[term]) [term])", "unknown type [term]->[term]?"),
        ("# a\n(extern (x g:[term]) term->num)", "a function gives num"),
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
        let runs_as_declared = match &b.imp {
            Impl::Missing => false,
            // polish gives an element equal to one of its input as that one (`kept`), which `Each` does not.
            Impl::List(_) => matches!(kind, Kind::List | Kind::Pick | Kind::Effect | Kind::Value) || b.sig.full() == "mba.polish",
            Impl::Join(_) => kind == Kind::Join,
            Impl::Each(_) => matches!(kind, Kind::Each | Kind::Alt) && b.drops == (kind == Kind::Alt),
            Impl::Value(_) => !matches!(kind, Kind::List | Kind::Each | Kind::Alt | Kind::Join | Kind::Op | Kind::Effect),
            Impl::Operator(o) => {
                let reps: Vec<Rep> = b.sig.params.iter().map(|p| p.rep).collect();
                let arity: &[Rep] = match o {
                    Operator::Not => &[Rep::One],
                    Operator::Arith(_) | Operator::Cmp(_) => &[Rep::One, Rep::One],
                    Operator::And | Operator::Or => &[Rep::One, Rep::Many],
                };
                kind == Kind::Op && reps == arity
            }
        };
        assert!(runs_as_declared, "{}: no implementation for its calling kind", b.sig.decl());
    }
    let term = linear_mba::TERM_PASSES.iter().map(|(n, _)| n.to_string());
    let polish = linear_mba::POLISH.iter().map(|(n, _)| format!("polish_{n}"));
    let mut rust: Vec<String> = OWN.iter().chain(crate::builtin_passes::OWN.iter()).map(|(n, _)| n.to_string()).chain(term).chain(polish).collect();
    for n in &rust {
        assert!(builtin(n).is_some(), "{n} has no extern in a registered source");
    }
    rust.sort();
    rust.dedup();
    assert_eq!(rust.len(), BUILTINS.len(), "an implementation is given twice");
    assert!(linear_mba::ALTERNATIVES.iter().all(|(a, _)| builtin(a).is_some_and(|b| matches!(b.imp, Impl::Each(_)) && b.drops)));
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
