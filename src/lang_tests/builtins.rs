use crate::lang::builtins::*;
use crate::lang::ast::Pipe;
use crate::lang::types::Ty;
use crate::linear_mba;
use crate::lang::eval::timed;

#[test]
fn declarations() {
    crate::passes::mba_names();
    let s = get("if").unwrap();
    assert_eq!(s.to_string(), "(if c:a->num p:a->b q:a->b x:a) b");
    assert_eq!(get("same").unwrap().decl(), "(extern @pure (same r:a? x:a?) num where a: eq)");
    assert_eq!(get("first").unwrap().decl(), "(extern @timed (first p:[a]->[a]... l:[a]) [a] where a: eq)");
    assert_eq!(get("union").unwrap().decl(), "(extern @pure (union p:[a]->[b]... l:[a]) [b])");
    assert_eq!(s.arity(), "4 arguments; | gives the last");
    assert_eq!(get("best").unwrap().arity(), "3 or more arguments; | gives the last");
    assert_eq!(get("retry").unwrap().arity(), "4 arguments; | gives the last");
    assert_eq!(get("id").unwrap().arity(), "1 argument; | gives the last");
    assert_eq!(get("print").unwrap().arity(), "1 or more arguments");
    assert_eq!(get("label").unwrap().decl(), "(extern (label trace:num r:[term] g:[term]) [term])");
    assert_eq!(get("relate").unwrap().decl(), "(extern @timed (relate lim:relate_lims k:(num, num, num, num, num) sub:[term]->[term] t:term) term)");
    assert_eq!(get("print").unwrap().to_string(), "(print x:a...) where a: show");
    assert_eq!(get("print").unwrap().each(), Some(0));
    assert_eq!(get("union").unwrap().each(), None);
    assert!(get("assert").unwrap().gives_nothing());
    assert!(get("load").is_none() && get("main").is_none());
    assert_eq!(get("&&").unwrap().decl(), "(extern @pure (&& a:num b:a->num...) num)");
    assert!(get("!").unwrap().is_op());
    assert_eq!(all().iter().filter(|s| s.is_op()).map(|s| s.name.as_str()).collect::<Vec<_>>(), ["!", "&&", "||"]);
    assert_eq!(get("num.==").unwrap().to_string(), "(== x:a y:a) num where a: eq");
    assert_eq!(get("simba").unwrap().to_string(), "(simba p:[term]->[term] t:term) term?");
    assert_eq!(get("prepass").unwrap().to_string(), "(prepass p:[term]->[term] t:term) [term]");
    assert!(get("egglog").unwrap().required());
    assert!(all().iter().all(|s| !s.doc.is_empty()));
    let ok = "# The input.\n(extern (x g:[term]) [term])\n\n# Two lines\n# The second describes it.\n(extern @timed (y n:text\n  t:term) term?)";
    let sigs = parse(ok, "").unwrap();
    assert_eq!(sigs[1].doc, "The second describes it.");
    assert_eq!(sigs[1].decl(), "(extern @timed (y n:text t:term) term?)");
    let pure = parse("# Pure.\n(extern @pure (z l:[a]) [a] where a: eq)", "").unwrap();
    assert_eq!(pure[0].decl(), "(extern @pure (z l:[a]) [a] where a: eq)");
    let tuples = parse("# A tuple.\n(extern (z lims:(num, (num, [term]->[term])) g:[term]) ([term], num))", "").unwrap();
    assert_eq!(tuples[0].decl(), "(extern (z lims:(num, (num, [term]->[term])) g:[term]) ([term], num))");
    for (bad, msg) in [
        ("(extern (x g:[term]) [term])", "no description"),
        ("# a\n(extern (x g:[term]) [term])\n# b\n(extern (x g:[term]) [term])", "declared twice"),
        ("# a\n(extern (x p:[term]->[term]) [term])", "the last parameter p:[term]->[term] is a value"),
        ("# a\n(extern (x n:num... g:[term]) [term])", "only functions that give lists take"),
        ("# a\n(extern (x g:[term]) [term] where a: eq)", "unknown type a in where"),
        ("# a\n(extern (x n:int g:[term]) [term])", "unknown type int"),
        ("# a\n(extern @pure @timed (x g:[term]) [term])", "a @timed call depends on the clock, so it is not @pure"),
        ("# a\n(extern @kept (x g:[term]) [term])", "unknown attribute @kept; known: @pure @timed"),
        ("# a\n(extern @uncounted (x g:[term]) [term])", "unknown attribute @uncounted"),
        ("# a\n(extern @switch (x g:[term]) [term])", "unknown attribute @switch"),
        ("# a\n(extern (x g:[term]) [term]", "unclosed"),
        ("# a
(extern @timed (+ a:num b:num) num)", "an operator takes"),
        ("# a\n(extern @pipe (x g:[term]) [term])", "unknown attribute"),
        ("# a\n(extern (x f:term->num))", "a function without a result takes values and a last x:a..."),
        ("# a
(extern (+ a:num b:num...) num)", "an operator takes"),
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
    for f in ["filter", "any", "all", "if"] {
        assert_eq!(ty(f), Ty::func(Ty::Var(0), Ty::num()), "{f}");
    }
    assert_eq!(ty("retry"), Ty::parse("[term]->num").unwrap());
    assert_eq!(ty("best"), Ty::num());
    assert_eq!(get("filter").unwrap().arity(), "2 arguments; | gives the last");
    let sigs = parse("# a\n(extern (x c:term->num p:[term]->[term]... g:[term]) [term])", "").unwrap();
    assert_eq!(sigs[0].to_string(), "(x c:term->num p:[term]->[term]... g:[term]) [term]");
    assert_eq!(parse("# a\n(extern (x f:term->term g:[term]) [term])", "").unwrap()[0].to_string(), "(x f:term->term g:[term]) [term]");
    assert!(Ty::parse("term->term").unwrap().fits(&Ty::pipe()) && !Ty::parse("term->num").unwrap().fits(&Ty::parse("[term]->num").unwrap()) && !Ty::pipe().fits(&Ty::parse("term->term").unwrap()));
    for (bad, msg) in [
        ("# a\n(extern (x c:term->num... g:[term]) [term])", "only functions that give lists take ..."),
        ("# a\n(extern (x g:[term]) any)", "unknown type any"),
        ("# a\n(extern @eq (x g:[a]) [a])", "unknown attribute @eq; known: @pure @timed"),
        ("# a\n(extern (x g:[a]) [a] where a: eqq)", "unknown trait eqq"),
        ("# a\n(extern (x y:a... n:num))", "a function without a result takes values and a last x:a... of a type of its own"),
    ] {
        let e = parse(bad, "").unwrap_err();
        assert!(e.contains(msg), "{bad}: {e}");
    }
}

#[test]
fn every_builtin_has_an_implementation_and_every_implementation_an_extern() {
    crate::passes::mba_names();
    use crate::lang::types::Rep;
    for b in BUILTINS.iter() {
        let runs_as_declared = match &b.imp {
            Impl::Missing | Impl::Case(_) | Impl::Method(_) => false,
            Impl::Native(_) | Impl::Unstructural(_) => !b.sig.is_op(),
            Impl::Operator(o) => {
                let reps: Vec<Rep> = b.sig.params.iter().map(|p| p.rep).collect();
                let arity: &[Rep] = match o {
                    crate::lang::std::Operator::Not => &[Rep::One],
                    crate::lang::std::Operator::And | crate::lang::std::Operator::Or => &[Rep::One, Rep::Many],
                    _ => &[Rep::One, Rep::One],
                };
                b.sig.is_op() && reps == arity
            }
        };
        assert!(runs_as_declared, "{}: no implementation that fits its declaration", b.sig.decl());
    }
    let term = linear_mba::TERM_PASSES.iter().map(|(n, _)| n.to_string());
    let polish = linear_mba::POLISH.iter().map(|(n, _)| format!("polish_{n}"));
    let lims = crate::lims::NAMES.iter().map(|n| format!("new_{n}"));
    let table = BUILTINS.iter().filter(|b| b.module == "table").map(|b| b.name.to_string());
    let methods = |n: &&str| !n.contains('(');
    let mut rust: Vec<String> = crate::lang::std::OWN.iter().chain(crate::builtin_passes::OWN.iter()).map(|(n, _)| *n).filter(methods).map(str::to_string).chain(term).chain(polish).chain(lims).chain(table).collect();
    for n in &rust {
        assert!(builtin(n).is_some(), "{n} has no extern in a registered source");
    }
    rust.sort();
    rust.dedup();
    assert_eq!(rust.len(), BUILTINS.len(), "an implementation is given twice");
    let alternative = |n: &str| linear_mba::ALTERNATIVES.iter().any(|(a, _)| *a == n);
    for (n, _) in linear_mba::TERM_PASSES {
        let s = &builtin(n).unwrap().sig;
        assert!(s.last.as_ref().is_some_and(|i| i.ty == Ty::parse("term").unwrap()), "{}: a pass over one term takes a term", s.decl());
        assert_eq!(s.result, Ty::parse(if alternative(n) { "term?" } else { "term" }).unwrap(), "{}: an alternative gives term?, any other pass term", s.decl());
    }
}

/// Whether a call of `s` without its last parameter written takes the terms these tests give it.
pub(super) fn takes_terms(s: &crate::lang::types::Sig) -> bool {
    let term = |t: &Ty| !matches!(t, Ty::Foreign(..)) || t.is_num() || t.is_text() || *t == Ty::term();
    s.params.iter().all(|p| term(&p.ty)) && s.last.as_ref().is_none_or(|l| !(l.ty.is_num() || l.ty.is_text()) && term(&l.ty))
}

#[test]
fn timed_matches_the_attribute() {
    crate::passes::mba_names();
    for s in crate::lang::builtins::all().iter().filter(|s| !s.result.is_num() && !s.result.is_text() && takes_terms(s) && s.module != "table") {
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

#[test]
fn foreign_declarations_and_literals() {
    use crate::lang::types::{Spelling, foreign_type, foreign_types};
    let read = |item: &str, before: &[crate::lang::types::ForeignType]| foreign_type(item, "m", Some("d".into()), before);
    assert_eq!(read("(foreign @integers int word)", &[]).unwrap().decl(), "(foreign @integers int word)");
    assert_eq!(read("(foreign @strings name str)", &[]).unwrap().spelling, Some(Spelling::Strings));
    assert_eq!(read("(foreign count word)", foreign_types()).unwrap().spelling, None);
    for (item, msg) in [
        ("(foreign @integers int word)", "@integers is declared on num and on int: one type has it"),
        ("(foreign @strings name str)", "@strings is declared on text and on name: one type has it"),
        ("(foreign @brackets (vec a) seq)", "@brackets is declared on array and on vec: one type has it"),
    ] {
        assert_eq!(read(item, foreign_types()).unwrap_err(), msg);
    }
    for (item, msg) in [
        ("(foreign @integers int str)", "int: @integers needs the carrier word; found str"),
        ("(foreign @strings name obj)", "name: @strings needs the carrier str; found obj"),
        ("(foreign @integers @strings n word)", "n: a type has one spelling; found @integers and @strings"),
        ("(foreign @brackets @integers (w a) seq)", "w: a type has one spelling; found @brackets and @integers"),
        ("(foreign @brackets (w a) obj)", "w: @brackets needs the carrier seq; found obj"),
        ("(foreign @brackets (w a b) seq)", "w: seq carries the values of the one parameter of a type, as in (array a)"),
        ("(foreign @integers (w a) word)", "w: @integers is on a type without parameters"),
        ("(foreign @floats f word)", "f: unknown attribute @floats; known: @integers @strings @brackets"),
        ("(foreign w seq)", "w: seq carries the values of the one parameter of a type, as in (array a)"),
        ("(foreign w words)", "w: unknown carrier words; carriers: word str seq obj"),
    ] {
        assert_eq!(read(item, &[]).unwrap_err(), msg);
    }
    assert_eq!((Spelling::Integers.ty(), Spelling::Strings.ty(), Spelling::Brackets.ty()), (Some(Ty::num_ref()), Some(Ty::text_ref()), None));
    assert_eq!(read("(foreign @brackets (vec a) seq)", &[]).unwrap().decl(), "(foreign @brackets (vec a) seq)");
    assert_eq!(read("(foreign (set a) seq)", foreign_types()).unwrap().spelling, None);
    assert_eq!((Ty::parse("[num]").unwrap(), Ty::parse("[num]").unwrap().to_string()), (Ty::parse("(array num)").unwrap(), "[num]".to_string()));
    assert_eq!(get("inf").unwrap().decl(), "(extern @pure (inf) num)");
    assert_eq!(constant(builtin("num.inf").unwrap()), Some(crate::lang::ast::Lit::Word(u64::MAX)));
    assert_eq!(constant(builtin("time.clock").unwrap()), None, "clock is not @pure");
    assert_eq!(constant(builtin("list.empty").unwrap()), None, "[a] is no literal type");
}
