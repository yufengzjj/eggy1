use crate::lang::elab::*;
use crate::lang::ast::{Fun, Holds, Pipe, Slot, show};
use crate::lang::builtins::resolve;
use crate::lang::defs::{Defs, def_sig};
use crate::lang::lexer::Tok;
use crate::lang::types::Ty;
use crate::lang::vars::{INF, var_index};
use std::sync::Arc;
use crate::lang::ast::{Lit, op_of, pretty};
use crate::lang::builtins::{all, sample};
use crate::lang::defs::parse_definition;
use crate::lang::lexer::lex;
use crate::passes::Passes;

/// The call of the built-in the operator `o` names with the operands `args`.
fn op(o: &str, args: Vec<Pipe>) -> Pipe {
    Pipe::App(Fun::Builtin(crate::lang::names::builtin(o).unwrap()), args.into())
}

/// `s` parsed with the names `mba.pipe` defines (`rewrite`, `prepass_steps`, ...), as a
/// pipeline on one term, where a function of a term reads it.
fn parse(s: &str) -> Result<Pipe, String> {
    parse_on(s, &crate::passes::DEFAULT.1, &mut Vec::new(), crate::lang::types::Ty::term())
}

#[test]
fn defaults_read_back() {
    crate::passes::mba_names();
    let d = Passes::default();
    for (name, p) in [("pipeline", &d.pipeline()), ("prepass", &d.prepass()), ("polish", &d.polish()), ("rewrite", &d.rewrite()), ("simba", &d.simba())] {
        for s in [show(p), pretty(p)] {
            assert_eq!(Passes::parse(&format!("{name}={s}")).unwrap(), d, "{s}");
        }
    }
}

#[test]
fn number_pipelines_and_explicit_inputs() {
    crate::passes::mba_names();
    let cond = |s: &str| match parse(&format!("(if {s} id id)")).unwrap() {
        Pipe::App(_, args) => args[0].clone(),
        p => panic!("{p:?}"),
    };
    let main = parse("main").unwrap();
    let unshift_size = Pipe::Seq(vec![Pipe::app("unshift", vec![]), main.clone(), Pipe::app("size", vec![]), Pipe::app("else", vec![Pipe::Lit(Lit::Word(0))])]);
    let gt = cond("((unshift | main | size | (else 0)) > 3)");
    assert_eq!(op_of(&gt).map(|(o, a)| (o.to_string(), a.to_vec())), Some((">".to_string(), vec![unshift_size.clone(), Pipe::Lit(Lit::Word(3))])), "a pipeline that ends in a number is a sequence");
    let Pipe::Seq(main_g) = parse("g = id | (main g)").unwrap() else { panic!() };
    let main_g = &main_g[1];
    assert_eq!(parse("g = id | (if (else 0 (mixed (main g))) id id)").unwrap(), Pipe::Seq(vec![Pipe::Bind(Slot::Local("g".into(), Holds::Value), Arc::new(Pipe::id()), Default::default()), Pipe::app("if", vec![Pipe::app("else", vec![Pipe::Lit(Lit::Word(0)), Pipe::app("mixed", vec![main_g.clone()])]), Pipe::id(), Pipe::id()])]), "the written last parameter follows the other arguments");
    assert_eq!(cond("(mixed (unshift))"), Pipe::app("mixed", vec![Pipe::app("unshift", vec![])]));
    assert_eq!(cond("(else 0 (size main))"), Pipe::app("else", vec![Pipe::Lit(Lit::Word(0)), Pipe::app("size", vec![main])]), "main alone where a term is wanted is main of the previous step's output");
    for s in ["(if (((lowbits lowbits_lims) | main | size | (else 0)) > 3) id id)", "g = id | (if (else 0 (mixed (main g))) id id)", "g = id | (if ((else 0 ((main g) | mixed)) + (minimal minimal_lims g) + (else 0 (size (list.index 1 g)))) id id)", "(if (rewrite | (minimal minimal_lims)) id id)", "g = id | (if (same (main g) main) id id)", "(if (else 0 (size main)) id id)", "main | (prepass id)"] {
        assert_eq!(show(&parse(s).unwrap()), s, "{s}");
    }
}

#[test]
fn forms_and_conditions() {
    crate::passes::mba_names();
    let same = |a: &str, b: &str| assert_eq!(parse(a).unwrap(), parse(b).unwrap(), "{a}");
    same("(lowbits lowbits_lims) | rewrite | (tfunc tfunc_lims)", "((lowbits lowbits_lims) | rewrite | (tfunc tfunc_lims))");
    same("(if (else 0 (mixed main)) rewrite (union id))", "(if (else 0 (mixed main)) rewrite (union id))");
    same("(if (!(minimal minimal_lims) || (else 0 (tiny main))) (rewrite | (tfunc tfunc_lims)) (union id))", "(if (!(minimal minimal_lims) || ((else 0 (tiny main)))) (rewrite | (tfunc tfunc_lims)) (union id))");
    same("(filter (mul >= 4 && vars < 3))", "(filter ((mul >= 4) && (vars < 3)))");
    same("use_lowbits = 0 | use_relate = 0", "(use_lowbits = 0) | (use_relate = 0)");
    same("(repeat restarts (prepass prepass_steps) | (egglog \"round\" iter_limit match_limit ban_length trace))", "((repeat restarts (prepass prepass_steps)) | (egglog \"round\" iter_limit match_limit ban_length trace))");
    same("# comment
(best 2 rewrite (scope unshift)) # more", "(best 2 rewrite (scope unshift))");
    let p = parse("(filter (size > (else 0 (size (main f))) * 3/4 || (same (main r))))").unwrap();
    let Pipe::App(_, f) = &p else { panic!("{p:?}") };
    let Some(("||", cs)) = op_of(&f[0]) else { panic!("{p:?}") };
    let main = |r: &str| {
        let Pipe::App(_, a) = parse(&format!("(filter (else 0 (size (main {r}))))")).unwrap() else { panic!() };
        let Pipe::App(_, e) = &a[0] else { panic!() };
        let Pipe::App(_, m) = &e[1] else { panic!() };
        m[0].clone()
    };
    assert_eq!(cs[1], Pipe::app("same", vec![main("r")]));
    let three_quarters = op("/", vec![op("*", vec![Pipe::app("else", vec![Pipe::Lit(Lit::Word(0)), Pipe::app("size", vec![main("f")])]), Pipe::Lit(Lit::Word(3))]), Pipe::Lit(Lit::Word(4))]);
    assert_eq!(op_of(&cs[0]).map(|(o, a)| (o.to_string(), a.to_vec())), Some((">".to_string(), vec![Pipe::app("size", vec![]), three_quarters])));
    for ok in [
        "(if !((minimal minimal_lims) && (else 0 (tiny main))) id id)",
        "(filter (any (mul >= 2)))",
        "(filter (all !tiny && size * 2 + 1 <= (else 0 (size (main t))) - vars))",
        "(repeat (restarts - 1) (prepass prepass_steps))",
        "(best (keep + 1) id)",
        "(if ((else inf (size main)) < split_size) id id)",
        "(repeat_smaller (2 * 4) id)",
        "(filter !(same (main r)))",
        "(if (else 0 (mul main)) id id)",
        "(filter (mul + tiny))",
        "(repeat (else 0 (mixed main)) id)",
        "(if (((else 0 (mul main)) >= 4) + 1) id id)",
        "(best ((else 0 (size main)) > 3) id)",
        "(if (inf > (else 0 (size main))) id id)",
        "(repeat (time_limit / 2 - ((else 0 (mul main)) < 1)) id)",
        "main | (if (else 0 mixed) id id)",
        "main | (if (else 0 size) id id)",
    ] {
        let p = parse(ok).unwrap();
        assert_eq!(parse(&show(&p)).unwrap(), p, "{ok}: {}", show(&p));
    }
    assert_eq!(show(&parse("(if !((else 0 (mul main)) < 1 || (else 0 (tiny main))) id id)").unwrap()), "(if !((else 0 (mul main)) < 1 || (else 0 (tiny main))) id id)");
    assert_eq!(show(&parse("(repeat (2 * (keep + 1)) id)").unwrap()), "(repeat (2 * (keep + 1)) id)");
}

#[test]
fn numbers_and_hyphens() {
    crate::passes::mba_names();
    let p = parse("id | split_runs = size-mul").unwrap();
    let Pipe::Seq(steps) = &p else { panic!() };
    assert_eq!(steps[1], Pipe::assign(var_index("split_runs").unwrap(), op("-", vec![Pipe::app("size", vec![]), Pipe::app("mul", vec![])])));
    assert_eq!(parse("id | (if (restarts-1 > size-mul) id id)").unwrap(), parse("id | (if (restarts - 1 > size - mul) id id)").unwrap());
    assert_eq!(parse("(if 1 empty distinct)").unwrap(), Pipe::app("if", vec![Pipe::Lit(Lit::Word(1)), resolve("empty").unwrap(), resolve("distinct").unwrap()]));
    for ok in ["(if 1 empty rewrite)", "(filter !0)", "(if (any 1) empty rewrite)", "(if (1 && (else 0 (mixed main))) id id)"] {
        let p = parse(ok).unwrap();
        assert_eq!(parse(&show(&p)).unwrap(), p, "{ok}: {}", show(&p));
    }
    assert_eq!(show(&parse("(if 1 empty rewrite)").unwrap()), "(if 1 empty rewrite)");
}

#[test]
fn assignments() {
    crate::passes::mba_names();
    let same = |a: &str, b: &str| assert_eq!(parse(a).unwrap(), parse(b).unwrap(), "{a}");
    let at = |n: &str| var_index(n).unwrap();
    let assign = |n: &str, v: Pipe| Pipe::assign(at(n), v);
    assert_eq!(parse("split_runs = 4").unwrap(), assign("split_runs", Pipe::Lit(Lit::Word(4))));
    same("split_runs=4 | rewrite", "split_runs = 4 | rewrite");
    same("(split_runs=4)", "split_runs   =   4");
    let p = parse("split_runs = vars * 2 + 1 | (split_bits split_lims rewrite)").unwrap();
    let rhs = op("+", vec![op("*", vec![Pipe::app("vars", vec![]), Pipe::Lit(Lit::Word(2))]), Pipe::Lit(Lit::Word(1))]);
    assert_eq!(p, Pipe::Seq(vec![assign("split_runs", rhs), parse("(split_bits split_lims rewrite)").unwrap()]));
    assert_eq!(parse("rewrites = inf").unwrap_err(), "rewrites holds counter, so it cannot be bound to num: inf gives num");
    assert_eq!(parse("use_relate = 0").unwrap(), assign("use_relate", Pipe::Lit(Lit::Word(0))));
    assert_eq!(parse("use_relate = inf").unwrap(), assign("use_relate", Pipe::Lit(Lit::Word(INF))));
    assert_eq!(parse("split_runs = inf + 1").unwrap(), assign("split_runs", op("+", vec![Pipe::Lit(Lit::Word(INF)), Pipe::Lit(Lit::Word(1))])));
    assert_eq!(parse("split_runs = mixed").unwrap(), assign("split_runs", Pipe::app("mixed", vec![])));
    same("(if mixed split_runs = 3 id)", "(if mixed (split_runs = 3) id)");
    same("(union split_runs = 3 rewrite)", "(union (split_runs = 3) rewrite)");
    same("semi_leaves = split_runs - 1 | rewrite", "semi_leaves = (split_runs - 1) | rewrite");
    for ok in [
        "split_runs = 4 | rewrite",
        "split_runs = vars * 2 | (split_bits split_lims rewrite)",
        "rewrites = (counter 8 rewrites) | use_relate = 0 | relate_parts = 1 | time_limit = (else 0 (size (main t))) * 10 | rewrite",
        "(if mixed semi_leaves = 2 (time_limit = inf | (lowbits lowbits_lims)))",
        "(best 1 (bit_split_budget = (counter cand_bit_splits bit_split_budget) | rewrite) (time_limit = time_limit / 2 | rewrite))",
        "semi_shapes = 0 | rewrite",
        "keep = 1 | restarts = restarts - 1 | iter_limit = 3 | match_limit = 8 | prove_minimal = 0 | rewrite",
        "(if (rerun_input && printed && !use_relate) id id)",
        "split_runs = use_relate + relate_parts | rewrite",
    ] {
        let p = parse(ok).unwrap();
        assert_eq!(parse(&show(&p)).unwrap(), p, "{ok}: {}", show(&p));
        assert_eq!(parse(&pretty(&p)).unwrap(), p, "{ok}: {}", pretty(&p));
    }
    assert_eq!(show(&parse("split_runs=vars*2|rewrite").unwrap()), "split_runs = vars * 2 | rewrite");
}

#[test]
fn every_builtin_parses_to_its_application() {
    crate::passes::mba_names();
    for s in all().iter().filter(|s| !s.result.is_text() && super::builtins::takes_terms(s) && s.module != "table") {
        let call = sample(s);
        let p = match s.result.is_num() {
            true => {
                let Pipe::App(_, args) = parse(&format!("(filter {call})")).unwrap_or_else(|e| panic!("{call}: {e}")) else { panic!("{call}") };
                args[0].clone()
            }
            false if s.result.positions().is_some() => match parse(&format!("{call} | (tuple.index 0)")).unwrap_or_else(|e| panic!("{call}: {e}")) {
                Pipe::Seq(ps) => ps[0].clone(),
                p => panic!("{call}: {p:?}"),
            },
            false => parse(&call).unwrap_or_else(|e| panic!("{call}: {e}")),
        };
        match &p {
            Pipe::App(Fun::Builtin(b), _) => assert_eq!(b.name, s.name, "{}", s.decl()),
            Pipe::Seq(_) => assert_eq!(s.name, "seq"),
            Pipe::Lit(l) => assert_eq!(Some(l), crate::lang::builtins::constant(crate::lang::builtins::builtin(&s.full()).unwrap()).as_ref(), "{} is folded", s.decl()),
            p => panic!("{}: {p:?}", s.decl()),
        }
    }
    for s in all().iter().filter(|s| s.result.is_text()) {
        let tops = parse_statement(&format!("(parse \"i64\" \"x\") | {}", s.name), None, &Defs::default(), &mut TopNames::default(), &mut Vec::new()).unwrap();
        assert!(matches!(&tops.last().unwrap().pipe, Pipe::App(Fun::Builtin(b), _) if b.name == s.name), "{}", s.decl());
    }
}

#[test]
fn calls_follow_signatures() {
    crate::passes::mba_names();
    let same = |a: &str, b: &str| assert_eq!(parse(a).unwrap(), parse(b).unwrap(), "{a}");
    let id = Pipe::id;
    let global = |n: &str| Pipe::global(var_index(n).unwrap());
    assert_eq!(parse("(egglog \"later\" 1 match_limit ban_length 0)").unwrap(), Pipe::app("egglog", vec![Pipe::Lit(Lit::Str("later".into())), Pipe::Lit(Lit::Word(1)), global("match_limit"), global("ban_length"), Pipe::Lit(Lit::Word(0))]));
    same("(repeat 3 (lowbits lowbits_lims) | rewrite)", "(repeat 3 (lowbits lowbits_lims)) | rewrite");
    same("(tag \"t\" 0 (lowbits lowbits_lims) | rewrite)", "(tag \"t\" 0 (lowbits lowbits_lims)) | rewrite");
    same("(union (lowbits lowbits_lims) | rewrite)", "(union (lowbits lowbits_lims)) | rewrite");
    same("(if (size) id id)", "(if size id id)");
    same("(use_relate = 0 | rewrite)", "use_relate = 0 | rewrite");
    same("(rewrite | unshift)", "rewrite | unshift");
    assert_eq!(parse("(if (size + 1) id id)").unwrap(), Pipe::app("if", vec![op("+", vec![Pipe::app("size", vec![]), Pipe::Lit(Lit::Word(1))]), id(), id()]));
    same("(filter (any mul > 1 && tiny))", "(filter (any (mul > 1 && tiny)))");
    assert_eq!(parse("(if use_lowbits id id)").unwrap(), Pipe::app("if", vec![Pipe::global(var_index("use_lowbits").unwrap()), id(), id()]), "a switch in an expression");
    for (bad, msg) in [
        ("(save t)", "unknown name save"),
    ] {
        let e = parse(bad).unwrap_err();
        assert!(e.contains(msg), "{bad}: {e}");
    }
}

#[test]
fn a_slash_between_names_divides() {
    crate::passes::mba_names();
    let same = |a: &str, b: &str| assert_eq!(parse(a).unwrap(), parse(b).unwrap(), "{a}");
    same("split_runs = split_runs/2 | rewrite", "split_runs = split_runs / 2 | rewrite");
    same("(if (size/2 > vars/3) id id)", "(if (size / 2 > vars / 3) id id)");
    assert!(lex("semi_shapes").unwrap() == [Tok::Name("semi_shapes".into())] && lex("a/b").unwrap().len() == 3, "names have no /");
}

#[test]
fn list_assignments() {
    crate::passes::mba_names();
    let bind = |n: &str, p: &str| Pipe::Bind(Slot::Local(n.into(), Holds::Value), Arc::new(parse(p).unwrap()), Default::default());
    assert_eq!(parse("t = ((lowbits lowbits_lims) | unshift)").unwrap(), bind("t", "(lowbits lowbits_lims) | unshift"));
    assert_eq!(parse("t = rewrite | unshift").unwrap(), Pipe::Seq(vec![bind("t", "rewrite"), parse("unshift").unwrap()]));
    assert_eq!(parse("t = u | rewrite").unwrap(), Pipe::Seq(vec![Pipe::Bind(Slot::Local("t".into(), Holds::Value), Arc::new(list("u".into())), Default::default()), parse("rewrite").unwrap()]), "t = u binds u's list");
    assert_eq!(show(&parse("(u = id) | t = (u | unshift)").unwrap()), "u = id | t = (u | unshift)");
    assert_eq!(parse("t = unshift").unwrap(), bind("t", "unshift"), "unshift after a list variable is the pass");
    assert_eq!(parse("t = (use_relate = 0 | rewrite)").unwrap(), bind("t", "use_relate = 0 | rewrite"));
    assert_eq!(parse("t = (best 1 id rewrite)").unwrap(), bind("t", "(best 1 id rewrite)"));
    assert!(matches!(parse("keep = keep + 1").unwrap(), Pipe::Bind(Slot::Global(_), _, _)), "a variable that holds a number takes an expression");
    assert!(matches!(parse("use_relate = (size > 3)").unwrap(), Pipe::Bind(Slot::Global(_), _, _)));
    for s in ["t = ((lowbits lowbits_lims) | unshift) | (t | rewrite)", "t = rewrite | unshift", "(if mixed (t = rewrite) id) | u = (v = t) | (filter (same (main u)))", "t = u | rewrite"] {
        assert_eq!(show(&parse(s).unwrap()), s, "{s}");
        assert_eq!(parse(&show(&parse(s).unwrap())).unwrap(), parse(s).unwrap(), "{s}");
    }
    let d = parse_definition("(def (f p:[term]->[term] g:[term]) g | p)", &Defs::default(), &mut Vec::new()).unwrap();
    assert_eq!((d.input.as_deref(), def_sig(&d.name, &d.params).to_string().as_str()), (Some("g"), "(f p:[term]->[term] g:[term]) [term]"), "a last list parameter the body starts with is its input");
}

#[test]
fn nested_assignments_parse_once() {
    crate::passes::mba_names();
    let (mut list, mut number) = ("rewrite".to_string(), "keep = 1".to_string());
    for i in 0..24 {
        list = format!("t{i} = ({list} | unshift)");
        number = format!("keep = (use_relate = 0 | ({number}) | size) + 1");
    }
    let start = std::time::Instant::now();
    for s in [&list, &number] {
        let p = parse(s).unwrap();
        assert_eq!(parse(&show(&p)).unwrap(), p, "{s}");
    }
    assert!(matches!(parse(&number).unwrap(), Pipe::Bind(Slot::Global(_), _, _)));
    assert!(matches!(parse(&list).unwrap(), Pipe::Bind(Slot::Local(_, Holds::Value), _, _)));
    assert!(start.elapsed() < std::time::Duration::from_secs(2), "{:?}", start.elapsed());
    for (s, msg) in [("keep = (((lowbits lowbits_lims) | size) + 1)", ""), ("t = (((lowbits lowbits_lims) | unshift) | (tfunc tfunc_lims))", ""), ("t = (((lowbits lowbits_lims) | size) | (tfunc tfunc_lims))", "tfunc takes t:term; here it gets a num"), ("t = (u)", "unknown name u")] {
        match parse(s) {
            Ok(_) => assert!(msg.is_empty(), "{s}"),
            Err(e) => assert!(!msg.is_empty() && e.contains(msg), "{s}: {e}"),
        }
    }
}

#[test]
fn operators_are_applications_of_builtins() {
    crate::passes::mba_names();
    let p = parse("(filter (size + 1 > 2 && !mixed || vars == 3))").unwrap();
    let Pipe::App(_, f) = &p else { panic!("{p:?}") };
    let Some(("||", ors)) = op_of(&f[0]) else { panic!("{p:?}") };
    let Some(("&&", ands)) = op_of(&ors[0]) else { panic!("{p:?}") };
    assert!(matches!(op_of(&ands[1]), Some(("!", [_]))));
    let Pipe::App(Fun::Def(gt), args) = &ands[0] else { panic!("{p:?}") };
    assert!(gt.def.inline && gt.def.full() == "num.>", "> is the @inline def of num");
    assert_eq!(&args[..], &[op("+", vec![Pipe::app("size", vec![]), Pipe::Lit(Lit::Word(1))]), Pipe::Lit(Lit::Word(2))]);
    assert_eq!(show(&p), "(filter (size + 1 > 2 && !mixed || vars == 3))", "printed infix as written");
    assert!(crate::lang::builtins::get("&&").unwrap().params[1].ty == Ty::func(Ty::Var(0), Ty::num()), "&& and || declare their later operands as functions");
    assert!(parse("(+ 1 2)").is_err() && resolve("+").is_none(), "an operator is written infix only");
}

#[test]
fn every_variable_binds_with_one_node() {
    crate::passes::mba_names();
    let p = parse("keep = 2 | n = (size * 2) | t = rewrite | f:term->num = (size <= n) | (filter f) | (repeat n t)").unwrap();
    let Pipe::Seq(steps) = &p else { panic!("{p:?}") };
    let slots: Vec<&Slot> = steps[..4].iter().map(|s| if let Pipe::Bind(x, _, _) = s { x } else { panic!("{s:?}") }).collect();
    assert_eq!(slots[0], &Slot::Global(var_index("keep").unwrap()));
    assert_eq!(slots[1], &Slot::Local("n".into(), Holds::Value));
    assert_eq!(slots[2], &Slot::Local("t".into(), Holds::Value));
    assert_eq!(slots[3], &Slot::Local("f".into(), Holds::Fn(Ty::parse("term->num").unwrap(), Default::default())));
    let Pipe::App(_, filter) = &steps[4] else { panic!() };
    assert_eq!(filter[0], Pipe::Var(Slot::Local("f".into(), Holds::Fn(Ty::parse("term->num").unwrap(), Default::default()))), "a read has the slot its binding has");
    assert_eq!(show(&p), "keep = 2 | n = size * 2 | t = rewrite | f:term->num = size <= n | (filter f) | (repeat n t)");
}
