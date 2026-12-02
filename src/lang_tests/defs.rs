use crate::lang::defs::*;
use crate::lang::ast::{Fun, Lit, Pipe, show};
use crate::passes::Passes;

#[test]
fn a_def_call_is_an_application() {
    crate::lang_tests::mba_names();
    let p = Passes::parse("(def (f n:num) n + 1) (def (g p:[term]->[term] x) x | p | rewrite) prepass=(if (f 2) (g (tfunc tfunc_lims)) id)").unwrap();
    let Pipe::App(Fun::Builtin(b), args) = &p.prepass() else { panic!("{:?}", p.prepass()) };
    assert_eq!(b.name, "if");
    let Some((f, [two])) = args[0].call() else { panic!("{:?}", args[0]) };
    assert_eq!((f.def.name.as_str(), two), ("f", &Pipe::Lit(Lit::Word(2))));
    let Some((g, [tfunc])) = args[1].call() else { panic!("{:?}", args[1]) };
    assert_eq!((g.def.name.as_str(), show(tfunc).as_str()), ("g", "(tfunc tfunc_lims)"));
    assert_eq!(show(&p.prepass()), "(if (f 2) (g (tfunc tfunc_lims)) id)");
}

#[test]
fn inline_calls_run_in_place_where_that_is_the_same() {
    crate::lang_tests::mba_names();
    let p = Passes::parse("(def @inline (k n p:[term]->[term]) (if (n > 1) p id)) (def @inline (two r:[term] p:[term]->[term]) p | (union id r)) prepass=(r = id) | (filter (size < (else 0 (size (main r))))) | (k 2 rewrite) | (k time_limit rewrite) | (two r rewrite) | (two r (r = id)) | main").unwrap();
    let mut shown = Vec::new();
    any(&p.prepass(), false, &mut |q| {
        if let Some((c, args)) = q.call().filter(|(c, _)| c.def.inline) {
            shown.push(format!("{}: {}", c.def.name, c.direct(args).map_or("-".into(), |d| show(d))));
        }
        false
    });
    assert_eq!(shown, ["main: (index 0)", "else: (case (some v) v none 0)", "k: (if (2 > 1) rewrite id)", "k: (if (time_limit > 1) rewrite id)", "two: -", "two: -", "main: (index 0)"]);
    assert_eq!(show(&p.prepass()), "r = id | (filter (size < (else 0 (size (main r))))) | (k 2 rewrite) | (k time_limit rewrite) | (two r rewrite) | (two r (r = id)) | main", "printed as written");
}

#[test]
fn a_definition_read_alone_takes_what_its_steps_take() {
    crate::lang_tests::mba_names();
    let item = "(def (f k:num t) t | (if (size <= k) (lowbits lowbits_lims) id))";
    let d = parse_definition(item, &crate::lang_tests::MBA_DEFS, &mut Vec::new()).unwrap();
    assert_eq!(d.in_ty, crate::lang::types::Ty::parse("term").unwrap(), "the condition reads an element, which the last parameter is");
}
