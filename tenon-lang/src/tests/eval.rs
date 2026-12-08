//! What evaluation reads of the syntax tree: arguments kept between calls, functions that read
//! their run.

use super::syntax::probe;
use crate::sema::ast::{Fun, Pipe};

#[test]
fn pure_arguments() {
    let arg = |s: &str| {
        let (c, p) = probe("lim = 3
tb = (new_table |> (put 1 5))", "num", &format!("(put 1 {s} new_table)")).unwrap_or_else(|e| panic!("{s}: {e}"));
        let call = match &p {
            Pipe::Seq(ps) => ps.last().expect("a step"),
            p => p,
        };
        let Pipe::App(_, args) = call else { panic!("{p:?}") };
        (c, args[1].clone())
    };
    for (s, pure) in [("lim", true), ("(count (put lim (4 + clock) new_table))", false), ("(count (put lim (lim - 1) new_table))", true)] {
        let (c, a) = arg(s);
        assert_eq!(crate::sema::check::pure(&a, &c.defs), pure, "{s}");
    }
    for (s, reusable) in [("lim", true), ("(else 0 (get 1 tb))", true), ("((get 1 tb) |> (else 0))", true), ("(case (some v) v none 0 (get 1 tb))", true), ("(else probe_in (get 1 tb))", false)] {
        let (c, a) = arg(s);
        assert_eq!(crate::sema::check::reusable(&a, &c.defs), reusable, "{s}");
    }
}

#[test]
fn an_inline_call_reads_the_names_it_binds_as_its_own() {
    let on_first = "(def @inline (on_first d f g:[num]) g |> (index 0) |> (case some f none d))";
    let (_, p) = probe(on_first, "[num]", "r = distinct |> (union (on_first empty list.one) (on_first r list.one))").unwrap();
    let mut args = Vec::new();
    crate::sema::defs::any(&p, false, &mut |q| {
        if let Pipe::App(Fun::Builtin(b), a) = q
            && b.name == "union"
        {
            args = a.to_vec();
        }
        false
    });
    let closed: Vec<bool> = args.iter().map(|a| crate::host::fun::closed(a, &mut Default::default())).collect();
    assert_eq!(closed, [true, false], "the second reads r, a variable of the run");
}
