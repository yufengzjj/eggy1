//! The syntax trees programs read to, with std's functions and `table`'s.

use crate::sema::ast::{Fun, Holds, Lit, Pipe, Slot, op_of, show};
use crate::parse::lexer::{Tok, lex};
use crate::sema::program::Compiled;
use crate::parse::source::Program;
use crate::types::Ty;

/// The program `source` after `(import "table")` and the junctions of the language files,
/// read and checked.
pub(super) fn compiled(source: &str) -> Result<Compiled, String> {
    super::install();
    let mut p = Program::new();
    let flow = "(import \"tests/lang/imports/flow.tn\")";
    p.read(format!("(import \"table\")\n{flow}\n{source}")).map_err(|e| e.to_string())?;
    p.finish().map(|(c, _)| c).map_err(|e| e.to_string())
}

/// The program of the items `before` and `(def (probe probe_in:IN) probe_in |> s)`, and `s` as
/// it reads there: the body of `probe` as a pipeline on its last parameter.
pub(super) fn probe(before: &str, input: &str, s: &str) -> Result<(Compiled, Pipe), String> {
    let c = compiled(&format!("{before}\n(def (probe probe_in:{input}) probe_in |>\n{s}\n)"))?;
    let d = c.defs.iter().rev().find(|d| d.is_full(crate::sym::Full::of_text("program.probe"))).expect("the def probe");
    let p = (*d.pipeline).clone();
    Ok((c, p))
}

/// `s` read as the body of `probe` on `input`, without items before it.
fn read(input: &str, s: &str) -> Pipe {
    probe("", input, s).unwrap_or_else(|e| panic!("{s}: {e}")).1
}

/// The integer literal `n`, written in decimal.
fn word(n: u64) -> Pipe {
    Pipe::Lit(Lit::Word(n, Ty::parse("num").unwrap(), n.to_string().as_str().into()))
}

/// The string literal of content `s` as the program `c` converts it.
fn text(c: &Compiled, s: &str) -> Pipe {
    let id = c.globals.literals.iter().position(|l| &*l.text == s).expect("a literal");
    Pipe::Lit(Lit::Conv(id, Ty::parse("text").unwrap(), crate::parse::lexer::quoted(s).as_str().into()))
}

/// The built-in `name` applied to `args`.
fn app(name: &str, args: Vec<Pipe>) -> Pipe {
    let b = crate::host::builtins::builtin(crate::sym::Full::of_text(name)).unwrap_or_else(|| panic!("no built-in {name}"));
    Pipe::App(Fun::Builtin(b), args.into())
}

/// The call of the built-in the operator `o` names with the operands `args`.
fn op(o: &str, args: Vec<Pipe>) -> Pipe {
    Pipe::App(Fun::Builtin(crate::parse::names::builtin(crate::sym::Sym::of(o)).unwrap()), args.into())
}

/// The value variable `n` bound to `p`.
fn bind(n: &str, p: Pipe) -> Pipe {
    Pipe::Bind(Slot::Local(crate::sym::Sym::of(n).into(), Holds::Value), p.into(), Default::default())
}

/// The position of the global variable `program.NAME`.
fn global(c: &Compiled, name: &str) -> usize {
    c.in_names(|| crate::interp::vars::var_index(crate::sym::Sym::of(name))).unwrap_or_else(|| panic!("no variable {name}"))
}

/// The steps of the sequence `p`.
fn steps(p: &Pipe) -> &[Pipe] {
    match p {
        Pipe::Seq(steps) => steps,
        p => panic!("no sequence: {p:?}"),
    }
}

/// The arguments of the call `p`.
fn args(p: &Pipe) -> &[Pipe] {
    match p {
        Pipe::App(_, args) => args,
        p => panic!("no call: {p:?}"),
    }
}

#[test]
fn a_def_call_is_an_application() {
    let defs = "(def (f n:num) n + 1)\n(def (g p:[num]->[num] x) x |> p |> distinct)";
    let (c, p) = probe(defs, "[num]", "(if (f 2) (g (filter id)) id)").unwrap();
    let Pipe::App(Fun::Builtin(b), args) = &p else { panic!("{p:?}") };
    assert_eq!(b.name, "if");
    let Some((f, [two])) = args[0].call() else { panic!("{:?}", args[0]) };
    assert_eq!((f.def.name.as_str(), two), ("f", &word(2)));
    let Some((g, [filter])) = args[1].call() else { panic!("{:?}", args[1]) };
    assert_eq!((g.def.name.as_str(), show(filter).as_str()), ("g", "(filter id)"));
    assert_eq!(c.in_names(|| show(&p)), "(if (f 2) (g (filter id)) id)");
}

#[test]
fn inline_calls_run_in_place_where_that_is_the_same() {
    let defs = "lim = 3\n(def @inline (k n p:[num]->[num]) (if (n > 1) p id))\n(def @inline (two r:[num] p:[num]->[num]) p |> (union id r))";
    let s = "r = distinct |> (filter (id < (else 0 (index 0 r)))) |> (k 2 distinct) |> (k lim distinct) |> (two r distinct) |> (two r (r = distinct))";
    let (c, p) = probe(defs, "[num]", s).unwrap();
    let mut shown = Vec::new();
    crate::sema::defs::any(&p, false, &mut |q| {
        if let Some((call, args)) = q.call().filter(|(call, _)| call.def.inline) {
            let direct = call.direct(args).map_or("-".into(), |d| c.in_names(|| show(d)));
            shown.push(format!("{}: {direct}", call.def.name));
        }
        false
    });
    assert_eq!(shown, ["else: -", "k: (if (2 > 1) distinct id)", "k: (if (lim > 1) distinct id)", "two: -", "two: -"]);
    assert_eq!(c.in_names(|| show(&p)), s, "printed as written");
}

#[test]
fn every_variable_binds_with_one_node() {
    let s = "keep = 2 |> n = (count * 2) |> t = (put 1 2) |> f:(table num num)->num = (count <= n) |> (if f id id) |> t";
    let (c, p) = probe("keep = 0", "(table num num)", s).unwrap();
    let steps = steps(&p);
    let slots: Vec<&Slot> = steps[..4].iter().map(|s| if let Pipe::Bind(x, _, _) = s { x } else { panic!("{s:?}") }).collect();
    let f = Slot::Local(crate::sym::Sym::of("f").into(), Holds::Fn(Ty::parse("(table num num)->num").unwrap(), Default::default()));
    assert_eq!(slots, [&Slot::Global(global(&c, "keep")), &Slot::Local(crate::sym::Sym::of("n").into(), Holds::Value), &Slot::Local(crate::sym::Sym::of("t").into(), Holds::Value), &f]);
    assert_eq!(args(&steps[4])[0], Pipe::Var(f), "a read has the slot its binding has");
    assert_eq!(c.in_names(|| show(&p)), "keep = 2 |> n = count * 2 |> t = (put 1 2) |> f:(table num num)->num = count <= n |> (if f id id) |> t");
}

#[test]
fn print_and_assert_name_what_they_read() {
    let (_, p) = probe("(def (size t:(table num num)) t |> count)", "(table num num)", "n = size + 1 |> (print n size)").unwrap();
    let print = args(&steps(&p)[1]);
    assert!(matches!(&print[0], Pipe::Var(Slot::Local(n, Holds::Value)) if n == "n"));
    assert!(matches!(&print[1], Pipe::App(Fun::Def(c), a) if c.def.name == "size" && a.is_empty()));
}

#[test]
fn number_pipelines_and_written_last_parameters() {
    let gt = args(&read("(table num num)", "(if (((put 1 2) |> count) > 3) id id)"))[0].clone();
    let Some((o, ops)) = op_written(&gt) else { panic!("{gt:?}") };
    let (">", [Pipe::Seq(steps), three]) = (o.as_str(), &ops[..]) else { panic!("{gt:?}") };
    let put = app("put", vec![word(1), word(2)]);
    assert_eq!((&steps[..], three), (&[put, app("count", vec![])][..], &word(3)), "a pipeline that ends in a number is a sequence");
    let distinct = || app("distinct", vec![]);
    let index = |mut a: Vec<Pipe>| {
        a.insert(0, word(0));
        app("index", a)
    };
    let g = Pipe::Var(Slot::Local(crate::sym::Sym::of("g").into(), Holds::Value));
    let same = app("same", vec![index(vec![]), index(vec![g])]);
    let p = read("[num]", "g = distinct |> (if (same (index 0) (index 0 g)) distinct distinct)");
    assert_eq!(p, Pipe::Seq([bind("g", distinct()), app("if", vec![same, distinct(), distinct()])].into()), "the written last parameter follows the other arguments");
    assert_eq!(args(&read("(table num num)", "(if (count (id)) id id)"))[0], app("count", vec![app("id", vec![])]));
}

/// The operator `p` is a call of, as written, and its operands.
fn op_written(p: &Pipe) -> Option<(String, Vec<Pipe>)> {
    op_of(p).map(|(_, n, a)| (crate::parse::lexer::written_name(&n).to_string(), a.to_vec()))
}

#[test]
fn operators_nest_by_precedence() {
    let p = read("[num]", "n = 3 |> (filter (id > n * 3/4 || id))");
    let ors = args(&steps(&p)[1])[0].clone();
    let Some((o, cs)) = op_written(&ors) else { panic!("{p:?}") };
    assert_eq!(o, "||");
    let n = Pipe::Var(Slot::Local(crate::sym::Sym::of("n").into(), Holds::Value));
    let three_quarters = op("/", vec![op("*", vec![n, word(3)]), word(4)]);
    assert_eq!(op_written(&cs[0]), Some((">".to_string(), vec![app("id", vec![]), three_quarters])));
    assert_eq!(cs[1], app("id", vec![]));
    let p = read("[num]", "(filter (id + 1 > 2 && !id || id == 3))");
    let Some((o, ors)) = op_written(&args(&p)[0]) else { panic!("{p:?}") };
    assert_eq!(o, "||");
    let Some((o, ands)) = op_written(&ors[0]) else { panic!("{p:?}") };
    assert_eq!(o, "&&");
    assert!(matches!(op_written(&ands[1]), Some((o, a)) if o == "!" && a.len() == 1));
    let Pipe::App(Fun::Def(gt), gt_args) = &ands[0] else { panic!("{p:?}") };
    assert!(gt.def.inline && gt.def.is_full(crate::sym::Full::of_text("num.>")), "> is the @inline def of num");
    assert_eq!(&gt_args[..], &[op("+", vec![app("id", vec![]), word(1)]), word(2)]);
    assert_eq!(show(&p), "(filter (id + 1 > 2 && !id || id == 3))", "printed infix as written");
    let Pipe::App(Fun::Def(and), _) = &ors[0] else { panic!("{p:?}") };
    assert!(and.def.inline && and.def.is_full(crate::sym::Full::of_text("num.&&")) && matches!(and.def.params[1].ty, Ty::Fn(..)), "&& is the @inline def of num, its later operand a function");
    let p = read("[num]", "(filter (id > 1 && id < 3 && id != 2))");
    let Some((o, outer)) = op_written(&args(&p)[0]) else { panic!("{p:?}") };
    assert_eq!(o, "&&");
    assert!(matches!(op_written(&outer[0]), Some((o, _)) if o == "&&"), "a chain nests to the left");
    assert_eq!(show(&p), "(filter (id > 1 && id < 3 && id != 2))");
    assert!(probe("", "num", "(+ 1 2)").is_err() && crate::host::builtins::resolve(crate::sym::Full::of_text("+")).is_none(), "an operator is written infix only");
}

#[test]
fn numbers_and_hyphens() {
    let (c, p) = probe("k = 0", "(table num num)", "id |> k = count-count").unwrap();
    assert_eq!(steps(&p)[1], Pipe::assign(global(&c, "k"), op("-", vec![app("count", vec![]), app("count", vec![])])));
    assert_eq!(probe("k = 0", "(table num num)", "id |> (if (k-1 > count-count) id id)").unwrap().1, probe("k = 0", "(table num num)", "id |> (if (k - 1 > count - count) id id)").unwrap().1);
    let p = read("[num]", "(if 1 empty distinct distinct)");
    let resolve = |n: &str| crate::host::builtins::resolve(crate::sym::Full::of_text(n)).unwrap();
    assert_eq!(p, app("if", vec![word(1), resolve("empty"), resolve("distinct"), app("distinct", vec![])]));
}

#[test]
fn a_slash_between_names_divides() {
    let toks = |s| lex(s).unwrap().into_iter().map(|t| t.tok).collect::<Vec<_>>();
    assert!(toks("semi_shapes") == [Tok::Name("semi_shapes")] && toks("a/b").len() == 3, "names have no /");
    let spaced = |before, after| crate::parse::lexer::Spacing { before, after };
    assert_eq!(toks("a+-b")[1], Tok::Sym("+-", spaced(false, false)), "a run of symbols is one token");
    assert_eq!(toks("x |> num.+. -y")[1..], [Tok::Pipe, Tok::Sym("num.+.", spaced(true, true)), Tok::Sym("-", spaced(true, false)), Tok::Name("y")]);
}

#[test]
fn a_rust_path_takes_its_generic_arguments() {
    let toks = |s| lex(s).unwrap().into_iter().map(|t| t.tok).collect::<Vec<_>>();
    assert_eq!(toks("a::f::<&str> x"), [Tok::Path("a::f::<&str>"), Tok::Name("x")]);
    assert_eq!(toks("Vec::<Vec<u8>>::new"), [Tok::Path("Vec::<Vec<u8>>::new")]);
    assert_eq!(toks("a::f::<u8, u16>")[0], Tok::Path("a::f"), "no white space inside");
}

#[test]
fn tokens_know_where_they_are_written() {
    let spans = |s| lex(s).unwrap().into_iter().map(|t| (t.start, t.end)).collect::<Vec<_>>();
    assert_eq!(spans("x |> num.+. -y"), [(0, 1), (2, 4), (5, 11), (12, 13), (13, 14)]);
    assert_eq!(spans("(f # note\n\u{a0}-> ...)"), [(0, 1), (1, 2), (12, 14), (15, 18), (18, 19)]);
}

#[test]
fn assignments() {
    let globals = "k = 0\nt = (put 1 2 new_table)";
    let at = |s: &str| probe(globals, "num", s).unwrap_or_else(|e| panic!("{s}: {e}"));
    let assign = |s: &str, v: Pipe| {
        let (c, p) = at(s);
        assert_eq!(p, Pipe::assign(global(&c, "k"), v), "{s}");
    };
    assign("k = 4", word(4));
    assign("k = 0xffffffffffffffff", Pipe::Lit(Lit::Word(u64::MAX, Ty::parse("num").unwrap(), "0xffffffffffffffff".into())));
    assert_eq!(show(&at("k = -k + 1").1), "program.k = -program.k + 1", "the prefix - is a call of arith's method, written as it is");
    assign("k = id", app("id", vec![]));
    let (c, p) = at("k = id * 2 + 1 |> id");
    let rhs = op("+", vec![op("*", vec![app("id", vec![]), word(2)]), word(1)]);
    assert_eq!(p, Pipe::Seq([Pipe::assign(global(&c, "k"), rhs), app("id", vec![])].into()));
    let e = probe(globals, "num", "t = 3").unwrap_err();
    assert!(e.contains("t holds (table num num), so it cannot be bound to num: 3 gives num"), "{e}");
}

#[test]
fn list_assignments() {
    let list = |s: &str| read("[num]", s);
    let bound = |n: &str, s: &str| bind(n, list(s));
    assert_eq!(list("t = ((filter id) |> distinct)"), bound("t", "(filter id) |> distinct"));
    assert_eq!(list("t = (filter id) |> distinct"), Pipe::Seq([bound("t", "(filter id)"), list("distinct")].into()));
    let p = list("u = distinct |> t = u |> distinct");
    assert_eq!(steps(&p)[1], bind("t", crate::sema::elab::list(crate::sym::Sym::of("u").into())), "t = u binds u's list");
    assert_eq!(list("t = distinct"), bound("t", "distinct"), "distinct after a list variable is the function");
    assert_eq!(list("t = (distinct |> (filter id))"), bound("t", "distinct |> (filter id)"));
    assert_eq!(list("t = (union id distinct)"), bound("t", "(union id distinct)"));
    let binds_global = |s: &str| matches!(probe("keep = 0", "[num]", s).unwrap().1, Pipe::Bind(Slot::Global(_), _, _));
    assert!(binds_global("keep = keep + 1"), "a variable that holds a number takes an expression");
    assert!(binds_global("keep = (any (id > 3))"));
    let c = compiled("(def (f p:[num]->[num] g:[num]) g |> p)").unwrap();
    let d = c.defs.iter().find(|d| d.is_full(crate::sym::Full::of_text("program.f"))).unwrap();
    assert_eq!((d.last.map(|s| s.as_str()), d.in_ty().to_string().as_str()), (Some("g"), "[num]"), "a last list parameter the body starts with is kept as its last");
}

#[test]
fn nested_assignments_bind_once() {
    let (mut list, mut number) = ("distinct".to_string(), "k = 1".to_string());
    for i in 0..24 {
        list = format!("t{i} = ({list} |> (filter id))");
        number = format!("k = (s = 0 |> ({number}) |> (index 0) |> (else 0)) + 1");
    }
    assert!(matches!(read("[num]", &list), Pipe::Bind(Slot::Local(_, Holds::Value), _, _)));
    assert!(matches!(probe("k = 0\ns = 0", "[num]", &number).unwrap().1, Pipe::Bind(Slot::Global(_), _, _)));
}

#[test]
fn calls_follow_signatures() {
    let (c, p) = probe("k = 0", "num", "(assert k \"later\")").unwrap();
    assert_eq!(p, app("assert", vec![Pipe::global(global(&c, "k")), text(&c, "later")]));
    let id = || app("id", vec![]);
    assert_eq!(read("num", "(if (id + 1) id id)"), app("if", vec![op("+", vec![id(), word(1)]), id(), id()]));
    let (c, p) = probe("k = 0", "num", "(if k id id)").unwrap();
    assert_eq!(p, app("if", vec![Pipe::global(global(&c, "k")), id(), id()]), "a global variable in an expression");
}

#[test]
fn line_codes_are_those_of_each_line() {
    for t in ["", "a", "a\n", "a\n\n", "a\r\nb", "a\rb\n(c # d)\r\n", "x \"(#\" (y) # z\n((", "#\n# (\n", "a\r", "((((((((())))))))))) # )\n", "abcdefg(\"h)\" (\n1234567()#\n12345678)\r\n"] {
        let want: Vec<(&str, i32)> = t.lines().map(crate::parse::lexer::code_depth).collect();
        assert_eq!(crate::parse::lexer::line_codes(t), want, "{t:?}");
    }
    for (_, t) in crate::std::SOURCES {
        let want: Vec<(&str, i32)> = t.lines().map(crate::parse::lexer::code_depth).collect();
        assert_eq!(crate::parse::lexer::line_codes(t), want);
    }
}

#[test]
fn items_lexed_are_the_items_and_their_tokens() {
    use crate::parse::source::{items_lexed, items_of};
    let odd = ["", "a\n", "(f\n  x)  # c\n\n(g) (h)\nx = 1\n  |> 2\ny |>\n  3\n", "a)\nb\r\n(c \"(\" d)\r\n", "(a"];
    for t in odd.into_iter().chain(crate::std::SOURCES.iter().map(|(_, t)| *t)) {
        let Some(l) = items_lexed(t) else {
            assert!(items_of(t).is_err() || crate::parse::lexer::lex(t).is_err(), "{t:?}");
            continue;
        };
        assert_eq!(l.items, items_of(t).unwrap(), "{t:?}");
        for (_, item) in &l.items {
            let at = item.as_ptr() as usize - t.as_ptr() as usize;
            assert_eq!(l.at(at).unwrap(), &crate::parse::lexer::lex(item).unwrap()[..], "{item:?}");
        }
    }
}

#[test]
fn newlines_are_counted() {
    let t = b"a\n\n0123456\n789\n\n\n\n\n\n\n\nabcdefghij\nk";
    for from in 0..t.len() {
        assert_eq!(crate::parse::lexer::newlines(&t[from..]), t[from..].iter().filter(|c| **c == b'\n').count());
    }
}

#[test]
fn line_end_finds_the_first_newline() {
    let t = b"0123456789abcdef\nxy\n0123456789";
    for from in 0..t.len() {
        let want = t[from..].iter().position(|&c| c == b'\n').map_or(t.len(), |k| from + k);
        assert_eq!(crate::parse::lexer::line_end(t, from), want);
    }
}
