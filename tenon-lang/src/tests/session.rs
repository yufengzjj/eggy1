use crate::interp::session::Session;
use crate::parse::source::Program;

fn session() -> Session {
    let mut s = Session::new(vec![crate::std::library(), super::table::library()]).unwrap_or_else(|e| panic!("{e}"));
    s.feed("(def @junction (apply step x) (step x))\n(def (inc n:num) n + 1)").unwrap();
    s
}

/// What `text` fed to `s` shows; the error's message where it fails.
fn shown(s: &mut Session, text: &str) -> String {
    match s.feed(text.to_string()) {
        Ok(r) => r.shown.unwrap_or_default(),
        Err(e) => format!("error: {e}"),
    }
}

#[test]
fn each_item_continues_from_the_value_before() {
    let mut s = session();
    assert_eq!(shown(&mut s, "20"), "20");
    assert_eq!(shown(&mut s, "inc"), "21");
    assert_eq!(shown(&mut s, "inc |> inc"), "23");
    assert_eq!(shown(&mut s, "k = 5"), "", "an assignment gives no value");
    assert_eq!(shown(&mut s, "inc"), "24", "an assignment passes the value on");
    assert_eq!(shown(&mut s, "\"a\""), "\"a\"", "a text is quoted");
    assert_eq!(shown(&mut s, "((inc 1), \"b\")"), "(2, b)");
}

#[test]
fn a_definition_replaces_the_earlier_one_in_place() {
    let mut s = session();
    s.feed("(def (twice n:num) n |> inc |> inc)").unwrap();
    assert_eq!(shown(&mut s, "(twice 1)"), "3");
    s.feed("(def (inc n:num) n + 10)").unwrap();
    assert_eq!(shown(&mut s, "(twice 1)"), "21", "twice calls the definition of inc in place");
    s.feed("k = 1").unwrap();
    s.feed("k = k + 1").unwrap();
    assert_eq!(shown(&mut s, "k"), "2", "a definition of a variable defined before assigns it where it is read");
    assert_eq!(s.show().lines().filter(|l| l.starts_with("k = ")).collect::<Vec<_>>(), ["k = 1", "k = k + 1"]);
}

#[test]
fn a_function_value_made_before_calls_the_definition_in_place() {
    let mut s = session();
    s.feed("f:num->num = inc").unwrap();
    assert_eq!(shown(&mut s, "(f 1)"), "2");
    s.feed("(def (inc n:num) n + 10)").unwrap();
    assert_eq!(shown(&mut s, "(f 1)"), "11");
}

#[test]
fn an_item_that_fails_leaves_the_session_as_it_was() {
    let mut s = session();
    s.feed("k = 5\n7").unwrap();
    assert!(shown(&mut s, "k = \"five\"").starts_with("error: "));
    assert!(shown(&mut s, "(def (inc n:text) n)").starts_with("error: "));
    assert_eq!(shown(&mut s, "k = 6\n(assert 0 \"no\")"), "error: no", "a failure at the run");
    assert_eq!(shown(&mut s, "k"), "5", "the assignment before the failure is undone");
    assert_eq!(shown(&mut s, "inc"), "6", "the value before stays: k gave 5");
    assert!(s.show().lines().all(|l| l != "k = 6"));
    assert_eq!(shown(&mut s, "y = y + 1"), "error: y = y + 1 reads y, the name it defines");
    assert!(s.info("y").is_err(), "the variable the failed item defined is gone");
}

#[test]
fn types_of_expressions_without_a_run() {
    let mut s = session();
    s.feed("(import \"table\")\n(def (pair x y) (x, y))\nn = 3").unwrap();
    assert_eq!(s.type_of("n").unwrap(), "num");
    assert_eq!(s.type_of("inc").unwrap(), "num->num");
    assert_eq!(s.type_of("pair").unwrap(), "a->b->(a, b)");
    assert_eq!(s.type_of("(pair 1)").unwrap(), "a->(num, a)");
    assert_eq!(s.type_of("(pair 1 \"t\")").unwrap(), "(num, text)");
    assert_eq!(s.type_of("(new_table)").unwrap(), "(table a b)");
    assert!(s.type_of("(def (f) 1)").is_err());
    assert!(s.type_of("(print 1)").is_err(), "a step that gives no value");
    s.feed("(print \"no output\" |> x = 1)").ok();
}

#[test]
fn the_check_records_the_type_each_node_gives() {
    super::install();
    let mut p = Program::new();
    p.read("(def (pair x y) (x, y))\n(def (first2 t:(num, text)) 1)\n(first2 (pair 1 \"t\"))").unwrap();
    let (c, _) = p.finish().unwrap();
    let ty = |p: &crate::sema::ast::Pipe| p.cell().and_then(|c| c.ty()).map(|t| t.to_string());
    let body = c.defs.iter().find(|d| d.name == "pair").unwrap().body.clone();
    assert_eq!(ty(&body).as_deref(), Some("(a, b)"), "in the variables of the signature");
    let last = &*c.program.last().unwrap().pipe;
    let crate::sema::ast::Pipe::App(_, args) = last else { panic!("a call") };
    assert_eq!(ty(last).as_deref(), Some("num"));
    assert_eq!(ty(&args[0]).as_deref(), Some("(num, text)"), "concrete where the call is");
}

#[test]
fn the_types_a_check_records_go_with_what_holds_the_nodes() {
    super::install();
    let text = "(def (pair x y) (x, y))\n(def (both t:(num, text)) (pair t t))\n(both (pair 1 \"t\"))";
    let finish = || {
        let mut p = Program::new();
        p.read(text).unwrap();
        p.finish().unwrap().0
    };
    // Alive, it keeps the types of the nodes `c` shares with the library, so `c` keeps only its own.
    let first = finish();
    let c = finish();
    let own = c.defs[c.default_defs..].iter().filter_map(|d| d.recorded.watch());
    let watched: Vec<_> = c.program.last().unwrap().recorded.watch().into_iter().chain(own).collect();
    assert_eq!(watched.iter().filter(|w| w.strong_count() > 0).count(), 3, "the top level, pair and both");
    drop(c);
    assert!(watched.iter().all(|w| w.strong_count() == 0));
    drop(first);
}

#[test]
fn a_definition_again_frees_the_types_of_the_one_before() {
    let mut s = session();
    let mut watched = Vec::new();
    for _ in 0..20 {
        s.feed("(def (twice n:num) n + n)").unwrap();
        let d = s.prog.passes.defs.iter().rfind(|d| d.name == "twice").unwrap();
        watched.extend(d.recorded.watch());
    }
    assert_eq!(watched.len(), 20);
    assert_eq!(watched.iter().filter(|w| w.strong_count() > 0).count(), 1);
}

#[test]
fn warnings_that_make_no_sense_in_a_session_are_off() {
    let mut s = session();
    assert!(s.feed("1").unwrap().warnings.is_empty());
    assert!(s.feed("2").unwrap().warnings.is_empty(), "the value before is dropped");
    assert!(s.feed("(def (unused n:num) n)\nnever = 1").unwrap().warnings.is_empty(), "defined and never used");
    let w = s.feed("(def (g x:num) (y = 1 |> x))").unwrap().warnings;
    assert_eq!(w, ["g: variable y is bound and never read"]);
}

#[test]
fn names_and_listings() {
    let mut s = session();
    s.feed("(import \"table\")").unwrap();
    s.feed("# The answer.\nanswer = 42\n(def (tw n:num) n |> inc |> inc)").unwrap();
    assert_eq!(s.complete("in"), ["inc", "index", "inf"]);
    assert_eq!(s.complete("answ"), ["answer"]);
    assert_eq!(s.info("answer").unwrap(), "answer is a variable of module program\n# The answer.\nanswer:num = 42\n");
    assert!(s.info("tw").unwrap().ends_with("# (tw n:num) num\n(def (tw n:num) n |> inc |> inc)\n"));
    assert!(s.info("put").unwrap().starts_with("put is a built-in function of module table\n# The table t"));
    assert!(s.info("nosuch").is_err());
    let own = s.browse(None).unwrap();
    assert!(own.contains("(program.tw n:num) num\n") && own.ends_with("# variables:\nprogram.answer:num\n"), "{own}");
    assert!(s.browse(Some("table")).unwrap().contains("(extern @pure (table.count t:(table a b)) num)"));
    assert!(s.browse(Some("nosuch")).is_err());
}

/// What `s` gives for each of `items`, its program, its own module's listing and the names it
/// sees.
fn transcript(s: &mut Session, items: &[&'static str]) -> Vec<String> {
    let mut out: Vec<String> = items
        .iter()
        .map(|i| match s.feed(*i) {
            Ok(r) => format!("{i} => {:?} {:?}", r.shown, r.warnings),
            Err(e) => format!("{i} => error: {e}"),
        })
        .collect();
    out.push(s.show());
    out.push(s.browse(None).unwrap());
    out.push(s.complete("").join(" "));
    out
}

pub(super) const FAILING: &[&str] = &[
    "(type shape <dot | box: (num, num)>",
    "(type (shape A) <dot | box: A>)",
    "(type num <dot>)",
    "(type @derive eq @derive eq shape <dot | box: (num, num)>)",
    "(type @derive nosuch shape <dot | box: (num, num)>)",
    "(type @derive sized shape <dot | box: (num, num)>)",
    "(type @default nosuch (shape a) <dot | box: a>)",
    "(type @default inc (shape a) <dot | box: a>)",
    "(type @derive eq shape <dot | box: (num, num)>)\n(def (bad) (box 1))",
    "(type @derive eq shape <dot | box: (num, num)>)\ny = (box (1, 2))\n(assert 0 \"no\")",
    "(trait (sized a) (size_of x:a) num (size_of x:a) num)",
    "(trait (sized a) (size_of x:b) num)",
    "(trait (sized a) (size_of x:a) num)\n(impl (sized num) (def (size_of x) \"t\"))",
    "(trait (sized a) (size_of x:a) num)\n(impl (sized num))",
    "(trait (sized a) (size_of x:a) num)\n(impl (sized num) (def (size_of x) x) (def (other x) x))",
    "(trait (sized a) (size_of x:a) num)\n(impl (sized num) (def (size_of x) x))\n(impl (sized num) (def (size_of x) 1))",
    "(trait (sized a) (size_of x:a) num)\n(impl (sized num) (def (size_of x) x))\n(size_of \"a\")",
    "(type @derive eq shape <dot | box: (num, num)>)\n(trait (sized a) (size_of x:a) num)\n(impl (sized shape) (def (size_of s) 1))\n(assert 0 \"no\")",
    "(impl (nosuch num) (def (size_of x) x))",
    "(impl (sized num) (def (size_of x) x))",
    "(impl (eq inc) (def (== x y) 1))",
    "y = y + 1",
    "y = (assert 0 \"no\")",
];

const GOOD: &[&str] = &[
    "(type @derive eq @derive show shape <dot | box: (num, num)>)",
    "(trait (sized a) (size_of x:a) num)",
    "(impl (sized num) (def (size_of x) x + 100))",
    "(impl (sized shape) (def (size_of s) s |> (case dot 0 (box (w, h)) w * h)))",
    "(box (2, 3))",
    "(size_of (box (2, 3)))",
    "(size_of 1)",
    "(box (1, 2)) == dot",
    "dot",
    "(type @derive show other <a | b: shape>)",
    "(b dot)",
    "y = 3",
    "y + (size_of 2)",
    "(size_of \"t\")",
    "(type shape <dot>)",
];

#[test]
fn a_failed_type_trait_or_impl_item_leaves_no_trace() {
    let fresh = transcript(&mut session(), GOOD);
    let alone: Vec<String> = FAILING.iter().map(|f| shown(&mut session(), f)).collect();
    for (f, first) in FAILING.iter().zip(&alone) {
        assert!(first.starts_with("error: "), "{f} fails: {first}");
        let mut s = session();
        let before = transcript(&mut s, &[]);
        assert_eq!(shown(&mut s, f), *first);
        assert_eq!(shown(&mut s, f), *first, "{f} again");
        assert_eq!(transcript(&mut s, &[]), before, "after {f}");
        assert_eq!(transcript(&mut s, GOOD), fresh, "after {f}");
    }
    let mut s = session();
    transcript(&mut s, GOOD);
    for f in FAILING {
        s.feed(*f).ok();
    }
    let mut again = transcript(&mut s, &GOOD[4..]);
    let mut fresh_again = transcript(&mut { let mut t = session(); transcript(&mut t, GOOD); t }, &GOOD[4..]);
    again.truncate(GOOD.len() - 4);
    fresh_again.truncate(GOOD.len() - 4);
    assert_eq!(again, fresh_again, "failed items after good ones");
}

#[test]
fn a_statement_shows_as_one_line() {
    let mut s = session();
    s.feed("(def (dbl n:num) n * 2)\n4 |> dbl\n2\n|> inc |> (id + 1) |> k = 3 |> dbl\nj = 1").unwrap();
    s.feed("(a = 3)").unwrap();
    s.feed("(b = 4) |> b + a").unwrap();
    let shown = s.show();
    let statements: Vec<&str> = shown.lines().filter(|l| !l.starts_with("(def") && !l.starts_with('#')).collect();
    assert_eq!(statements, ["4 |> dbl", "2 |> inc |> id + 1 |> k = 3 |> dbl", "j = 1", "(a = 3)", "(b = 4) |> b + a"], "a local binding first in a statement keeps its parentheses");
    let mut again = Session::new(vec![crate::std::library(), super::table::library()]).unwrap();
    again.feed(shown.clone()).unwrap();
    assert_eq!(again.show(), shown, "the program shown reads back to itself");
    assert!(again.info("a").unwrap().contains("variable of the statements so far"), "a stays a local variable");
}

#[test]
fn a_redefinition_leaves_one_definition() {
    let mut s = session();
    s.feed("(def @inline (tw x) x + x)\n(def (u n:num) (tw n))\n(def @convert (one x) (list.one x))").unwrap();
    s.feed("(def @junction (apply step x) (step x))\n(def @inline (tw x) x + x + 1)\n(def @convert (one x) (list.one x))").unwrap();
    s.feed("(def @inline (th x) x)\n(def @inline (th x) x + 3)").unwrap();
    let program = s.show();
    for head in ["(def @junction (apply", "(def @inline (tw", "(def @convert (one", "(def @inline (th"] {
        assert_eq!(program.matches(head).count(), 1, "{head} in\n{program}");
    }
    assert!(program.contains("(def @inline (tw x) x + x + 1)"), "the latest definition: {program}");
    assert!(program.find("(def @inline (tw").unwrap() < program.find("(def (u").unwrap(), "in the place of the first: {program}");
    assert_eq!(["(tw 2)", "(u 2)", "(th 1)"].map(|i| shown(&mut s, i)), ["5", "4", "4"], "a call read before keeps the earlier body");
}

/// The lines of a text, then the end.
struct Replay<'a>(std::str::Lines<'a>);

impl crate::shell::Lines for Replay<'_> {
    fn read(&mut self, _: &str) -> crate::shell::Input {
        self.0.next().map_or(crate::shell::Input::End, |l| crate::shell::Input::Line(l.to_string()))
    }
}

#[test]
fn the_history_replayed_gives_the_same_session() {
    let fed = [
        "(def @inline (tw x) x + x)",
        "(tw 2)",
        "(def (u n:num) (tw n))",
        "(def @inline (tw x) x + x + 1)",
        "(u 2)",
        "(def (w n:num) n |> inc)",
        "k = (w 2)",
        "(def (w n:num) n + 10)",
        "(print \"k is\" k) |> 7",
        "inc",
        "(def (ev n:num) n |> (if (id == 0) 1 (od (id - 1))))\n(def (od n:num) n |> (if (id == 0) 0 (ev (id - 1))))",
        "(a = 3)\n|> a + 1",
        "(nosuch 1)",
        "(def (w n:num) n + 20)",
        "(def @inline (tw x) x)",
        "k = k + 1",
    ];
    let mut s = Session::new(vec![crate::std::library(), super::table::library()]).unwrap();
    s.feed("(def @junction (apply step x) (step x))\n(def (inc n:num) n + 1)").unwrap();
    let gave: Vec<String> = fed.iter().map(|f| shown(&mut s, f)).collect();
    assert_eq!(gave[12], "error: unknown name nosuch", "{gave:?}");
    let history = s.history().to_string();
    assert!(!history.contains("nosuch"), "a failed item leaves no trace: {history}");
    assert!(history.contains(":{\n(def (ev") && history.contains(":{\n(a = 3)\n|> a + 1\n:}\n"), "{history}");
    let later = ["(tw 1)", "(u 1)", "(w 1)", "k", "a", "(ev 4)", "inc"];
    let want: Vec<String> = later.iter().map(|i| shown(&mut s, i)).collect();
    assert_eq!(want, ["1", "2", "21", "4", "3", "1", "2"]);
    let mut again = Session::new(vec![crate::std::library(), super::table::library()]).unwrap();
    let (mut out, mut err) = (Vec::new(), Vec::new());
    crate::shell::session_loop(&mut again, &mut Replay(history.lines()), &mut out, &mut err);
    assert_eq!(String::from_utf8(err).unwrap(), "");
    let values: Vec<String> = gave.iter().filter(|g| !g.is_empty() && !g.starts_with("error")).map(|g| format!("{g}\n")).collect();
    assert_eq!(String::from_utf8(out).unwrap(), values.concat(), "the replay writes the values the items gave");
    assert_eq!(later.iter().map(|i| shown(&mut again, i)).collect::<Vec<_>>(), want);
    assert_eq!(again.history(), format!("{history}{}", later.map(|l| format!("{l}\n")).concat()));
}
