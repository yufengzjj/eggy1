//! Tests of the public interface with the toy host installed: what programs read and print back
//! through the views, their signatures, global variables seen from Rust, and the checks of
//! `install`.

#![forbid(unsafe_code)]

mod toy;

use tenon_lang::{Compiled, Library, Options, Program, Value, execute, execute_then, typed};

fn install() {
    tenon_lang::install(vec![tenon_lang::std::library(), toy::library()]).unwrap_or_else(|e| panic!("{e}"));
}

/// The program `source`, read and checked.
fn read_raw(source: &str) -> Result<Compiled, String> {
    install();
    let mut prog = Program::new();
    prog.read(source.to_string()).map_err(|e| e.to_string())?;
    prog.finish().map(|(c, _)| c).map_err(|e| e.to_string())
}

/// The program `source` after `(import "toy")`, read and checked.
fn read(source: &str) -> Result<Compiled, String> {
    read_raw(&format!("(import \"toy\")\n{source}"))
}

/// The value of the program `source` after `(import "toy")`, as its `show` writes it.
fn value(source: &str) -> Result<Option<String>, String> {
    execute(&read(source)?, &Options::default()).map(|r| r.written).map_err(|e| e.to_string())
}

/// The program of `(def (probe probe_in:IN) probe_in |> s)` after `(import "toy")`.
fn probe_on(input: &str, s: &str) -> Result<Compiled, String> {
    read(&format!("(def (probe probe_in:{input}) probe_in |>\n{s}\n)"))
}

/// The pipeline `s` on `input` written back; the text read again gives the same program.
fn written_on(input: &str, s: &str) -> Result<String, String> {
    let p = probe_on(input, s)?;
    let text = p.def_body("program.probe").expect("the def probe").text();
    let again = probe_on(input, &text).unwrap_or_else(|e| panic!("{s} written {text}: {e}"));
    assert_eq!(again.def_body("program.probe").unwrap().text(), text, "{s}");
    assert!(again == p || text != s, "{s}: written as read, it reads back to the same program");
    Ok(text)
}

fn written(s: &str) -> Result<String, String> {
    written_on("sym", s)
}

fn written_list(s: &str) -> Result<String, String> {
    written_on("[sym]", s)
}

/// Asserts that `a` and `b`, pipelines on a symbol, are written back the same.
fn same(a: &str, b: &str) {
    assert_eq!(written(a).unwrap_or_else(|e| panic!("{a}: {e}")), written(b).unwrap_or_else(|e| panic!("{b}: {e}")), "{a}");
}

/// The signature and the text of the def `name` of `p`.
fn def(p: &Compiled, name: &str) -> String {
    format!("{} {}", p.signature(name).unwrap(), p.def_body(&format!("program.{name}")).unwrap().text())
}

#[test]
fn number_pipelines_and_explicit_values() {
    assert_eq!(written("(if ((upper |> size) > 3) id id)").unwrap(), "(if ((upper |> size) > 3) id id)");
    same("(if (vowels (upper)) id id)", "(if (vowels upper) id id)");
    for s in ["(if (((clip cap) |> size) > 3) id id)", "(if (rewrite |> (any vowels)) id id)", "(if (on_main 0 size) id id)", "(on_chars id)"] {
        assert_eq!(written(s).unwrap(), s, "{s}");
    }
    for s in ["g = all_of |> (if (on_main 0 vowels g) id id)", "g = all_of |> (if ((on_main 0 vowels g) + (any vowels g)) id id)", "g = all_of |> (if (same (main g) main) id id)", "g = all_of |> (if (same main (main g)) id id)", "(filter (same main))"] {
        assert_eq!(written(s).unwrap(), s, "{s}");
    }
}

#[test]
fn forms_and_conditions() {
    same("(clip cap) |> rewrite |> (trim limit)", "((clip cap) |> rewrite |> (trim limit))");
    same("(if (on_main 0 vowels) rewrite (union id) all_of)", "(if (on_main 0 vowels) rewrite (union id) all_of)");
    same("(if (!(any vowels) || (on_main 0 vowels)) (rewrite |> (trim limit)) (union id) all_of)", "(if (!(any vowels) || ((on_main 0 vowels))) (rewrite |> (trim limit)) (union id) all_of)");
    same("use_upper = 0 |> keep = 0", "(use_upper = 0) |> (keep = 0)");
    same("(repeat keep (on_chars steps) |> (tag \"round\" id))", "((repeat keep (on_chars steps)) |> (tag \"round\" id))");
    same("# comment\n(best 2 rewrite (scope (list.map upper))) # more", "(best 2 rewrite (scope (list.map upper)))");
    let list = |a: &str, b: &str| assert_eq!(written(a).unwrap(), written(b).unwrap(), "{a}");
    list("(filter (vowels >= 4 && size < 3))", "(filter ((vowels >= 4) && (size < 3)))");
    list("f = all_of |> r = all_of |> (filter (size > (on_main 0 size f) * 3/4 || (same (main r))))", "f = all_of |> r = all_of |> (filter ((size > (((on_main 0 size f) * 3) / 4)) || (same (main r))))");
    for ok in [
        "(if !((any vowels) && (on_main 0 vowels)) id id)",
        "(repeat (keep - 1) (on_chars steps))",
        "(best (keep + 1) id)",
        "(if ((on_main unlimited size) < limit) id id)",
        "(repeat (2 * 4) id)",
        "(if (on_main 0 vowels) id id)",
        "(repeat (on_main 0 vowels) id)",
        "(if (((on_main 0 vowels) >= 4) + 1) id id)",
        "(best ((on_main 0 size) > 3) id)",
        "(if (unlimited > (on_main 0 size)) id id)",
        "(repeat (time_limit / 2 - ((on_main 0 vowels) < 1)) id)",
        "(if !((on_main 0 vowels) < 1 || (on_main 0 size)) id id)",
        "(repeat (2 * (keep + 1)) id)",
    ] {
        written(ok).unwrap_or_else(|e| panic!("{ok}: {e}"));
    }
    for ok in ["(filter (any (vowels >= 2)))", "t = all_of |> (filter (all !vowels && size * 2 + 1 <= (on_main 0 size t) - vowels))", "r = all_of |> (filter !(same (main r)))", "(filter (vowels + size))"] {
        written(ok).unwrap_or_else(|e| panic!("{ok}: {e}"));
    }
    assert_eq!(written("(if !((on_main 0 vowels) < 1 || (on_main 0 size)) id id)").unwrap(), "(if !((on_main 0 vowels) < 1 || (on_main 0 size)) id id)");
    assert_eq!(written("(repeat (2 * (keep + 1)) id)").unwrap(), "(repeat (2 * (keep + 1)) id)");
}

#[test]
fn numbers_and_hyphens() {
    same("id |> limit = size-vowels", "id |> limit = (size - vowels)");
    same("id |> (if (keep-1 > size-vowels) id id)", "id |> (if (keep - 1 > size - vowels) id id)");
    for ok in ["(if 1 empty rewrite all_of)", "(if (1 && (on_main 0 vowels)) id id)", "(filter !0)", "(if (any 1) empty rewrite all_of)"] {
        written(ok).unwrap_or_else(|e| panic!("{ok}: {e}"));
    }
    assert_eq!(written("(if 1 empty distinct all_of)").unwrap(), "(if 1 empty distinct all_of)");
    assert_eq!(written("(if 1 empty rewrite all_of)").unwrap(), "(if 1 empty rewrite all_of)");
}

#[test]
fn assignments() {
    same("limit=4 |> rewrite", "limit = 4 |> rewrite");
    same("(limit=4)", "limit   =   4");
    same("limit = size * 2 + 1 |> (on_chars rewrite)", "limit = ((size * 2) + 1) |> (on_chars rewrite)");
    let e = probe_on("sym", "budget = unlimited").unwrap_err();
    assert!(e.contains("budget holds tally, so it cannot be bound to num: unlimited gives num"), "{e}");
    assert_eq!(written("use_upper = unlimited").unwrap(), "use_upper = unlimited");
    assert_eq!(written("limit = unlimited + 1").unwrap(), "limit = unlimited + 1");
    same("limit = -keep * 2", "limit = ((-keep) * 2)");
    assert_eq!(written("limit = -keep * 2").unwrap(), "limit = -keep * 2");
    assert_eq!(written("limit = -(keep * 2)").unwrap(), "limit = -(keep * 2)");
    same("(if vowels limit = 3 id)", "(if vowels (limit = 3) id)");
    same("(union limit = 3 rewrite)", "(union (limit = 3) rewrite)");
    same("keep = limit - 1 |> rewrite", "keep = (limit - 1) |> rewrite");
    for ok in [
        "limit = 4 |> rewrite",
        "limit = size * 2 |> (on_chars rewrite)",
        "budget = (tally 8 budget) |> use_upper = 0 |> keep = 1 |> time_limit = (on_main 0 size t) * 10 |> rewrite",
        "(if vowels keep = 2 (time_limit = unlimited |> (clip cap)))",
        "(best 1 (budget = (tally limit budget) |> rewrite) (time_limit = time_limit / 2 |> rewrite))",
        "keep = 0 |> rewrite",
        "keep = 1 |> limit = limit - 1 |> use_upper = 3 |> time_limit = 8 |> rewrite",
        "(if (use_upper && keep && !limit) id id)",
        "limit = use_upper + keep |> rewrite",
    ] {
        let s = ok.replace("(on_main 0 size t)", "(on_main 0 size u)").replace("budget = (", "u = all_of |> budget = (");
        written(&s).unwrap_or_else(|e| panic!("{s}: {e}"));
    }
    assert_eq!(written("limit=size*2|>rewrite").unwrap(), "limit = size * 2 |> rewrite");
}

#[test]
fn calls_follow_signatures() {
    let list = |a: &str, b: &str| assert_eq!(written(a).unwrap(), written(b).unwrap(), "{a}");
    list("(repeat 3 (clip cap) |> rewrite)", "(repeat 3 (clip cap)) |> rewrite");
    list("(tag \"t\" (clip cap) |> rewrite)", "(tag \"t\" (clip cap)) |> rewrite");
    list("(union (clip cap) |> rewrite)", "(union (clip cap)) |> rewrite");
    list("(filter (any vowels > 1 && size))", "(filter (any (vowels > 1 && size)))");
    same("(if (size) id id)", "(if size id id)");
    same("(use_upper = 0 |> rewrite)", "use_upper = 0 |> rewrite");
    same("(rewrite |> upper)", "rewrite |> upper");
    same("(if (size + 1) id id)", "(if ((size) + 1) id id)");
    assert_eq!(written("(if use_upper id id)").unwrap(), "(if use_upper id id)");
    assert_eq!(written("(memo \"later\" budget (trim 1))").unwrap(), "(memo \"later\" budget (trim 1))");
    let e = probe_on("sym", "(save t)").unwrap_err();
    assert!(e.contains("unknown name save"), "{e}");
}

#[test]
fn a_slash_between_names_divides() {
    same("limit = limit/2 |> rewrite", "limit = limit / 2 |> rewrite");
    same("(if (size/2 > vowels/3) id id)", "(if (size / 2 > vowels / 3) id id)");
}

#[test]
fn list_assignments() {
    assert_eq!(written("(u = all_of) |> t = (u |> upper)").unwrap(), "u = all_of |> t = (u |> upper)");
    for s in ["t = ((clip cap) |> upper) |> (t |> rewrite)", "t = rewrite |> upper", "t = all_of |> (if vowels (t = rewrite) id) |> u = (v = t) |> (filter (same (main u)))", "u = all_of |> t = u |> rewrite"] {
        assert_eq!(written(s).unwrap(), s, "{s}");
    }
    for ok in ["t = (use_upper = 0 |> rewrite)", "t = (best 1 id rewrite)", "keep = keep + 1", "use_upper = (size > 3)", "t = upper"] {
        written(ok).unwrap_or_else(|e| panic!("{ok}: {e}"));
    }
    let p = read("(def (f p:[sym]->[sym] g:[sym]) g |> p)").unwrap();
    assert_eq!(p.signature("f").as_deref(), Some("(f p:[sym]->[sym] g:[sym]) [sym]"), "a last list parameter the body starts with is kept as its last");
}

#[test]
fn nested_assignments_parse_once() {
    let (mut list, mut number) = ("rewrite".to_string(), "keep = 1".to_string());
    for i in 0..24 {
        list = format!("t{i} = ({list} |> upper)");
        number = format!("keep = (use_upper = 0 |> ({number}) |> size) + 1");
    }
    let start = std::time::Instant::now();
    for s in [&list, &number] {
        written(s).unwrap_or_else(|e| panic!("{s}: {e}"));
    }
    assert!(start.elapsed() < std::time::Duration::from_secs(4), "{:?}", start.elapsed());
    for (s, msg) in [("keep = (((clip cap) |> size) + 1)", ""), ("t = (((clip cap) |> upper) |> (trim limit))", ""), ("t = (((clip cap) |> size) |> (trim limit))", "t holds sym->sym, a function value"), ("u = all_of |> t = (u)", "")] {
        match probe_on("sym", s) {
            Ok(_) => assert!(msg.is_empty(), "{s}"),
            Err(e) => assert!(!msg.is_empty() && e.contains(msg), "{s}: {e}"),
        }
    }
}

#[test]
fn operators_are_applications_of_builtins() {
    assert_eq!(written("(filter (size + 1 > 2 && !vowels || size == 3))").unwrap(), "(filter (size + 1 > 2 && !vowels || size == 3))", "printed infix as written");
    let gt = read("(def (gt a:num b:num) a > b)").unwrap();
    assert_eq!(gt.def_body("program.gt").unwrap().text(), "a > b", "> is the @inline def of num, written infix");
    assert!(probe_on("sym", "(+ 1 2)").is_err(), "an operator is written infix only");
}

#[test]
fn every_variable_binds_with_one_node() {
    let s = "keep = 2 |> n = (size * 2) |> t = rewrite |> f:sym->num = (size <= n) |> (filter f) |> (repeat n t)";
    assert_eq!(written(s).unwrap(), "keep = 2 |> n = size * 2 |> t = rewrite |> f:sym->num = size <= n |> (filter f) |> (repeat n t)");
}

#[test]
fn a_def_call_is_an_application() {
    let p = read("(def (f n:num) n + 1)\n(def (g p:[sym]->[sym] x) x |> p |> rewrite)\n(def (toy.steps l) l |> (if (f 2) (g (clip cap)) id))").unwrap();
    assert_eq!(p.def_body("toy.steps").unwrap().text(), "(if (f 2) (g (clip cap)) id)");
}

#[test]
fn inline_calls_print_as_written() {
    let p = read("(def @inline (k n p:[sym]->[sym]) (if (n > 1) p id))\n(def @inline (two r:[sym] p:[sym]->[sym]) p |> (union id r))\n(def (toy.steps g) g |> (r = all_of) |> (filter (size < (on_main 0 size r))) |> (k 2 rewrite) |> (k time_limit rewrite) |> (two r rewrite) |> (two r (r = all_of)))").unwrap();
    assert_eq!(p.def_body("toy.steps").unwrap().text(), "r = all_of |> (filter (size < (on_main 0 size r))) |> (k 2 rewrite) |> (k time_limit rewrite) |> (two r rewrite) |> (two r (r = all_of))", "printed as written");
}

#[test]
fn case_binders_print_as_written() {
    for s in ["(case (some v) (on_main v upper (one v)) none (sym \"a\"))", "(case (some v) (trim 1 v) none (sym \"b\"))"] {
        assert_eq!(probe_on("sym?", s).unwrap().def_body("program.probe").unwrap().text(), s, "{s}");
    }
    let p = read("(def (k n:num m:num) n + m)\n(def @inline (f x:num?) x |> (case (some v) (k v 1) none 0))\n(def (g x:[sym]?) x |> (case (some v) (main v) none none))").unwrap();
    assert_eq!(def(&p, "f"), "@inline (f x:num?) (case (some v) (k v 1) none 0)");
    assert_eq!(def(&p, "g"), "(g x:[sym]?) sym? (case (some v) (main v) none none)");
}

#[test]
fn a_definition_read_alone_takes_what_its_steps_take() {
    let p = read("(def (f k:num t) t |> (if (size <= k) (clip cap) id))").unwrap();
    assert_eq!(p.signature("f").as_deref(), Some("(f k:num t:sym) sym"), "the condition reads an element, which the last parameter is");
}

#[test]
fn print_and_assert_print_as_written() {
    let p = read("(def (toy.steps g) g |> all_of |> (print \"a \\\"b\\\" c\" 1) |> (assert 1 \"x;y z\"))").unwrap();
    assert_eq!(p.def_body("toy.steps").unwrap().text(), "all_of |> (print \"a \\\"b\\\" c\" 1) |> (assert 1 \"x;y z\")");
    assert_eq!(written_list("n = (on_main 0 size) |> (print n rewrite)").unwrap(), "n = (on_main 0 size) |> (print n rewrite)");
}

#[test]
fn time_limit_ends_with_its_sequence() {
    let v = value("inner = (time_limit = 0 |> x = (time_limit = unlimited |> past) |> (past, x, past))\n(inner, past)");
    assert_eq!(v.unwrap().as_deref(), Some("((1, 0, 1), 0)"), "the innermost binding is in force, and ends with its sequence");
}

#[test]
fn switches_reach_the_runs_started_inside() {
    let v = value("inner = (use_upper = 0 |> (use_upper, keep))\n(inner, use_upper)");
    assert_eq!(v.unwrap().as_deref(), Some("((0, 2), 1)"), "an assignment binds for the steps after it, to the end of its sequence");
    let p = read("").unwrap();
    let g = p.global("toy.use_upper").unwrap();
    let after = |f: &dyn Fn() -> bool| execute_then(&p, &Options::default(), f).unwrap().1;
    assert!(after(&|| {
        let inner = g.with(Value::Word(0), || g.word() == Some(0) && after(&|| g.word() == Some(1)) && g.word() == Some(0));
        inner && g.word() == Some(1)
    }), "a program started inside a binding defines its variables as its source does; the binding is back after it");
    assert_eq!(g.word(), None, "outside a run a variable holds no value");
}

#[test]
fn locals_and_function_values_print_as_written() {
    let p = read("(def (toy.steps g) g |> n = (on_main 0 size) * 2 |> f:sym->num = (size <= n) |> (repeat n (filter f)))").unwrap();
    assert_eq!(p.def_body("toy.steps").unwrap().text(), "n = (on_main 0 size) * 2 |> f:sym->num = size <= n |> (repeat n (filter f))");
    read("(def (pick pred t) t |> (if ((pred t) > 5) rewrite id))\n(def (under k t) (size t) <= k)\n(def (each f:sym->sym g:[sym]) g |> f)\n(def (keep_if pred g:[sym]) g |> (filter pred))\n(def (toy.steps x) x |> f:sym->num = (size <= 5) |> g:sym->sym = (on_chars rewrite) |> (each g) |> (keep_if f) |> (filter (under 5)) |> (pick (on_main 0 size)))").unwrap();
}

#[test]
fn a_scoped_binding_is_bound_again_after_it() {
    let scoped = "toy.use_upper = 0\nu = (use_upper = 1 |> keep = 0 |> (use_upper, keep))\n(u, (use_upper, keep))";
    assert_eq!(value(scoped).unwrap().as_deref(), Some("((1, 0), (0, 2))"), "a variable bound in a sequence is bound again after it");
}

#[test]
fn a_run_ends_the_bindings_made_in_it() {
    let ran = value("inner = (limit = 1 |> limit)\n(inner, limit)");
    assert_eq!(ran.unwrap().as_deref(), Some("(1, 16)"), "a run ends the bindings made in it");
}

#[test]
fn a_call_before_its_definition_reads_its_arguments_as_written() {
    assert!(value("(def (f n g) g |> (repeat n (f n)))").is_ok());
}

#[test]
fn a_library_is_read_once() {
    assert_eq!(read("(import \"toy\")").unwrap(), read_raw("(import \"toy\")").unwrap(), "a second import reads nothing");
}

#[test]
fn tuples_print_back_as_written() {
    let spec = "(def (mk n t:sym) (n + 1, (t |> (clip cap) |> upper), n))\n(def (swap t:(num, num)) (a, b) = t |> (b, a))\n(def (f g) g |> u = (swap (2, 3)) |> (a, b) = u |> (if (a > b) ((c, d, e) = (mk a) |> d) id))\n(def (toy.steps g) g |> f)";
    let p = read(spec).unwrap();
    assert_eq!(
        [def(&p, "mk"), def(&p, "swap"), def(&p, "f")],
        [
            "(mk n:num t:sym) (num, sym, num) (n + 1, (t |> (clip cap) |> upper), n)",
            "(swap t:(num, num)) (num, num) (a, b) = t |> (b, a)",
            "(f g:sym) sym u = (swap (2, 3)) |> (a, b) = u |> (if (a > b) ((c, d, e) = (mk a) |> d) id)",
        ]
    );
}

#[test]
fn steps_that_pass_a_tuple_on_print_back_as_written() {
    let spec = "(def (mk n) (n + 1, n))\n(def (swap t:(num, num)) (a, b) = t |> (b, a))\n(def (f a) (mk a) |> (print \"made\" a) |> k = a * 2 |> swap |> (print k))\n(def (h) (y, z) = ((mk 1) |> (print 1)) |> x = y + z |> (u, w) = ((2, 3) |> (print x)) |> (print u w))\n(def (toy.steps g) g |> all_of |> h)";
    let p = read(spec).unwrap();
    assert_eq!(
        [def(&p, "f"), def(&p, "h")],
        [
            "(f a:num) (num, num) (mk a) |> (print \"made\" a) |> k = a * 2 |> swap |> (print k)",
            "(h) (y, z) = ((mk 1) |> (print 1)) |> x = y + z |> (u, w) = ((2, 3) |> (print x)) |> (print u w)",
        ]
    );
}

fn counted(_: &toy::Tally) -> u64 {
    0
}

#[test]
fn install_reports_carriers_and_rust_types_that_do_not_fit() {
    install();
    let mut l = Library::new("t");
    l.source("t1", "# f.\n(extern (f t:sym) num)", "a test");
    l.typed("t1.f", typed!(counted));
    let e = tenon_lang::check(&[l]).unwrap_err().to_string();
    assert!(e.starts_with("(extern (t1.f t:sym) num): host::counted ("), "{e}");
    assert!(e.ends_with(") takes a tally as parameter 1"), "{e}");
}

fn sized(t: &toy::Sym) -> u64 {
    toy::size(t) as u64
}

fn mapped<S: tenon_lang::Step<Vec<toy::Sym>, Vec<toy::Sym>>>(cx: &tenon_lang::Cx, p: &S, g: Vec<toy::Sym>) -> Result<Vec<toy::Sym>, tenon_lang::Error> {
    p.call(cx, g)
}

fn context_second(_: u64, _: &tenon_lang::Cx, t: &toy::Sym) -> u64 {
    toy::size(t) as u64
}

/// What `check` reports on a library whose source `t1` is `source` and whose code is `code`.
fn checked(source: &'static str, code: impl FnOnce(&mut Library)) -> String {
    install();
    let mut l = Library::new("t");
    l.source("t1", source, "a test");
    code(&mut l);
    tenon_lang::check(&[l]).err().map_or_else(|| "fits".into(), |e| e.to_string())
}

#[test]
fn install_checks_the_rust_paths_the_sources_declare() {
    let f = "# f.
(extern (f t:sym) num)";
    let e = checked(f, |l| {
        l.typed("t1.f", typed!(sized));
    });
    assert!(e.ends_with("is registered, and its item declares no Rust path: write (rust MODULE) in its source or @rust PATH on it"), "{e}");
    let e = checked("(rust crate::other)
# f.
(extern (f t:sym) num)", |l| {
        l.typed("t1.f", typed!(sized));
    });
    assert!(e.ends_with("is registered, and its item declares the Rust path crate::other::f"), "{e}");
    let at = "(rust host)
# f.
(extern @rust crate::sized (f t:sym) num)";
    assert_eq!(checked(at, |l| { l.typed("t1.f", typed!(sized)); }), "fits", "@rust overrides (rust MODULE); crate:: is the crate registering it");
    assert_eq!(checked("(rust host)
# f.
(extern (sized t:sym) num)", |l| { l.typed("t1.sized", typed!(sized)); }), "fits");
    let twice = "(rust host)
(rust host)
# f.
(extern (f t:sym) num)";
    assert_eq!(checked(twice, |_| {}), "library t: the source of t1: line 2: a source has one (rust MODULE)");
    let bad = checked("(rust host.f)
# f.
(extern (f t:sym) num)", |_| {});
    assert_eq!(bad, "library t: the source of t1: line 1: a Rust path is written with ::, not .: host.f");
}

#[test]
fn install_checks_the_rust_paths_of_foreign_types() {
    struct Thing;
    impl tenon_lang::Foreign for Thing {
        const NAME: &'static str = "thing";
        fn same(&self, _: &Thing) -> bool {
            true
        }
        fn show(&self) -> String {
            "thing".into()
        }
    }
    let e = checked("# A thing.
(foreign thing obj)", |l| {
        l.foreign::<Thing>(tenon_lang::rust_path!(Thing));
    });
    assert_eq!(e, "library t: the foreign type thing declares no Rust path: write (foreign @rust host::Thing ...)");
    let e = checked("# A thing.
(foreign @rust crate::Other thing obj)", |l| {
        l.foreign::<Thing>(tenon_lang::rust_path!(Thing));
    });
    assert_eq!(e, "library t: the foreign type thing is declared @rust crate::Other, and its Rust type is host::Thing");
    assert_eq!(checked("(rust crate)
# A thing.
(foreign @rust crate::Thing thing obj)", |l| { l.foreign::<Thing>(tenon_lang::rust_path!(Thing)); }), "fits");
}

#[test]
fn install_checks_the_function_parameters_and_context_of_typed_code() {
    let f = "(rust host)
# f.
(extern (mapped p:[sym]->[sym] g:[sym]) [sym])";
    assert_eq!(checked(f, |l| { l.typed("t1.mapped", typed!(mapped::<tenon_lang::RunStep<Vec<toy::Sym>, Vec<toy::Sym>>>)); }), "fits");
    let e = checked("(rust host)
# f.
(extern (mapped p:[sym]->num g:[sym]) [sym])", |l| {
        l.typed("t1.mapped", typed!(mapped::<tenon_lang::RunStep<Vec<toy::Sym>, Vec<toy::Sym>>>));
    });
    assert!(e.ends_with("takes a function from a sequence of a sym to a sequence of a sym as parameter 1"), "{e}");
    let e = checked("(rust host)
# f.
(extern (context_second n:num t:sym) num)", |l| {
        l.typed("t1.context_second", typed!(context_second));
    });
    assert!(e.ends_with("takes the context as parameter 2: a host function takes it first"), "{e}");
}

#[test]
fn a_program_declares_no_rust_paths() {
    assert_eq!(read_raw("(rust host)").unwrap_err(), "Rust paths are only declared by the sources the language and the host register");
    assert_eq!(read_raw("(crate \"regex\" \"1\")").unwrap_err(), "Rust packages are only declared by the sources the language and the host register");
}

#[test]
fn install_reads_the_crates_a_source_declares() {
    let ok = "(crate \"plain-lib\" @path \"../plain-lib\")
(crate \"regex\" \"1.10\")
(crate \"local\" @path \"lib\" \"0.2\")";
    assert_eq!(checked(ok, |_| {}), "fits");
    let bad = |item: &'static str| checked(item, |_| {});
    assert_eq!(bad("(crate \"regex\" \"1\")\n(crate \"regex\" \"2\")"), "library t: the source of t1: line 2: crate \"regex\" is written twice");
    assert_eq!(
        bad("(crate regex \"1\")"),
        "library t: the source of t1: line 1: expected (crate \"NAME\" \"VERSION\") or (crate \"NAME\" @path \"DIR\" [\"VERSION\"]): the package's name is a string"
    );
    assert_eq!(
        bad("(crate \"regex\")"),
        "library t: the source of t1: line 1: expected (crate \"NAME\" \"VERSION\") or (crate \"NAME\" @path \"DIR\" [\"VERSION\"]): (crate \"regex\") needs a version or @path"
    );
    assert_eq!(bad("(crate \"regex\" @git \"x\")"), "library t: the source of t1: line 1: unknown attribute @git of crate; known: @path");
    assert_eq!(bad("(crate \"re gex\" \"1\")"), "library t: the source of t1: line 1: (crate \"re gex\" ...): a package's name has letters, digits, - and _");
    assert!(bad("(crate \"regex\" \"1\" \"2\")").contains("expected (crate"), "a third string");
}

fn tail_first(p: tenon_lang::TailParam<Value>, x: Value) -> tenon_lang::Tail<Value> {
    p.on(x)
}

fn tail_both(p: tenon_lang::TailParam<Value>, _: tenon_lang::TailParam<Value>, x: Value) -> tenon_lang::Tail<Value> {
    p.on(x)
}

fn plain(x: Value) -> Value {
    x
}

#[test]
fn install_reports_tail_parameters_that_do_not_fit() {
    let tail = |l: &mut Library| {
        l.typed("t1.f", typed!(tail_first));
    };
    type Case = (&'static str, fn(&mut Library), &'static str);
    let cases: [Case; 7] = [
        ("(rust host)
# f.
(extern (tail_first @tail p:a->a x:a) a)", |l| {
            l.typed("t1.tail_first", typed!(tail_first));
        }, "fits"),
        ("(rust host)
# f.
(extern (f @tail n:num x:num) num)", tail, "the source of t1: line 3: f: @tail n: only a function parameter is @tail, and n is a value"),
        ("(rust host)
# f.
(extern (f @tail p:a->num x:a) a)", tail, "the source of t1: line 3: f: @tail p: a @tail parameter gives what the function gives, and p gives another type"),
        ("(rust host)
# f.
(extern (f @tails p:a->a x:a) a)", tail, "the source of t1: line 3: f: unknown attribute @tails of a parameter; known: @tail @literal"),
        ("(rust host)
# f.
(extern (plain @tail p:a->a x:a) a)", |l| {
            l.typed("t1.plain", typed!(plain));
        }, "(extern (t1.plain @tail p:a->a x:a) a): a parameter is @tail, so its code is a typed host function that gives a Tail"),
        ("(rust host)
# f.
(extern (tail_first p:a->a x:a) a)", |l| {
            l.typed("t1.tail_first", typed!(tail_first));
        }, "(extern (t1.tail_first p:a->a x:a) a): its code gives a Tail, so a function parameter is @tail"),
        ("(rust host)
# f.
(extern (tail_both @tail p:a->a q:a->a x:a) a)", |l| {
            l.typed("t1.tail_both", typed!(tail_both));
        }, "takes a @tail parameter on any value as parameter 2"),
    ];
    for (decl, code, msg) in cases {
        let e = checked(decl, code);
        assert!(e.ends_with(msg), "{decl}: {e}");
    }
}

#[test]
fn a_shared_node_is_another_memo_key_where_a_program_redefines_what_it_calls() {
    install();
    let dir = std::env::temp_dir().join(format!("tenon-ids-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let lib = dir.join("ml.tn");
    std::fs::write(&lib, "(import \"toy\")\n(def (step g:[sym]) g |> upper)\n(def (run g:[sym]) g |> (memo \"ml\" budget (best 1 step)))\n").unwrap();
    let path = lib.display().to_string().replace('\\', "/");
    let run = |own: &str| {
        let mut p = Program::new();
        p.read(format!("(import \"{path}\")\n{own}\n(sym \"ab\") |> list.one |> run")).unwrap_or_else(|e| panic!("{e}"));
        let (c, _) = p.finish().unwrap_or_else(|e| panic!("{e}"));
        execute(&c, &Options::default()).unwrap_or_else(|e| panic!("{e}")).written.unwrap()
    };
    assert_eq!(run(""), "[AB]");
    assert_eq!(run("(def (ml.step g:[sym]) g |> (toy.trim 1))"), "[a]");
    assert_eq!(run(""), "[AB]");
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn print_writes_to_the_output_of_the_run_and_of_the_runs_it_starts() {
    let (outer, inner) = (read("(print \"outer\" 1)\n2").unwrap(), read("(print \"inner\")\n3").unwrap());
    let lines = std::rc::Rc::new(std::cell::RefCell::new(String::new()));
    let sink = |l: &std::rc::Rc<std::cell::RefCell<String>>| {
        let l = l.clone();
        Some(std::rc::Rc::new(move |t: &str| l.borrow_mut().push_str(t)) as std::rc::Rc<dyn Fn(&str)>)
    };
    let options = Options { output: sink(&lines), ..Options::default() };
    let nested = execute_then(&outer, &options, || execute(&inner, &Options::default()).map(|r| r.written)).unwrap().1;
    assert_eq!(nested.unwrap().as_deref(), Some("3"));
    assert_eq!(lines.borrow().as_str(), "outer 1\ninner\n", "a run started inside a run prints where that run prints");
    let own = std::rc::Rc::new(std::cell::RefCell::new(String::new()));
    execute_then(&outer, &options, || execute(&inner, &Options { output: sink(&own), ..Options::default() })).unwrap().1.unwrap();
    assert_eq!((lines.borrow().as_str(), own.borrow().as_str()), ("outer 1\ninner\nouter 1\n", "inner\n"), "a run with an output channel of its own prints there");
}

#[test]
fn a_session_writes_its_output_where_it_is_told() {
    let mut s = tenon_lang::Session::new(vec![tenon_lang::std::library(), toy::library()]).unwrap();
    let lines = std::rc::Rc::new(std::cell::RefCell::new(String::new()));
    let l = lines.clone();
    s.set_output(Some(std::rc::Rc::new(move |t: &str| l.borrow_mut().push_str(t))));
    s.feed("(print 1)").unwrap();
    s.feed("(def (f x:num) (print \"f\" x) |> x)").unwrap();
    s.feed("(f 2)").unwrap();
    assert_eq!(lines.borrow().as_str(), "1\nf 2\n");
}
