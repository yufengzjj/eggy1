use crate::Library;
use crate::builtins::*;
use crate::typed;
use crate::types::Ty;

#[test]
fn declarations() {
    super::install();
    let s = get("if").unwrap();
    assert_eq!(s.to_string(), "(if c:a->num p:a->b q:a->b x:a) b");
    assert_eq!(s.decl(), "(extern (if c:a->num @tail p:a->b @tail q:a->b x:a) b)");
    assert_eq!(get("same").unwrap().decl(), "(extern @pure (same r:a? x:a?) num where a: eq)");
    assert_eq!(get("first").unwrap().decl(), "(extern (first p:[a]->[a]... l:[a]) [a] where a: eq)");
    assert_eq!(get("union").unwrap().decl(), "(extern @pure (union p:[a]->[b]... l:[a]) [b])");
    assert_eq!(s.arity(), "4 arguments; |> gives the last");
    assert_eq!(get("id").unwrap().arity(), "1 argument; |> gives the last");
    assert_eq!(get("print").unwrap().arity(), "1 or more arguments");
    assert_eq!(get("print").unwrap().to_string(), "(print x:a...) where a: show");
    assert_eq!(get("print").unwrap().each(), Some(0));
    assert_eq!(get("union").unwrap().each(), None);
    assert!(get("assert").unwrap().gives_nothing());
    assert!(get("load").is_none() && get("main").is_none());
    assert!(get(&crate::lexer::prefix_key("!")).unwrap().is_op() && get("!").is_none() && get("&&").is_none());
    assert_eq!(all().iter().filter(|s| s.is_op()).map(|s| s.to_string()).collect::<Vec<_>>(), ["@prefix (! a:num) num"]);
    assert_eq!(get("num.==").unwrap().to_string(), "(== x:a y:a) num where a: eq");
    assert!(all().iter().all(|s| !s.doc.is_empty()));
    let ok = "# The input.\n(extern (x g:[text]) [text])\n\n# Two lines\n# The second describes it.\n(extern (y n:text\n  t:text) text?)";
    let sigs = parse(ok, "").unwrap();
    assert_eq!(sigs[1].doc, "The second describes it.");
    assert_eq!(sigs[1].decl(), "(extern (y n:text t:text) text?)");
    let pure = parse("# Pure.\n(extern @pure (z l:[a]) [a] where a: eq)", "").unwrap();
    assert_eq!(pure[0].decl(), "(extern @pure (z l:[a]) [a] where a: eq)");
    let tuples = parse("# A tuple.\n(extern (z lims:(num, (num, [text]->[text])) g:[text]) ([text], num))", "").unwrap();
    assert_eq!(tuples[0].decl(), "(extern (z lims:(num, (num, [text]->[text])) g:[text]) ([text], num))");
    for (bad, msg) in [
        ("(extern (x g:[text]) [text])", "no description"),
        ("# a\n(extern (x g:[text]) [text])\n# b\n(extern (x g:[text]) [text])", "declared twice"),
        ("# a\n(extern (x p:[text]->[text]) [text])", "the last parameter p:[text]->[text] is a value"),
        ("# a\n(extern (x n:num... g:[text]) [text])", "only function parameters take ..."),
        ("# a\n(extern (x g:[text]) [text] where a: eq)", "unknown type a in where"),
        ("# a\n(extern (x n:int g:[text]) [text])", "unknown type int"),
        ("# a\n(extern @kept (x g:[text]) [text])", "unknown attribute @kept; known: @pure"),
        ("# a\n(extern @uncounted (x g:[text]) [text])", "unknown attribute @uncounted"),
        ("# a\n(extern @switch (x g:[text]) [text])", "unknown attribute @switch"),
        ("# a\n(extern (x g:[text]) [text]", "unclosed"),
        ("# a
(extern @timed (+ a:num b:num) num)", "unknown attribute @timed; known: @pure"),
        ("# a\n(extern @pipe (x g:[text]) [text])", "unknown attribute"),
        ("# a\n(extern (x f:text->num))", "a function without a result takes values and a last x:a..."),
        ("# a
(extern (+ a:num b:num...) num)", "an operator declared extern takes values"),
        ("# a
(extern (&& a:num b:a->num) num)", "an operator declared extern takes values"),
    ] {
        let e = parse(bad, "").unwrap_err();
        assert!(e.contains(msg), "{bad}: {e}");
    }
}

#[test]
fn condition_signatures() {
    super::install();
    let ty = |f: &str| get(f).unwrap().params[0].ty.clone();
    for f in ["filter", "any", "all", "if"] {
        assert_eq!(ty(f), Ty::func(Ty::Var(0), Ty::parse("num").unwrap()), "{f}");
    }
    assert_eq!(get("filter").unwrap().arity(), "2 arguments; |> gives the last");
    let sigs = parse("# a\n(extern (x c:text->num p:[text]->[text]... g:[text]) [text])", "").unwrap();
    assert_eq!(sigs[0].to_string(), "(x c:text->num p:[text]->[text]... g:[text]) [text]");
    assert_eq!(parse("# a\n(extern (x c:text->num... g:[text]) [text])", "").unwrap()[0].to_string(), "(x c:text->num... g:[text]) [text]");
    assert_eq!(parse("# a\n(extern (x f:text->text g:[text]) [text])", "").unwrap()[0].to_string(), "(x f:text->text g:[text]) [text]");
    assert!(!Ty::parse("text->text").unwrap().fits(&Ty::parse("[text]->[text]").unwrap()) && !Ty::parse("text->num").unwrap().fits(&Ty::parse("[text]->num").unwrap()) && !Ty::parse("[text]->[text]").unwrap().fits(&Ty::parse("text->text").unwrap()));
    for (bad, msg) in [
        ("# a\n(extern (x g:[text]) any)", "unknown type any"),
        ("# a\n(extern @eq (x g:[a]) [a])", "unknown attribute @eq; known: @pure"),
        ("# a\n(extern (x g:[a]) [a] where a: eqq)", "unknown trait eqq"),
        ("# a\n(extern (x y:a... n:num))", "a function without a result takes values and a last x:a... of a type of its own"),
    ] {
        let e = parse(bad, "").unwrap_err();
        assert!(e.contains(msg), "{bad}: {e}");
    }
}

#[test]
fn the_installed_libraries_pass_the_checks_and_install_once() {
    super::install();
    crate::check(&[super::table::library()]).unwrap();
    crate::install(vec![super::table::library()]).unwrap();
    let e = crate::install(Vec::new()).unwrap_err().to_string();
    assert_eq!(e, "the libraries std table are installed; std cannot be installed too");
}

/// The library `t` of the source `text` of module `t1`, given to `f`.
fn lib(text: &'static str, f: impl FnOnce(&mut Library)) -> Library {
    let mut l = Library::new("t");
    l.source("t1", text, "a test");
    f(&mut l);
    l
}

/// What `check` reports on `libs`.
fn error(libs: &[Library]) -> String {
    super::install();
    crate::check(libs).unwrap_err().to_string()
}

const F: &str = "# f.\n(extern @pure (f x:num) num)";

fn word(x: u64) -> u64 {
    x
}

fn text_of(x: &str) -> u64 {
    x.len() as u64
}

fn word_text(x: u64) -> String {
    x.to_string()
}

#[test]
fn install_reports_an_extern_without_code() {
    assert_eq!(error(&[lib(F, |_| {})]), "library t: extern t1.f has no code: register it");
    let method = "# a method\n(impl (show num) (extern @pure (show x:num) text))";
    let e = error(&[lib(method, |_| {})]);
    assert_eq!(e, "library t: extern t1.(show num).show has no code: register it");
}

#[test]
fn install_reports_code_without_an_extern() {
    let e = error(&[lib(F, |l| {
        l.typed("t1.f", typed!(word)).typed("t1.g", typed!(word));
    })]);
    let no = "its sources declare no extern t1.g";
    assert_eq!(e, format!("library t: the code of t1.g is registered, and {no}"));
    let e = error(&[lib(F, |l| {
        l.typed("f", typed!(word));
    })]);
    assert_eq!(e, "library t: the code of f is registered, and its sources declare no extern f");
}

#[test]
fn install_reports_a_name_given_twice() {
    let e = error(&[lib(F, |l| {
        l.typed("t1.f", typed!(word)).typed("t1.f", typed!(word));
    })]);
    assert_eq!(e, "library t: the code of t1.f is registered twice");
    let e = error(&[lib("# f.\n(extern (f x:num) num)\n# f.\n(extern (f y:num) num)", |l| {
        l.typed("t1.f", typed!(word));
    })]);
    assert_eq!(e, "library t: t1.f is declared twice");
    let two = [lib(F, |l| {
        l.typed("t1.f", typed!(word));
    }), lib(F, |l| {
        l.typed("t1.f", typed!(word));
    })];
    assert_eq!(error(&two), "library t: module t1 has two sources");
}

#[test]
fn install_checks_the_code_of_an_operator_as_any_other() {
    const NOT: &str = "(rust crate::tests::builtins)\n# not.\n(extern @prefix @pure @rust crate::tests::builtins::word (! a:num) num)";
    super::install();
    crate::check(&[lib(NOT, |l| {
        l.typed("@prefix t1.!", typed!(word));
    })])
    .unwrap();
    let e = error(&[lib(NOT, |l| {
        l.typed("@prefix t1.!", typed!(text_of));
    })]);
    assert!(e.ends_with("text_of (fn(&str) -> u64) takes a text as parameter 1"), "{e}");
    let e = error(&[lib(NOT, |l| {
        l.typed("t1.!", typed!(word));
    })]);
    assert_eq!(e, "library t: the code of t1.! is registered, and its sources declare no extern t1.!");
    let e = error(&[lib("(rust crate::tests::builtins)\n# not.\n(extern @prefix @pure (! a:num) num)", |l| {
        l.typed("@prefix t1.!", typed!(word));
    })]);
    assert!(e.ends_with("extern !: an operator's extern writes @rust PATH, since its symbol is no Rust name"), "{e}");
    let e = error(&[lib("(rust crate::tests::builtins)\n# not.\n(extern @pure @rust crate::tests::builtins::word (! a:num) num)", |l| {
        l.typed("t1.!", typed!(word));
    })]);
    assert!(e.ends_with("!: an infix operator takes two operands; one written before its operand is @prefix"), "{e}");
}

#[test]
fn install_reports_carriers_and_rust_types_that_do_not_fit() {
    let e = error(&[lib(F, |l| {
        l.typed("t1.f", typed!(text_of));
    })]);
    assert!(e.ends_with("text_of (fn(&str) -> u64) takes a text as parameter 1"), "{e}");
    let e = error(&[lib(F, |l| {
        l.typed("t1.f", typed!(word_text));
    })]);
    assert!(e.ends_with("gives a text"), "{e}");
}

fn no_dictionary(l: Vec<crate::Value>) -> Vec<crate::Value> {
    l
}

#[test]
fn install_reports_dictionaries_that_do_not_fit() {
    let e = error(&[lib("(rust crate::tests::builtins)
# f.
(extern @pure (f l:[a]) [a] where a: eq)", |l| {
        l.typed("t1.f", typed!(no_dictionary));
    })]);
    assert!(e.ends_with("takes 0 dictionaries right after the context; it takes one for each constraint of the declaration, 1"), "{e}");
}

#[test]
fn install_reports_foreign_types_without_their_rust_types() {
    let thing = "# A thing.\n(foreign thing obj)";
    let e = error(&[lib(thing, |_| {})]);
    let none = "has no Rust type: register it (Library::foreign)";
    assert_eq!(e, format!("library t: the foreign type thing {none}"));
    let e = error(&[lib("# A table.\n(foreign table word)", |l| {
        l.foreign::<super::table::Table>("Table");
    })]);
    let rust = "its Rust type Table is carried as obj";
    assert_eq!(e, format!("library t: the foreign type table is carried as word; {rust}"));
    let e = error(&[lib(thing, |l| {
        l.foreign::<super::table::Table>("Table");
    })]);
    let what = "the foreign type table, which its sources do not declare";
    assert_eq!(e, format!("library t: Table (table) is registered for {what}"));
}

#[test]
fn structural_marks_that_do_not_fit() {
    super::install();
    for (source, msg) in [
        ("(type thing <p | q>)\n(impl @structural (eq thing) (def (== x y) 1))", "(impl (eq thing)): @structural marks an implementation whose method is an extern"),
        ("(trait (sized a) (size_of x:a) num)\n(impl @structural (sized num) (def (size_of x) x))", "(impl (sized num)): @structural marks an implementation of a trait @equality or @display"),
        ("(type thing <p | q>)\n(impl @fast (eq thing) (def (== x y) 1))", "(impl (eq thing)): unknown attribute @fast; known: @structural"),
    ] {
        let e = crate::run::run(source, &crate::run::Options::default()).err().map(|e| e.to_string()).unwrap_or_default();
        assert!(e.contains(msg), "{source}: {e}");
    }
}

#[test]
fn install_reports_a_module_opened_by_another_library() {
    let e = error(&[lib(F, |l| {
        l.typed("t1.f", typed!(word)).opens("list");
    })]);
    assert_eq!(e, "library t opens module list, which is none of its sources");
}

#[test]
fn foreign_declarations_and_literals() {
    super::install();
    use crate::types::{Spelling, foreign_type, foreign_types};
    let read = |item: &str, before: &[crate::types::ForeignType]| foreign_type(item, "m", Some("d".into()), before);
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
    assert_eq!((Spelling::Integers.ty(), Spelling::Strings.ty(), Spelling::Brackets.ty()), (Some(&Ty::parse("num").unwrap()), Some(&Ty::parse("text").unwrap()), None));
    assert_eq!(read("(foreign @brackets (vec a) seq)", &[]).unwrap().decl(), "(foreign @brackets (vec a) seq)");
    assert_eq!(read("(foreign (set a) seq)", foreign_types()).unwrap().spelling, None);
    assert_eq!((Ty::parse("[num]").unwrap(), Ty::parse("[num]").unwrap().to_string()), (Ty::parse("(array num)").unwrap(), "[num]".to_string()));
    assert_eq!(get("inf").unwrap().decl(), "(extern @pure (inf) num)");
    assert_eq!(constant(&builtin("num.inf").unwrap()), Some(crate::ast::Lit::Word(u64::MAX)));
    assert_eq!(constant(&builtin("time.clock").unwrap()), None, "clock is not @pure");
    assert_eq!(constant(&builtin("list.empty").unwrap()), None, "[a] is no literal type");
}

/// A def that calls `s` on its parameters `a0`, `a1`, ..., each of its declared type with `num`
/// for every type variable, one argument for a `TYPE...` parameter, the last parameter of `s` the
/// value the body starts from; infix or prefix where an operator names `s`.
fn sample(s: &crate::types::Sig) -> String {
    let nums = vec![Ty::parse("num").unwrap(); s.vars() as usize];
    let ty = |p: &crate::types::Param| crate::sums::subst(&p.ty, &nums);
    let mut params: Vec<String> = s.params.iter().enumerate().map(|(i, p)| format!("a{i}:{}", ty(p))).collect();
    let args: Vec<String> = (0..params.len()).map(|i| format!("a{i}")).collect();
    let name = crate::names::shown(&s.module, &s.name);
    let call = match (s.is_op(), &args[..]) {
        (true, [a]) => format!("{name}{a}"),
        (true, [a, b]) => format!("({a} {name} {b})"),
        (_, []) => name,
        _ => format!("({name} {})", args.join(" ")),
    };
    let body = match &s.last {
        Some(l) => {
            params.push(format!("last:{}", ty(l)));
            format!("last |> {call}")
        }
        None => call,
    };
    format!("(def (probe {}) {body})", params.join(" "))
}

#[test]
fn every_builtin_parses_to_its_application() {
    super::install();
    for s in all() {
        let def = sample(s);
        let c = super::syntax::compiled(&def).unwrap_or_else(|e| panic!("{def}: {e}"));
        let d = c.defs.iter().rev().find(|d| d.full() == "program.probe").unwrap();
        match &*d.pipeline {
            crate::ast::Pipe::App(crate::ast::Fun::Builtin(b), _) => assert_eq!(b.sig.full(), s.full(), "{def}"),
            crate::ast::Pipe::Lit(l) => assert_eq!(Some(l), crate::builtins::constant(&crate::builtins::builtin(&s.full()).unwrap()).as_ref(), "{def} is folded"),
            p => panic!("{def}: {p:?}"),
        }
    }
}
