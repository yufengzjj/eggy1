//! A foreign type with parameters, `(table k v)`, registered in the unit tests only, and the
//! tests of such types: their reading, printing, inference and errors.

use crate::Value;
use crate::host::builtins::shown;
use crate::error::Error;
use crate::std::io::Show;
use crate::std::num::Eq;
use crate::interp::run::{Options, run};
use crate::types::Ty;
use crate::host::value::Foreign;
use crate::{Cx, Library, RunDict};
use crate::typed;
use std::rc::Rc;
use std::sync::Arc;

/// Entries in the order their keys were first put; its elements are values of the language.
#[derive(Clone)]
pub(crate) struct Table(Rc<Vec<(Value, Value)>>);

impl Foreign for Table {
    const NAME: &'static str = "table";

    fn same(&self, o: &Table) -> bool {
        self.0.len() == o.0.len() && self.0.iter().zip(o.0.iter()).all(|((k, v), (l, w))| k.same(l) && v.same(w))
    }

    fn show(&self) -> String {
        let entries: Vec<String> = self.0.iter().map(|(k, v)| format!("{}: {}", written(k), written(v))).collect();
        format!("table({})", entries.join(", "))
    }
}

/// The Rust trait of `weighted`.
pub(crate) trait Weighted<A> {
    fn weight(&self, cx: &Cx, x: &A) -> Result<u64, Error>;
}

crate::run_dict! {
    impl<A> Weighted<A> {
        fn weight(x: &A) -> u64;
    }
}

fn new_table() -> Table {
    Table(Rc::new(Vec::new()))
}

/// The place of the key `k` in `t`, keys compared by `eq`, the dictionary of their type.
fn place<E: Eq<Value>>(cx: &Cx, eq: &E, k: &Value, t: &Table) -> Result<Option<usize>, Error> {
    for (i, (l, _)) in t.0.iter().enumerate() {
        if eq.eq(cx, l, k)? != 0 {
            return Ok(Some(i));
        }
    }
    Ok(None)
}

fn put<E: Eq<Value>>(cx: &Cx, eq: &E, k: Value, v: Value, t: &Table) -> Result<Table, Error> {
    let mut out = (*t.0).clone();
    match place(cx, eq, &k, t)? {
        Some(i) => out[i].1 = v,
        None => out.push((k, v)),
    }
    Ok(Table(Rc::new(out)))
}

fn get<E: Eq<Value>>(cx: &Cx, eq: &E, k: Value, t: &Table) -> Result<Option<Value>, Error> {
    Ok(place(cx, eq, &k, t)?.map(|i| t.0[i].1.clone()))
}

fn show_table<K: Show<Value>, V: Show<Value>>(cx: &Cx, ks: &K, vs: &V, t: &Table) -> Result<Arc<str>, Error> {
    let entry = |(k, v): &(Value, Value)| Ok(format!("{}: {}", ks.show(cx, k)?, vs.show(cx, v)?));
    let entries = t.0.iter().map(entry).collect::<Result<Vec<_>, Error>>()?;
    Ok(format!("table({})", entries.join(", ")).into())
}

fn eq_table<K: Eq<Value>, V: Eq<Value>>(cx: &Cx, ks: &K, vs: &V, a: &Table, b: &Table) -> Result<u64, Error> {
    if a.0.len() != b.0.len() {
        return Ok(0);
    }
    for ((k, v), (l, w)) in a.0.iter().zip(b.0.iter()) {
        if ks.eq(cx, k, l)? == 0 || vs.eq(cx, v, w)? == 0 {
            return Ok(0);
        }
    }
    Ok(1)
}

fn weigh<W: Weighted<Value>>(cx: &Cx, key: &W, t: &Table) -> Result<u64, Error> {
    let mut sum = 0;
    for (k, _) in t.0.iter() {
        sum += key.weight(cx, k)?;
    }
    Ok(sum)
}

fn count(t: &Table) -> usize {
    t.0.len()
}

fn keys(t: &Table) -> Vec<Value> {
    t.0.iter().map(|(k, _)| k.clone()).collect()
}

/// The module `table`, which `(import "table")` reads, and its Rust code.
pub(crate) fn library() -> Library {
    let mut l = Library::new("table");
    l.source("table", include_str!("table.tn"), "a table for tests");
    l.foreign::<Table>(crate::rust_path!(Table));
    l.typed("table.new_table", typed!(new_table));
    l.typed("table.put", typed!(put::<RunDict>));
    l.typed("table.get", typed!(get::<RunDict>));
    l.typed("table.(show (table k v)).show", typed!(show_table::<RunDict, RunDict>));
    l.typed("table.(eq (table k v)).==", typed!(eq_table::<RunDict, RunDict>));
    l.typed("table.count", typed!(count));
    l.typed("table.keys", typed!(keys));
    l.typed("table.(weighted (table k v)).weight", typed!(weigh::<RunDict>));
    l
}

fn value(source: &str) -> Result<String, String> {
    value_with(source, &Options::default())
}

fn value_with(source: &str, options: &Options) -> Result<String, String> {
    let flow = "(import \"tests/lang/imports/flow.tn\")";
    let ran = run(format!("(import \"table\")\n{flow}\n{source}"), options);
    let v = ran.map_err(|e| e.to_string())?.value;
    Ok(v.map_or_else(|| "nothing".into(), |v| written(&v)))
}

/// `v` as std's `show` writes the values these tests give.
fn written(v: &Value) -> String {
    match v {
        Value::Seq(g) => format!("[{}]", g.iter().map(written).collect::<Vec<_>>().join(", ")),
        v => shown(v),
    }
}

fn error(source: &str) -> String {
    value(source).expect_err(source)
}

#[test]
fn types_with_parameters_read_and_print() {
    super::install();
    for (s, shown) in [
        ("(table text num)", "(table text num)"),
        ("( table  text   num )", "(table text num)"),
        ("[(table text num)]", "[(table text num)]"),
        ("(table text num)?", "(table text num)?"),
        ("(table text num)->num", "(table text num)->num"),
        ("(table (text->num) [num?])", "(table (text->num) [num?])"),
        ("(table (table num text) (num, text))", "(table (table num text) (num, text))"),
        ("((table text num), num)", "((table text num), num)"),
        ("(text)", "text"),
    ] {
        let t = Ty::parse(s).unwrap_or_else(|e| panic!("{s}: {e}"));
        assert_eq!(t.to_string(), shown, "{s}");
        assert_eq!(Ty::parse(shown).unwrap(), t, "{s}");
    }
    assert_ne!(Ty::parse("(table text num)").unwrap(), Ty::parse("(table text text)").unwrap(), "arguments are part of the type");
    let mut vars = Vec::new();
    let t = Ty::parse_in("(table b a)->a", Some(&mut vars)).unwrap();
    assert_eq!((t.to_string(), vars), ("(table a b)->b".to_string(), vec!['b', 'a']));
    for (bad, msg) in [
        ("table", "table has 2 type parameters, as in (table k v); found table"),
        ("(table num)", "table has 2 type parameters, as in (table k v); found (table num)"),
        ("(table num text text)", "table has 2 type parameters, as in (table k v); found (table num text text)"),
        ("[table]", "found table"),
        ("(text num)", "text has no type parameters; found (text num)"),
        ("(table num bogus)", "unknown type bogus"),
    ] {
        let e = Ty::parse(bad).unwrap_err();
        assert!(e.contains(msg), "{bad}: {e}");
    }
    assert!(crate::types::known_types().contains(" (table k v),"), "{}", crate::types::known_types());
}

#[test]
fn declarations_with_parameters() {
    super::install();
    let get = crate::host::builtins::get(crate::sym::Full::of_text("table.get")).unwrap();
    assert_eq!(get.decl(), "(extern @pure (get k:a t:(table a b)) b? where a: eq)");
    let t = crate::types::foreign_types().iter().find(|t| t.name == "table").unwrap();
    assert_eq!((t.decl(), t.module.as_str()), ("(foreign (table k v) obj)".to_string(), "table"));
    assert_eq!(crate::types::Elem::named("text").unwrap().ty().decl(), "(foreign text str)");
}

#[test]
fn values_of_types_with_parameters() {
    super::install();
    assert_eq!(value("new_table |> (put 1 \"x\") |> (put 2 \"y\") |> (put 1 \"z\")").unwrap(), "table(1: z, 2: y)");
    assert_eq!(value("t = (new_table |> (put 1 \"x\"))\nt |> (get 1) |> (else \"none\")").unwrap(), "x");
    assert_eq!(value("t = (new_table |> (put 1 \"x\"))\nt |> (get 2) |> (else \"none\")").unwrap(), "none");
    assert_eq!(value("t = (new_table |> (put \"a\" 3) |> (put \"b\" 4))\nt |> keys").unwrap(), "[a, b]");
    assert_eq!(value("new_table |> (put 1 2) |> (put 3 4) |> count").unwrap(), "2");
    assert_eq!(value("x = (new_table |> (put 1 2))\ny = (new_table |> (put 1 2))\n(same x y)").unwrap(), "1", "same compares by the impl of eq");
    assert_eq!(value("x = (new_table |> (put 1 2))\ny = (new_table |> (put 1 3))\nx == y").unwrap(), "0");
}

#[test]
fn inference_through_polymorphic_defs() {
    super::install();
    let src = "(def (twice k v t) t |> (put k v) |> (put k v))\n(def (size_of t) (count t))\n";
    assert_eq!(value(&format!("{src}new_table |> (twice 1 \"x\") |> size_of")).unwrap(), "1");
    assert_eq!(value(&format!("{src}new_table |> (twice \"k\" (1, 2)) |> (get \"k\") |> (else (0, 0))")).unwrap(), "(1, 2)");
    let mut prog = crate::Program::new();
    prog.read(format!("(import \"table\")\n(import \"tests/lang/imports/flow.tn\")\n{src}")).unwrap();
    let (c, _) = prog.finish().unwrap();
    assert_eq!(c.signature("twice").unwrap(), "(twice k:a v:b t:(table a b)) (table a b) where a: eq");
    assert_eq!(c.signature("size_of").unwrap(), "(size_of t:(table a b)) num");
    assert_eq!(value("(def (f t:(table num text)) (count t))\nnew_table |> (put 1 \"x\") |> f").unwrap(), "1");
    let out = std::rc::Rc::new(std::cell::RefCell::new(String::new()));
    let o = out.clone();
    let options = Options { output: Some(std::rc::Rc::new(move |s: &str| o.borrow_mut().push_str(s))), ..Options::default() };
    value_with("t = (new_table |> (put 1 \"x\"))\n(print t)\n0", &options).unwrap();
    assert_eq!(*out.borrow(), "table(1: x)\n");
}

#[test]
fn errors_of_types_with_parameters() {
    super::install();
    let e = error("(def (f t:(table num)) (count t))\n0");
    assert!(e.contains("type (table num) of parameter t: table has 2 type parameters, as in (table k v); found (table num)"), "{e}");
    let e = error("(def (f t:table) (count t))\n0");
    assert!(e.contains("table has 2 type parameters, as in (table k v); found table"), "{e}");
    let e = error("(def (f t:(text num)) t)\n0");
    assert!(e.contains("text has no type parameters; found (text num)"), "{e}");
    let e = error("(def (f t:(table num text)) (count t))\n(f (new_table |> (put 1 2)))");
    assert!(e.contains("(table num num)") && e.contains("t:(table num text)"), "{e}");
    let e = error("t = (new_table |> (put 1 \"x\"))\nt |> (put \"k\" \"y\")");
    assert!(e.contains("\"k\" gives text, not a num"), "{e}");
    let e = error("t = new_table\n0");
    assert!(e.contains("(table a b)"), "{e}");
    let e = error("(foreign (pair a b) obj)");
    assert!(e.contains("foreign types are only declared by the sources the language and the host register"), "{e}");
}

#[test]
fn impls_for_types_with_parameters() {
    super::install();
    let sized = "(new_table) |> (put 3 \"a\") |> (put 4 \"b\") |> weight";
    assert_eq!(value(sized), Ok("7".into()));
    assert_eq!(value("(def (twice t) (weight t) * 2)
(new_table) |> (put 5 1) |> twice"), Ok("10".into()));
    assert_eq!(error("(new_table) |> (put \"a\" 1) |> weight"), "weight: text has no weighted: write (impl (weighted text) ...)");
}
