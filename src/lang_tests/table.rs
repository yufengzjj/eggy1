//! A foreign type with parameters, `(table k v)`, registered in the unit tests only, and the
//! tests of such types: their reading, printing, inference and errors.

use crate::lang::Value;
use crate::lang::builtins::{Impl, shown};
use crate::lang::error::Error;
use crate::lang::eval::Env;
use crate::lang::traits::Dict;
use crate::lang::run::{Options, run};
use crate::lang::types::Ty;
use crate::lang::value::Foreign;
use crate::lang::Library;
use crate::native;
use std::rc::Rc;

/// Entries in the order their keys were first put; its elements are values of the language.
#[derive(Clone)]
pub(crate) struct Table(Rc<Vec<(Value, Value)>>);

impl Foreign for Table {
    const NAME: &'static str = "table";

    fn same(&self, o: &Table) -> bool {
        self.0.len() == o.0.len() && self.0.iter().zip(o.0.iter()).all(|((k, v), (l, w))| k.same(l) && v.same(w))
    }

    fn show(&self) -> String {
        let entries: Vec<String> = self.0.iter().map(|(k, v)| format!("{}: {}", shown(k), shown(v))).collect();
        format!("table({})", entries.join(", "))
    }
}

fn new_table() -> Table {
    Table(Rc::new(Vec::new()))
}

/// The place of the key `k` in `t`, keys compared by `eq`, the dictionary of their type.
fn place(eq: &Dict, k: &Value, t: &Table, env: &Env) -> Result<Option<usize>, Error> {
    for (i, (l, _)) in t.0.iter().enumerate() {
        if eq.eq(env, l, k)? {
            return Ok(Some(i));
        }
    }
    Ok(None)
}

fn table(v: &Value) -> &Table {
    match v {
        Value::Obj(o) => o.get::<Table>().expect("a table"),
        _ => unreachable!("a table"),
    }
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
    l.source("table", include_str!("table.pipe"), "a table for tests");
    l.foreign::<Table>(crate::rust_path!(Table));
    l.func("table.new_table", native!(new_table));
    l.imp("table.put", Impl::native(|c, t| {
        let t = table(t.get());
        let mut out = (*t.0).clone();
        match place(&c.dicts()[0], c.value(0), t, c.env())? {
            Some(i) => out[i].1 = c.value(1).clone(),
            None => out.push((c.value(0).clone(), c.value(1).clone())),
        }
        Ok(Value::Obj(crate::lang::value::Obj::new(Table(Rc::new(out)))))
    }));
    l.imp("table.get", Impl::native(|c, t| {
        let t = table(t.get());
        let i = place(&c.dicts()[0], c.value(0), t, c.env())?;
        Ok(Value::opt(i.map(|i| t.0[i].1.clone())))
    }));
    l.imp("table.(show (table k v)).show", Impl::native(|c, t| {
        let (ds, env) = (c.dicts(), c.env());
        let entry = |(k, v): &(Value, Value)| {
            Ok(format!("{}: {}", ds[0].show(env, k)?, ds[1].show(env, v)?))
        };
        let entries = table(t.get()).0.iter().map(entry).collect::<Result<Vec<_>, Error>>()?;
        Ok(Value::Str(format!("table({})", entries.join(", ")).into()))
    }));
    l.imp("table.(eq (table k v)).==", Impl::native(|c, y| {
        let (ds, env) = (c.dicts(), c.env());
        let (a, b) = (table(c.value(0)), table(y.get()));
        if a.0.len() != b.0.len() {
            return Ok(Value::Word(0));
        }
        for ((k, v), (l, w)) in a.0.iter().zip(b.0.iter()) {
            if !ds[0].eq(env, k, l)? || !ds[1].eq(env, v, w)? {
                return Ok(Value::Word(0));
            }
        }
        Ok(Value::Word(1))
    }));
    l.func("table.count", native!(count));
    l.func("table.keys", native!(keys));
    l.imp("table.(weighted (table k v)).weight", Impl::native(|c, t| {
        let (key, env) = (c.dicts()[0].clone(), c.env());
        let t = t.get();
        let Value::Obj(o) = t else { unreachable!("a table") };
        let mut sum = 0;
        for (k, _) in o.get::<Table>().expect("a table").0.iter() {
            if let Value::Word(n) = key.call(0, Vec::new(), k.clone(), env)? {
                sum += n;
            }
        }
        Ok(Value::Word(sum))
    }));
    l
}

fn value(source: &str) -> Result<String, String> {
    let flow = "(import \"tests/lang/imports/flow.pipe\")";
    let ran = run(&format!("(import \"table\")\n{flow}\n{source}"), &Options::default());
    let v = ran.map_err(|e| e.to_string())?.value;
    Ok(v.map_or_else(|| "nothing".into(), |v| shown(&v)))
}

fn error(source: &str) -> String {
    value(source).expect_err(source)
}

#[test]
fn types_with_parameters_read_and_print() {
    crate::install();
    for (s, shown) in [
        ("(table term num)", "(table term num)"),
        ("( table  term   num )", "(table term num)"),
        ("[(table term num)]", "[(table term num)]"),
        ("(table term num)?", "(table term num)?"),
        ("(table term num)->num", "(table term num)->num"),
        ("(table (term->num) [num?])", "(table (term->num) [num?])"),
        ("(table (table num text) (num, term))", "(table (table num text) (num, term))"),
        ("((table term num), num)", "((table term num), num)"),
        ("(term)", "term"),
    ] {
        let t = Ty::parse(s).unwrap_or_else(|e| panic!("{s}: {e}"));
        assert_eq!(t.to_string(), shown, "{s}");
        assert_eq!(Ty::parse(shown).unwrap(), t, "{s}");
    }
    assert_ne!(Ty::parse("(table term num)").unwrap(), Ty::parse("(table term text)").unwrap(), "arguments are part of the type");
    let mut vars = Vec::new();
    let t = Ty::parse_in("(table b a)->a", Some(&mut vars)).unwrap();
    assert_eq!((t.to_string(), vars), ("(table a b)->b".to_string(), vec!['b', 'a']));
    for (bad, msg) in [
        ("table", "table has 2 type parameters, as in (table k v); found table"),
        ("(table num)", "table has 2 type parameters, as in (table k v); found (table num)"),
        ("(table num text term)", "table has 2 type parameters, as in (table k v); found (table num text term)"),
        ("[table]", "found table"),
        ("(term num)", "term has no type parameters; found (term num)"),
        ("(table num bogus)", "unknown type bogus"),
    ] {
        let e = Ty::parse(bad).unwrap_err();
        assert!(e.contains(msg), "{bad}: {e}");
    }
    assert!(crate::lang::types::known_types().contains(" (table k v),"), "{}", crate::lang::types::known_types());
}

#[test]
fn declarations_with_parameters() {
    crate::install();
    let get = crate::lang::builtins::get("table.get").unwrap();
    assert_eq!(get.decl(), "(extern @pure (get k:a t:(table a b)) b? where a: eq)");
    let t = crate::lang::types::foreign_types().iter().find(|t| t.name == "table").unwrap();
    assert_eq!((t.decl(), t.module), ("(foreign (table k v) obj)".to_string(), "table"));
    assert_eq!(crate::lang::types::Elem::named("term").unwrap().ty().decl(), "(foreign term obj)");
}

#[test]
fn values_of_types_with_parameters() {
    crate::install();
    assert_eq!(value("new_table | (put 1 \"x\") | (put 2 \"y\") | (put 1 \"z\")").unwrap(), "table(1: z, 2: y)");
    assert_eq!(value("t = (new_table | (put 1 \"x\"))\nt | (get 1) | (else \"none\")").unwrap(), "x");
    assert_eq!(value("t = (new_table | (put 1 \"x\"))\nt | (get 2) | (else \"none\")").unwrap(), "none");
    assert_eq!(value("t = (new_table | (put \"a\" 3) | (put \"b\" 4))\nt | keys").unwrap(), "[a, b]");
    assert_eq!(value("new_table | (put 1 2) | (put 3 4) | count").unwrap(), "2");
    assert_eq!(value("x = (new_table | (put 1 2))\ny = (new_table | (put 1 2))\n(same x y)").unwrap(), "1", "same compares by the impl of eq");
    assert_eq!(value("x = (new_table | (put 1 2))\ny = (new_table | (put 1 3))\nx == y").unwrap(), "0");
}

#[test]
fn inference_through_polymorphic_defs() {
    crate::install();
    let src = "(def (twice k v t) t | (put k v) | (put k v))\n(def (size_of t) (count t))\n";
    assert_eq!(value(&format!("{src}new_table | (twice 1 \"x\") | size_of")).unwrap(), "1");
    assert_eq!(value(&format!("{src}new_table | (twice \"k\" (1, 2)) | (get \"k\") | (else (0, 0))")).unwrap(), "(1, 2)");
    let mut prog = crate::lang::Program::new();
    prog.read(&format!("(import \"table\")\n(import \"tests/lang/imports/flow.pipe\")\n{src}")).unwrap();
    let (c, _) = prog.finish().unwrap();
    assert_eq!(c.signature("twice").unwrap(), "(twice k:a v:b t:(table a b)) (table a b) where a: eq");
    assert_eq!(c.signature("size_of").unwrap(), "(size_of t:(table a b)) num");
    assert_eq!(value("(def (f t:(table num text)) (count t))\nnew_table | (put 1 \"x\") | f").unwrap(), "1");
    let t = value("t = (new_table | (put 1 \"x\"))\n(print t)\n0").map(|_| crate::lang::builtins::PRINTED.with(|p| p.borrow().last().cloned().unwrap()));
    assert_eq!(t.unwrap(), "table(1: x)");
}

#[test]
fn errors_of_types_with_parameters() {
    crate::install();
    let e = error("(def (f t:(table num)) (count t))\n0");
    assert!(e.contains("type (table num) of parameter t: table has 2 type parameters, as in (table k v); found (table num)"), "{e}");
    let e = error("(def (f t:table) (count t))\n0");
    assert!(e.contains("table has 2 type parameters, as in (table k v); found table"), "{e}");
    let e = error("(def (f t:(term num)) t)\n0");
    assert!(e.contains("term has no type parameters; found (term num)"), "{e}");
    let e = error("(def (f t:(table num text)) (count t))\n(f (new_table | (put 1 2)))");
    assert!(e.contains("(table num num)") && e.contains("t:(table num text)"), "{e}");
    let e = error("t = (new_table | (put 1 \"x\"))\nt | (put \"k\" \"y\")");
    assert!(e.contains("\"k\" gives text, not a num"), "{e}");
    let e = error("t = new_table\n0");
    assert!(e.contains("(table a b)"), "{e}");
    let e = error("(foreign (pair a b) obj)");
    assert!(e.contains("foreign types are only declared by the sources the language and the host register"), "{e}");
}

#[test]
fn impls_for_types_with_parameters() {
    crate::install();
    let sized = "(new_table) | (put 3 \"a\") | (put 4 \"b\") | weight";
    assert_eq!(value(sized), Ok("7".into()));
    assert_eq!(value("(def (twice t) (weight t) * 2)
(new_table) | (put 5 1) | twice"), Ok("10".into()));
    assert_eq!(error("(new_table) | (put \"a\" 1) | weight"), "weight: text has no weighted: write (impl (weighted text) ...)");
}
