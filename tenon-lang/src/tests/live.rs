//! Reading, checking and running programs, and feeding a session, keep nothing of a program
//! once what holds it is dropped. Each test runs on a thread of its own, whose counts
//! (`crate::live`) no other test changes.

use crate::interp::live::{Kind, counts};
use crate::interp::run::{Options, execute};
use crate::interp::session::Session;
use crate::parse::source::Program;

const PROGRAM: &str = r#"
(def @junction (apply step x) (step x))
(def @junction (map step l) (list.map step l))
(def @convert (one x) (list.one x))
(type @derive eq @derive show (tree a) <leaf | node: ((tree a), a, (tree a))>)
(type @derive eq @derive show shape <dot | box: (num, num)>)
(trait (sized a) (size_of x:a) num)
(impl (sized num) (def (size_of x) x + 100))
(impl (sized text) (def (size_of x) 2))
(impl (sized (tree a)) (def (size_of t) t |> (case leaf 0 (node (l, v, r)) (size_of l) + 1 + (size_of r))))
(def @inline (twice f x) x |> f |> f)
(def (inc n) n + 1)
(def (total l) l |> (list.map size_of) |> (list.filter (id > 0)))
(def (area s) s |> (case dot 0 (box (w, h)) w * h))
(def (pair_up n) (n, n + 1))
tr = (node ((node (leaf, 1, leaf)), 2, leaf))
g:num->num = (id + 2)
(a, b) = (pair_up 3)
k = (a |> (union id 2 (id + b)))
p = (k |> inc |> g)
q = (twice inc 5) + (size_of tr) + (size_of "ab") + (area (box (2, 3)))
(tr == tr, (total k), p, q, (shape_eq (box (1, 2))), ((box (1, 2)) == dot))
"#;

const HELPERS: &str = "(def (shape_eq s) s == s)\n";

/// `PROGRAM` with its types, tags and trait named apart by `p`: the built-ins reading a program
/// makes are shared with the programs that make equal ones, on other threads too.
fn program(p: &str) -> String {
    let mut text = format!("{HELPERS}{PROGRAM}");
    for n in ["tree", "leaf", "node", "shape", "dot", "box", "sized", "size_of"] {
        text = text.replace(n, &format!("{p}{n}"));
    }
    text
}

fn on_own_thread(f: impl FnOnce() + Send + 'static) {
    std::thread::spawn(f).join().unwrap_or_else(|e| std::panic::resume_unwind(e));
}

fn compile_and_run(text: &str) -> String {
    let mut p = Program::new();
    p.read(text.to_string()).unwrap_or_else(|e| panic!("{e}"));
    let (c, _) = p.finish().unwrap_or_else(|e| panic!("{e}"));
    let r = execute(&c, &Options::default()).unwrap_or_else(|e| panic!("{e}"));
    r.written.unwrap_or_default()
}

fn changed(before: &[(Kind, i64)]) -> Vec<(Kind, i64, i64)> {
    counts().iter().zip(before).filter(|(a, b)| a.1 != b.1).map(|(a, b)| (a.0, b.1, a.1)).collect()
}

#[test]
fn programs_read_checked_run_and_dropped_leave_nothing() {
    super::install();
    on_own_thread(|| {
        let text = program("r");
        let first = compile_and_run(&text);
        assert_eq!(first, "(1, [103, 102, 107], [6, 5, 10], 17, 1, 0)");
        compile_and_run(&text);
        let before = counts();
        for i in 0..1000 {
            let text = format!("(def (extra{i} x) x + {i})\n{text}");
            assert_eq!(compile_and_run(&text), first);
        }
        assert_eq!(changed(&before), [], "kind, live before, live after");
    });
}

#[test]
fn a_session_with_redefinitions_leaves_nothing_once_dropped() {
    super::install();
    on_own_thread(|| {
        let feed_all = |s: &mut Session, i: usize| {
            for item in [
                format!("(def (inc n) n + {i})"),
                format!("(def @inline (twice f x) x |> f |> f |> (id + {i}))"),
                "(def @junction (apply step x) (step x))".into(),
                "(def @junction (map step l) (list.map step l))".into(),
                "(def @convert (one x) (list.one x))".into(),
                format!("(type @derive eq @derive show sshape{i} <sdot{i} | sbox{i}: (num, num)>)"),
                format!("(trait (sized{i} a) (size_of{i} x:a) num)"),
                format!("(impl (sized{i} num) (def (size_of{i} x) x + {i}))"),
                format!("(def (area{i} s) s |> (case sdot{i} 0 (sbox{i} (w, h)) w * h))"),
                format!("(def (scale n:num) n * {i})"),
                format!("v = (area{i} (sbox{i} (2, {i})))"),
                "(a, b) = (v, v + 1)".into(),
                "a |> (union id (id + 1)) |> inc |> (twice inc)".into(),
                format!("(size_of{i} a) + (area{i} sdot{i}) + (scale 1)"),
            ] {
                s.feed(item.clone()).unwrap_or_else(|e| panic!("{item}: {e}"));
            }
        };
        let mut warm = Session::new(vec![crate::std::library(), super::table::library()]).unwrap();
        feed_all(&mut warm, 0);
        drop(warm);
        let before = counts();
        let mut s = Session::new(vec![crate::std::library(), super::table::library()]).unwrap();
        for i in 1..=100 {
            feed_all(&mut s, i);
        }
        assert_eq!(s.feed("(size_of100 a)").unwrap().shown.as_deref(), Some("300"));
        drop(s);
        assert_eq!(changed(&before), [], "kind, live before, live after");
    });
}

#[test]
fn the_definitions_and_implementations_of_a_program_go_with_it() {
    super::install();
    on_own_thread(|| {
        let mut p = Program::new();
        p.read(program("d")).unwrap();
        let (c, _) = p.finish().unwrap();
        execute(&c, &Options::default()).unwrap();
        let own = |d: &&std::sync::Arc<crate::sema::defs::Def>| d.module == "program";
        let defs: Vec<_> = c.defs.iter().filter(own).map(std::sync::Arc::downgrade).collect();
        let impls: Vec<_> = c.globals.space.impls.iter().filter(|i| i.module == "program").map(std::sync::Arc::downgrade).collect();
        assert!(defs.len() >= 8 && impls.len() >= 5, "{} defs, {} impls", defs.len(), impls.len());
        drop(c);
        assert!(defs.iter().all(|d| d.strong_count() == 0));
        assert!(impls.iter().all(|i| i.strong_count() == 0));
    });
}

#[test]
fn libraries_of_other_texts_are_kept_a_few_at_a_time() {
    super::install();
    let dir = std::env::temp_dir().join(format!("tenon-live-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let lib = dir.join("lib.tn");
    let path = lib.display().to_string().replace('\\', "/");
    for i in 0..3 * crate::parse::source::LIBRARIES_KEPT {
        std::fs::write(&lib, format!("(def (plus x) x + {i})\n")).unwrap();
        assert_eq!(compile_and_run(&format!("(import \"{path}\")\n(plus 1)")), (i + 1).to_string());
        assert!(crate::parse::source::libraries_kept() <= crate::parse::source::LIBRARIES_KEPT);
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_library_keeps_its_own_junctions_whatever_the_programs_reading_it_define() {
    super::install();
    let dir = std::env::temp_dir().join(format!("tenon-junctions-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let lib = dir.join("lib.tn");
    std::fs::write(&lib, "(def @junction (apply step x) (step x))\n(def (lib_inc n:num) n + 1)\n(def (lib_bump n:num) n |> lib_inc)\nlib_seen = (3 |> lib_inc)\n").unwrap();
    let path = lib.display().to_string().replace('\\', "/");
    let run = |own: &str| compile_and_run(&format!("(import \"{path}\")\n{own}\nmine = (3 |> lib_inc)\n((lib_bump 3), lib.lib_seen, mine)"));
    let twice = "(def @junction (twice step x) (step (step x)))";
    let thrice = "(def @junction (thrice step x) (step (step (step x))))";
    for _ in 0..2 {
        assert_eq!(run(twice), "(4, 4, 5)");
        assert_eq!(run(thrice), "(4, 4, 6)");
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn failed_items_fed_again_and_again_leave_nothing() {
    super::install();
    on_own_thread(|| {
        let mut s = Session::new(vec![crate::std::library(), super::table::library()]).unwrap();
        s.feed("(def @junction (apply step x) (step x))\n(def (inc n:num) n + 1)\nk = 1\n2").unwrap();
        let named_apart = |f: &str| ["shape", "dot", "box", "sized", "size_of"].iter().fold(f.to_string(), |f, n| f.replace(n, &format!("lf{n}")));
        let failing: Vec<String> = super::session::FAILING.iter().map(|f| named_apart(f)).collect();
        let fail_all = |s: &mut Session| {
            for f in &failing {
                assert!(s.feed(f.clone()).is_err(), "{f}");
            }
        };
        fail_all(&mut s);
        let held = |s: &Session| (s.globals.len(), s.left.len(), s.left_values.len(), s.history.len(), s.prog.passes.program.len(), s.prog.passes.defs.len());
        let (before, sizes) = (counts(), held(&s));
        for _ in 0..50 {
            fail_all(&mut s);
        }
        assert_eq!(changed(&before), [], "kind, live before, live after");
        assert_eq!(held(&s), sizes);
        assert_eq!(s.feed("k |> inc").unwrap().shown.as_deref(), Some("2"));
    });
}

#[test]
fn redefinitions_fed_again_and_again_keep_one_of_each() {
    super::install();
    on_own_thread(|| {
        let mut s = Session::new(vec![crate::std::library(), super::table::library()]).unwrap();
        let feed_all = |s: &mut Session, i: usize| {
            for item in [
                "(def @junction (apply step x) (step x))".to_string(),
                "(def @convert (one x) (list.one x))".into(),
                format!("(def @inline (rtw x) x + {i})"),
                format!("(def (rinc n:num) n + {i})"),
                "(def (ruse n:num) (rtw n) |> rinc)".into(),
            ] {
                s.feed(item.clone()).unwrap_or_else(|e| panic!("{item}: {e}"));
            }
        };
        feed_all(&mut s, 0);
        feed_all(&mut s, 1);
        let (before, defs) = (counts(), s.prog.passes.defs.len());
        for i in 2..100 {
            feed_all(&mut s, i);
        }
        assert_eq!(changed(&before), [], "kind, live before, live after");
        assert_eq!(s.prog.passes.defs.len(), defs);
        assert_eq!(s.feed("(ruse 1)").unwrap().shown.as_deref(), Some("199"));
    });
}
