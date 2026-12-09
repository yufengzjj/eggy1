//! Each program `build.rs` compiled gives what the closure compilation of its source gives: its
//! prints, its value, its error and the toy's memo hits.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::rc::Rc;
use tenon_lang::{Cx, Error, Options, Program, execute};
use tenon_rust_toy::{binds, globals, limit, loops, memo, steps, toy, words};

type Run = fn(&Cx) -> Result<Option<String>, Error>;

fn outcome(printed: &[String], r: Result<Option<String>, Error>) -> String {
    let mut s: String = printed.iter().map(|p| format!("print: {p}")).collect();
    match r {
        Ok(Some(v)) => s += &format!("value: {v}\n"),
        Ok(None) => {}
        Err(e) => s += &format!("error: {e}\n"),
    }
    s + &format!("memo hits: {}\n", toy::memo_hits())
}

fn run(f: impl FnOnce(&Options) -> Result<Option<String>, Error>) -> String {
    let printed = Rc::new(RefCell::new(Vec::new()));
    let sink = printed.clone();
    let options = Options { output: Some(Rc::new(move |s: &str| sink.borrow_mut().push(s.to_string()))), ..Options::default() };
    let r = f(&options);
    outcome(&printed.borrow(), r)
}

#[test]
fn compiled_programs_give_what_the_closure_compilation_gives() {
    tenon_lang::install(vec![tenon_lang::std::library(), toy::library()]).unwrap_or_else(|e| panic!("{e}"));
    let programs: [(&str, Run); 7] = [("programs/memo.tn", memo::run), ("programs/steps.tn", steps::run), ("programs/limit.tn", limit::run), ("programs/loops.tn", loops::run), ("programs/globals.tn", globals::run), ("programs/binds.tn", binds::run), ("programs/words.tn", words::run)];
    for (path, compiled) in programs {
        let text = std::fs::read_to_string(path).unwrap();
        let closure = run(|o| {
            let mut p = Program::new();
            p.read(text.clone())?;
            let (c, _) = p.finish()?;
            execute(&c, o).map(|r| r.written)
        });
        let got = run(|o| tenon_lang::rt::run(o, compiled));
        assert_eq!(closure, got, "{path}");
        assert!(!closure.contains("error:"), "{path}: {closure}");
    }
}

#[test]
fn settings_cut_a_word_to_the_width_of_its_variable() {
    tenon_lang::install(vec![tenon_lang::std::library(), toy::library()]).unwrap_or_else(|e| panic!("{e}"));
    let mut s = words::Settings::default();
    assert!(s.set_word("program.half", 0x1_0000_0005));
    assert!(s.set_word("program.byte", 0x105));
    assert!(s.set_word("program.small", 0xffff));
    let got = run(|o| tenon_lang::rt::run(o, |cx| words::run_with(cx, &s)));
    assert_eq!(got, "print: 5 5 -1\nmemo hits: 0\n");
}
