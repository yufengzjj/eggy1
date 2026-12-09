//! A library installed without std (`install` takes exactly the libraries given): programs on it
//! run, and what std would give is an error only where a program or a declaration uses it. A
//! process installs one set of libraries, so these tests are a binary of their own.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::rc::Rc;
use tenon_lang::{Library, Options, Program, execute, typed};

const BARE: &str = "\
# The module bare: words and their sum, without std.

(rust crate::lib)

# Machine words.
(foreign @rust u64 w word)

(infix left 5 +)

# x plus y, wrapping.
(extern @rust crate::lib::add @pure (+ x:w y:w) w)

# The word 1.
(extern @pure (one) w)

# x written to the output in decimal, on a line of its own.
(extern (note x:w))
";

const LITS: &str = "\
# The module lits: the integer literals are words.

(literal integer w)
";

const HALFS: &str = "\
# The module halfs: 32-bit words, the integer literals among them.

(rust crate::lib)

# Words of 32 bits.
(foreign @rust u32 h word)

(literal integer h)

# x written to the output in decimal, on a line of its own.
(extern (note_h x:h))
";

mod lib {
    use tenon_lang::Cx;

    pub fn add(x: u64, y: u64) -> u64 {
        x.wrapping_add(y)
    }

    pub fn one() -> u64 {
        1
    }

    pub fn note(cx: &Cx, x: u64) {
        cx.output(&format!("{x}\n"));
    }

    pub fn note_h(cx: &Cx, x: u32) {
        cx.output(&format!("{x}\n"));
    }

    pub fn maybe(x: u64) -> Option<u64> {
        (x != 0).then_some(x)
    }
}

fn install() {
    let mut l = Library::new("bare");
    l.source("bare", BARE, "words").source("lits", LITS, "integer literals").source("halfs", HALFS, "32-bit words").opens("bare");
    l.word::<u64>("w", "u64");
    l.word::<u32>("h", "u32");
    l.typed("bare.+", typed!(lib::add));
    l.typed("bare.one", typed!(lib::one));
    l.typed("bare.note", typed!(lib::note));
    l.typed("halfs.note_h", typed!(lib::note_h));
    tenon_lang::install(vec![l]).unwrap_or_else(|e| panic!("{e}"));
}

/// What the program `source` writes to the output and the value it gives, as its `show` writes it.
fn run(source: &str) -> Result<(String, Option<String>), String> {
    install();
    let mut prog = Program::new();
    prog.read(source.to_string()).map_err(|e| e.to_string())?;
    let (c, _) = prog.finish().map_err(|e| e.to_string())?;
    let out = Rc::new(RefCell::new(String::new()));
    let o = out.clone();
    let options = Options { output: Some(Rc::new(move |s: &str| o.borrow_mut().push_str(s))), ..Options::default() };
    let value = execute(&c, &options).map_err(|e| e.to_string())?.written;
    let written = out.borrow().clone();
    Ok((written, value))
}

fn error(source: &str) -> String {
    run(source).err().unwrap_or_else(|| panic!("{source}: no error"))
}

#[test]
fn a_program_runs_on_a_library_without_std() {
    let source = "(import \"lits\")\n(def (twice x) x + x)\n(note (one) + 2)\n(note (twice 0x15))";
    assert_eq!(run(source), Ok(("3\n42\n".into(), None)));
}

#[test]
fn a_literal_of_a_narrower_word_type_is_cut_to_its_width() {
    let source = "(import \"halfs\")\n(note_h 0x100000005)\n(note_h 4294967295)\n(note_h 0xffffffffffffffff)";
    assert_eq!(run(source), Ok(("5\n4294967295\n4294967295\n".into(), None)));
}

#[test]
fn a_type_carried_by_word_is_registered_by_word() {
    install();
    let mut l = Library::new("c");
    l.source("c", "# The module c.\n\n# Words.\n(foreign @rust u64 cw word)\n", "a test");
    l.carried::<u64>("cw", "u64", tenon_lang::Carrier::Word);
    let e = tenon_lang::check(&[l]).err().map(|e| e.to_string());
    assert_eq!(e.as_deref(), Some("library c: u64 (cw) is carried as word: register it with Library::word"));
}

#[test]
fn a_literal_without_a_visible_binding_has_no_type() {
    assert_eq!(error("(note 3)"), "no (literal integer ...) is visible: 3 has no type");
    assert_eq!(error("(note (one))\n\"a\""), "no (literal string ...) is visible: \"a\" has no type");
}

#[test]
fn x_postfix_needs_a_type_postfix() {
    let e = error("(def (f x:w?) x)");
    assert!(e.ends_with("no installed source declares a type @postfix, which X? writes"), "{e}");
}

#[test]
fn brackets_need_a_foreign_type_brackets() {
    let e = error("(def (f x:[w]) x)");
    assert!(e.ends_with("no installed source declares a foreign type @brackets, which [X] writes"), "{e}");
}

#[test]
fn the_program_value_needs_a_trait_display() {
    assert_eq!(error("(one)"), "the program writes its value one: no installed source declares a trait @display");
}

#[test]
fn operators_are_those_the_library_declares() {
    let e = error("(import \"lits\")\n(note (1 == 2))");
    assert!(e.starts_with("== is no infix operator here"), "{e}");
}

/// A library of the module `m` whose source declares `decl` after `(rust crate::lib)`, the code
/// of `m.maybe` the typed function `lib::maybe`.
fn maybe(decl: &'static str) -> String {
    install();
    let text: &'static str = Box::leak(format!("# The module m.\n\n(rust crate::lib)\n\n# x where it is not 0.\n{decl}\n").into_boxed_str());
    let mut l = Library::new("m");
    l.source("m", text, "a test");
    l.typed("m.maybe", typed!(lib::maybe));
    tenon_lang::check(&[l]).err().map_or_else(|| "fits".into(), |e| e.to_string())
}

#[test]
fn an_option_in_a_host_function_needs_a_type_postfix() {
    let e = maybe("(extern @pure (maybe x:w) w)");
    assert!(e.ends_with("takes or gives an Option, and no installed source declares a type @postfix, which X? writes"), "{e}");
    let e = maybe("(extern @pure (maybe x:w) w?)");
    assert!(e.ends_with("no installed source declares a type @postfix, which X? writes"), "{e}");
}
