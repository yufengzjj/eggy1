use crate::lang::run::*;
use crate::lang::source::Program;
use crate::lang::vars::{INF, get};
use crate::lang::Compiled;

fn passes(source: &str) -> Compiled {
    let mut p = Program::new();
    p.read(source).unwrap();
    p.finish().unwrap().0
}

#[test]
fn caller_globals_come_first() {
    crate::passes::mba_names();
    let r = execute_then(&passes("(import \"mba\")\nmba.trace = 0\nmba.num_type = u16"), &[("num_type", "u8"), ("restarts", "5")], || (crate::rust_vars::num_type(), get(crate::rust_vars::RESTARTS))).unwrap().1;
    assert_eq!(r, ("u16", INF), "the caller's globals come first; the program's definitions replace them");
}

#[test]
fn a_call_before_its_definition_needs_its_arguments() {
    crate::passes::mba_names();
    let e = value("(def (f n) (repeat n (f n)))").err().unwrap();
    assert!(e.contains("f is called before its definition"), "{e}");
}

#[test]
fn imports() {
    crate::passes::mba_names();
    let dir = std::env::temp_dir().join(format!("eggy1-imports-{}", std::process::id()));
    std::fs::create_dir_all(dir.join("sub")).unwrap();
    std::fs::write(dir.join("a.pipe"), "(import \"sub/b.pipe\")\nimported_a = imported_b + 1\n").unwrap();
    std::fs::write(dir.join("sub/b.pipe"), "imported_b = 1\n").unwrap();
    std::fs::write(dir.join("sub/c.pipe"), "(import \"d.pipe\")\n").unwrap();
    std::fs::write(dir.join("sub/d.pipe"), "(import \"c.pipe\")\n").unwrap();
    let a = dir.join("a.pipe").display().to_string().replace('\\', "/");
    let p = passes(&format!("(import \"{a}\")\n(import \"{a}\")"));
    assert_eq!(p.program.len(), 3, "the prelude's time_limit, then a file imported once per program, its imports relative to it");
    let c = dir.join("sub/c.pipe").display().to_string().replace('\\', "/");
    let e = value(&format!("(import \"{c}\")")).err().unwrap();
    assert!(e.contains("import cycle: ") && e.contains("c.pipe -> ") && e.contains("d.pipe -> "), "{e}");
    std::fs::remove_dir_all(&dir).unwrap();
    let twice = passes("(import \"mba\")\n(import \"mba\")");
    assert_eq!(twice, crate::passes::DEFAULT.0.compiled, "the default library is read once");
}
