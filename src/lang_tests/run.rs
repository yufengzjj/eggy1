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
    crate::lang_tests::mba_names();
    let at = |n: &str| crate::lang::vars::position(&format!("mba.{n}")).unwrap();
    let r = execute_then(&passes("(import \"mba\")\nmba.trace = 0\nmba.num_type = \"u16\""), &Options { globals: &[("num_type", "\"u8\""), ("restarts", "5")], ..Options::default() }, || (crate::lang::vars::value(at("num_type")), get(at("restarts")))).unwrap().1;
    assert!(matches!(&r, (crate::lang::Value::Str(t), INF) if &**t == "u16"),"the caller's globals come first; the program's definitions replace them");
}

#[test]
fn a_call_before_its_definition_reads_its_arguments_as_written() {
    crate::lang_tests::mba_names();
    assert!(value("(import \"mba\")\n(def (f n g) g | (repeat n (f n)))").is_ok());
}

#[test]
fn imports() {
    crate::lang_tests::mba_names();
    let dir = std::env::temp_dir().join(format!("eggy1-imports-{}", std::process::id()));
    std::fs::create_dir_all(dir.join("sub")).unwrap();
    std::fs::write(dir.join("a.pipe"), "(import \"sub/b.pipe\")\nimported_a = imported_b + 1\n").unwrap();
    std::fs::write(dir.join("sub/b.pipe"), "imported_b = 1\n").unwrap();
    std::fs::write(dir.join("sub/c.pipe"), "(import \"d.pipe\")\n").unwrap();
    std::fs::write(dir.join("sub/d.pipe"), "(import \"c.pipe\")\n").unwrap();
    let a = dir.join("a.pipe").display().to_string().replace('\\', "/");
    let p = passes(&format!("(import \"{a}\")\n(import \"{a}\")"));
    assert_eq!(p.program.len(), 2, "a file imported once per program, its imports relative to it");
    let c = dir.join("sub/c.pipe").display().to_string().replace('\\', "/");
    let e = value(&format!("(import \"{c}\")")).err().unwrap().to_string();
    assert!(e.contains("import cycle: ") && e.contains("c.pipe -> ") && e.contains("d.pipe -> "), "{e}");
    std::fs::remove_dir_all(&dir).unwrap();
    let twice = passes("(import \"mba\")\n(import \"mba\")");
    assert_eq!(twice, crate::passes::DEFAULT.compiled, "the default library is read once");
}

#[test]
fn the_run_sets_the_recursion_limit() {
    crate::install();
    let p = passes("(def (down n:num) (if n (down (n - 1)) 0 n))\n(down 50)");
    let deep = |max_depth| execute(&p, &Options { max_depth, ..Options::default() }).map(|r| r.written);
    assert_eq!(deep(DEFAULT_MAX_DEPTH), Ok(Some("0".into())));
    let deeper = deep(20).err();
    let msg = "recursion deeper than 20 calls in down, the run's limit";
    assert_eq!(deeper.as_ref().map(|e| e.message()), Some(msg));
}
