use crate::interp::run::*;
use crate::parse::source::Program;
use crate::Compiled;

fn passes(source: &str) -> Compiled {
    let mut p = Program::new();
    p.read(source.to_string()).unwrap();
    p.finish().unwrap().0
}

#[test]
fn imports() {
    super::install();
    let dir = std::env::temp_dir().join(format!("tenon-imports-{}", std::process::id()));
    std::fs::create_dir_all(dir.join("sub")).unwrap();
    std::fs::write(dir.join("a.tn"), "(import \"sub/b.tn\")\nimported_a = imported_b + 1\n").unwrap();
    std::fs::write(dir.join("sub/b.tn"), "imported_b = 1\n").unwrap();
    std::fs::write(dir.join("sub/c.tn"), "(import \"d.tn\")\n").unwrap();
    std::fs::write(dir.join("sub/d.tn"), "(import \"c.tn\")\n").unwrap();
    let a = dir.join("a.tn").display().to_string().replace('\\', "/");
    let p = passes(&format!("(import \"{a}\")\n(import \"{a}\")"));
    assert_eq!(p.program.len(), 2, "a file imported once per program, its imports relative to it");
    let c = dir.join("sub/c.tn").display().to_string().replace('\\', "/");
    let e = value(&format!("(import \"{c}\")")).err().unwrap().to_string();
    assert!(e.contains("import cycle: ") && e.contains("c.tn -> ") && e.contains("d.tn -> "), "{e}");
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn the_run_sets_the_recursion_limit() {
    super::install();
    let p = passes("(def (down n:num) (if n ((down (n - 1)) + 1) 0 n))\n(down 50)");
    let deep = |max_depth| execute(&p, &Options { max_depth, ..Options::default() }).map(|r| r.written);
    assert_eq!(deep(DEFAULT_MAX_DEPTH), Ok(Some("50".into())));
    let deeper = deep(20).err();
    let msg = "recursion deeper than 20 calls in down, the run's limit";
    assert_eq!(deeper.as_ref().map(|e| e.message()), Some(msg));
}
