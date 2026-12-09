//! Every program of `tenon-lang/tests/lang` and `tenon-lang/tests/bench` that passes the check,
//! compiled to Rust as one crate (a module per program, built once under
//! `target/tenon-rust-diff`, the toy host's code linked as `crate::toy`) and run there: what each
//! prints, its value as its `show` writes it, its error and the toy's memo hits are those the
//! closure compilation gives. A program that reads `fast_calls` runs on the closure compilation
//! alone: it counts the calls `Step::native` makes direct, which compiled code has none of.

#![forbid(unsafe_code)]

#[path = "../../tests/toy/mod.rs"]
mod toy;

use std::cell::RefCell;
use std::fmt::Write;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use tenon_lang::{Options, Program, execute};

const SEPARATOR: &str = "# ---";

/// The programs of a language file, without their `# expect` lines.
fn programs(text: &str) -> Vec<String> {
    let mut out = vec![String::new()];
    for l in text.lines() {
        match l.trim_end() == SEPARATOR {
            true => out.push(String::new()),
            false if l.starts_with("# expect ") => {}
            false => {
                let last = out.last_mut().unwrap();
                last.push_str(l);
                last.push('\n');
            }
        }
    }
    out
}

/// What a run gave: the lines printed, then the value or the error, then the memo hits.
fn outcome(printed: &[String], r: Result<Option<String>, tenon_lang::Error>, hits: u64) -> String {
    let mut s = String::new();
    for p in printed {
        writeln!(s, "print: {}", p.trim_end_matches('\n')).unwrap();
    }
    match r {
        Ok(Some(v)) => writeln!(s, "value: {v}").unwrap(),
        Ok(None) => {}
        Err(e) => writeln!(s, "error: {e}").unwrap(),
    }
    writeln!(s, "memo hits: {hits}").unwrap();
    s
}

struct Case {
    name: String,
    module: String,
    expected: String,
}

#[derive(Default)]
struct Found {
    cases: Vec<Case>,
    closure_only: Vec<String>,
    unsupported: Vec<String>,
    checked: usize,
    toy: usize,
}

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..")
}

/// The programs of the `.tn` files of `dir`.
fn cases(dir: &Path, found: &mut Found) {
    let mut paths: Vec<PathBuf> = std::fs::read_dir(dir).unwrap().flatten().map(|e| e.path()).filter(|p| p.extension().is_some_and(|x| x == "tn")).collect();
    paths.sort();
    for p in &paths {
        let text = std::fs::read_to_string(p).unwrap().replace("\r\n", "\n");
        let file = p.file_name().unwrap().to_string_lossy().to_string();
        for (i, src) in programs(&text).iter().enumerate() {
            let name = format!("{file} [{}]", i + 1);
            let mut prog = Program::new();
            let Ok((c, _)) = prog.read(src.clone()).and_then(|_| prog.finish()) else { continue };
            found.checked += 1;
            let printed = Rc::new(RefCell::new(Vec::new()));
            let sink = printed.clone();
            let options = Options { output: Some(Rc::new(move |s: &str| sink.borrow_mut().push(s.to_string()))), ..Options::default() };
            let r = execute(&c, &options).map(|ran| ran.written);
            let expected = outcome(&printed.borrow(), r, toy::memo_hits());
            if src.contains("fast_calls") {
                found.closure_only.push(name);
                continue;
            }
            let module = match tenon_rust::compile(&c) {
                Ok(m) => m,
                Err(e) => {
                    found.unsupported.push(format!("{name}: {}", e.message()));
                    continue;
                }
            };
            if module.contains("crate::toy::") {
                found.toy += 1;
            }
            found.cases.push(Case { name, module, expected });
        }
    }
}

fn crate_source(cases: &[Case], toy: &Path) -> String {
    let mut s = format!("#[path = {:?}]\nmod toy;\n\n", toy.display().to_string().replace('\\', "/"));
    for (k, c) in cases.iter().enumerate() {
        writeln!(s, "#[allow({})]\nmod m{k} {{\n{}\n}}\n", tenon_rust::ALLOW, c.module).unwrap();
    }
    s += "type Run = fn(&tenon_lang::Cx) -> Result<Option<String>, tenon_lang::Error>;\n\nconst RUNS: &[Run] = &[\n";
    for k in 0..cases.len() {
        writeln!(s, "    m{k}::run,").unwrap();
    }
    s += "];\n\n";
    s += r#"fn main() {
    use std::cell::RefCell;
    use std::rc::Rc;
    tenon_lang::install(vec![tenon_lang::std::library(), toy::library()]).unwrap_or_else(|e| panic!("{e}"));
    for (k, run) in RUNS.iter().enumerate() {
        let printed = Rc::new(RefCell::new(Vec::<String>::new()));
        let sink = printed.clone();
        let options = tenon_lang::Options { output: Some(Rc::new(move |s: &str| sink.borrow_mut().push(s.to_string()))), ..tenon_lang::Options::default() };
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| tenon_lang::rt::run(&options, *run)));
        println!("=== {k}");
        for p in printed.borrow().iter() {
            println!("print: {}", p.trim_end_matches('\n'));
        }
        match r {
            Ok(Ok(Some(v))) => println!("value: {v}"),
            Ok(Ok(None)) => {}
            Ok(Err(e)) => println!("error: {e}"),
            Err(_) => println!("panic"),
        }
        println!("memo hits: {}", toy::memo_hits());
    }
}
"#;
    s
}

#[test]
fn compiled_programs_give_what_the_closure_compilation_gives() {
    tenon_lang::install(vec![tenon_lang::std::library(), toy::library()]).unwrap_or_else(|e| panic!("{e}"));
    let root = root();
    let lang = root.join("tests/lang");
    std::env::set_current_dir(&lang).unwrap();
    let mut found = Found::default();
    let started = std::time::Instant::now();
    cases(&lang, &mut found);
    cases(&root.join("tests/bench"), &mut found);
    let generated = started.elapsed();
    let dir = root.join("../target/tenon-rust-diff");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    let manifest = format!(
        "[package]\nname = \"tenon-rust-diff\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\ntenon-lang = {{ path = {:?}, default-features = false }}\n\n[workspace]\n",
        root.display().to_string().replace('\\', "/")
    );
    std::fs::write(dir.join("Cargo.toml"), manifest).unwrap();
    std::fs::write(dir.join("src/main.rs"), crate_source(&found.cases, &root.join("tests/toy/mod.rs"))).unwrap();
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    let built = std::time::Instant::now();
    let out = std::process::Command::new(&cargo).args(["build", "--quiet"]).current_dir(&dir).env("CARGO_TARGET_DIR", dir.join("target")).output().unwrap();
    assert!(out.status.success(), "the generated crate does not build:\n{}", String::from_utf8_lossy(&out.stderr));
    let build = built.elapsed();
    let exe = dir.join("target/debug").join(if cfg!(windows) { "tenon-rust-diff.exe" } else { "tenon-rust-diff" });
    let ran = std::process::Command::new(&exe).current_dir(&lang).output().unwrap();
    let text = String::from_utf8_lossy(&ran.stdout).replace("\r\n", "\n");
    let all = &found.cases;
    let mut got: Vec<String> = vec![String::new(); all.len()];
    let mut at = None;
    for l in text.lines() {
        match l.strip_prefix("=== ") {
            Some(k) => at = k.parse::<usize>().ok(),
            None => {
                if let Some(k) = at {
                    got[k].push_str(l);
                    got[k].push('\n');
                }
            }
        }
    }
    let differ: Vec<String> = all.iter().zip(&got).filter(|(c, g)| c.expected != **g).map(|(c, g)| format!("{}:\n  closure:\n{}  compiled:\n{}", c.name, indent(&c.expected), indent(g))).collect();
    eprintln!(
        "{} programs checked, {} compiled and run ({} calling the toy host), {} closure-only, {} unsupported; generated in {:.1}s, built in {:.1}s",
        found.checked,
        all.len(),
        found.toy,
        found.closure_only.len(),
        found.unsupported.len(),
        generated.as_secs_f64(),
        build.as_secs_f64()
    );
    for c in &found.closure_only {
        eprintln!("closure-only (reads fast_calls): {c}");
    }
    for u in &found.unsupported {
        eprintln!("unsupported: {u}");
    }
    assert!(differ.is_empty() && found.unsupported.is_empty(), "{} of {} programs differ, {} unsupported:\n{}\n{}", differ.len(), all.len(), found.unsupported.len(), differ.join("\n"), found.unsupported.join("\n"));
}

fn indent(s: &str) -> String {
    s.lines().map(|l| format!("    {l}\n")).collect()
}
