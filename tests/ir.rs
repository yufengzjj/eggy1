//! The IR of mba's programs, read with mba registered by its sources alone
//! (`Library::declared`): each program of `tests/lang/` the check passes, the default program
//! with `mba.simplify` and all it calls, the Rust path of each `extern` of mba, and a snapshot
//! of a small program on mba (`tests/ir/laps.txt`, its own part; `UPDATE_GOLDEN=1` writes it).

use std::path::PathBuf;
use tenon_lang::{Library, Program, ir};

const SEPARATOR: &str = "# ---";

fn install() {
    let mut l = Library::declared("mba");
    l.source("term", include_str!("../src/term.tn"), "the host's element type");
    l.source("mba", include_str!("../src/mba.tn"), "the library of the simplification");
    l.opens("term");
    tenon_lang::install(vec![tenon_lang::std::library(), l]).unwrap_or_else(|e| panic!("{e}"));
}

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn read(src: &'static str) -> tenon_lang::Compiled {
    let mut prog = Program::new();
    prog.read(src).unwrap_or_else(|e| panic!("{e}"));
    prog.finish().unwrap_or_else(|e| panic!("{e}")).0
}

#[test]
fn every_checked_program_lowers() {
    install();
    let dir = root().join("tests/lang");
    std::env::set_current_dir(&dir).unwrap();
    let mut paths: Vec<PathBuf> = std::fs::read_dir(&dir).unwrap().flatten().map(|e| e.path()).filter(|p| p.extension().is_some_and(|x| x == "tn")).collect();
    paths.sort();
    let (mut count, mut failed) = (0, Vec::new());
    for p in &paths {
        let text = std::fs::read_to_string(p).unwrap().replace("\r\n", "\n");
        let mut programs = vec![String::new()];
        for l in text.lines() {
            match l.trim_end() == SEPARATOR {
                true => programs.push(String::new()),
                false if l.starts_with("# expect ") => {}
                false => {
                    let last = programs.last_mut().unwrap();
                    last.push_str(l);
                    last.push('\n');
                }
            }
        }
        for (i, src) in programs.into_iter().enumerate() {
            let mut prog = Program::new();
            let Ok((c, _)) = prog.read(src).and_then(|_| prog.finish()) else { continue };
            count += 1;
            if let Err(e) = ir::compile(&c) {
                failed.push(format!("{} [{}]: {e}", p.file_name().unwrap().to_string_lossy(), i + 1));
            }
        }
    }
    assert!(failed.is_empty(), "{} of {count} programs not lowered:\n{}", failed.len(), failed.join("\n"));
}

#[test]
fn the_default_program_lowers() {
    install();
    let c = read("(import \"mba\")");
    let p = ir::compile_with(&c, &["mba.simplify"]).unwrap_or_else(|e| panic!("{e}"));
    assert!(p.fns.len() > 10, "{} functions", p.fns.len());
}

#[test]
fn every_extern_of_mba_has_its_rust_path() {
    install();
    let mine: Vec<_> = tenon_lang::installed().builtins().iter().filter(|b| b.module == "mba" || b.module == "term").collect();
    assert!(mine.len() > 50, "{} externs", mine.len());
    for b in mine {
        let host = ir::callee(b).host.clone().unwrap_or_else(|| panic!("{}.{} has no Rust path", b.module, b.name));
        assert!(host.path.starts_with("eggy1::"), "{}.{}: {}", b.module, b.name, host.path);
        assert!(host.sig.is_none(), "{}.{}: declared without code, so its parameters are unknown", b.module, b.name);
    }
}

/// A program on mba of its own def, which calls itself in tail position passing its function
/// parameter on, and a short top level: the IR of the program's own part.
const FRAGMENT: &str = "(import \"mba\")
(def (laps n:num p:[term]->[term] g:[term]) g |> p |> (if (n > 1) (laps (n - 1) p) id all_of))
(parse \"u8\" \"x + 0\") |> all_of |> (laps 2 (union id id))
";

#[test]
fn snapshot_of_a_fragment() {
    install();
    let c = read(FRAGMENT);
    let poly = ir::lower(&c).unwrap_or_else(|e| panic!("{e}"));
    let owned = ir::compile(&c).unwrap_or_else(|e| panic!("{e}"));
    let got = format!("{}\n{}", ir::dump_with(&poly, Some("program")), ir::dump_with(&owned, Some("program")));
    let path = root().join("tests/ir/laps.txt");
    if std::env::var("UPDATE_GOLDEN").is_ok_and(|v| !v.is_empty() && v != "0") {
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(&path, &got).unwrap();
        return;
    }
    let want = std::fs::read_to_string(&path).map(|w| w.replace("\r\n", "\n")).unwrap_or_default();
    assert!(want == got, "the IR snapshot {} differs (UPDATE_GOLDEN=1 rewrites it)", path.display());
}
