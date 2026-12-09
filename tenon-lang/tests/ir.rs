//! The IR (`tenon_lang::ir`): every program of the language files that passes the check is
//! lowered, made monomorphic and given ownership, `lint` passing after each pass, and its
//! instances made one at a time are those made whole; and the IR of
//! the benchmark programs and of `tests/ir/methods.tn`, kept as snapshots in `tests/ir/`
//! (`UPDATE_GOLDEN=1` writes them).

#![forbid(unsafe_code)]

mod toy;

use std::path::{Path, PathBuf};
use tenon_lang::{Program, ir};

const SEPARATOR: &str = "# ---";

fn install() {
    tenon_lang::install(vec![tenon_lang::std::library(), toy::library()]).unwrap_or_else(|e| panic!("{e}"));
}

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

fn dir(d: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(d)
}

/// `check` on each program of the `.tn` files of `dir` the check passes, given how many failed
/// so far: how many there are, and the name of each that failed with what `check` gave.
fn each_checked(dir: &Path, check: impl Fn(&tenon_lang::Compiled, &str, usize) -> Option<String>) -> (usize, Vec<(String, String)>) {
    let mut paths: Vec<PathBuf> = std::fs::read_dir(dir).unwrap().flatten().map(|e| e.path()).filter(|p| p.extension().is_some_and(|x| x == "tn")).collect();
    paths.sort();
    let (mut count, mut failed) = (0, Vec::new());
    for p in &paths {
        let text = std::fs::read_to_string(p).unwrap().replace("\r\n", "\n");
        for (i, src) in programs(&text).iter().enumerate() {
            let mut prog = Program::new();
            let Ok((c, _)) = prog.read(src.clone()).and_then(|_| prog.finish()) else { continue };
            count += 1;
            if let Some(e) = check(&c, src, failed.len()) {
                failed.push((format!("{} [{}]", p.file_name().unwrap().to_string_lossy(), i + 1), e));
            }
        }
    }
    (count, failed)
}

/// Each program of the `.tn` files of `dir` the check passes: its name and what lowering it gave.
fn lowered(dir: &Path) -> (usize, Vec<(String, String)>) {
    each_checked(dir, |c, src, failed| {
        let e = ir::compile(c).err()?;
        let dump = match (failed < 8, ir::lower(c)) {
            (true, Ok(l)) => format!("\n{src}\n{}", ir::dump(&l)),
            _ => String::new(),
        };
        Some(format!("{e}{dump}"))
    })
}

/// Each program of the `.tn` files of `dir` the check passes whose instances made one at a time
/// differ from those made whole: its name and the two.
fn made_lazily(dir: &Path) -> (usize, Vec<(String, String)>) {
    each_checked(dir, |c, _, _| {
        let whole = ir::lower(c).and_then(|p| ir::mono(&p)).map(|p| ir::dump(&p));
        let lazy = ir::mono_lazily(c).and_then(|p| ir::lint(&p).map(|()| ir::dump(&p)));
        match (whole, lazy) {
            (Ok(w), Ok(l)) if w == l => None,
            (Err(w), Err(l)) if w.message() == l.message() => None,
            (w, l) => Some(format!("whole:\n{}\none at a time:\n{}", w.unwrap_or_else(|e| e.to_string()), l.unwrap_or_else(|e| e.to_string()))),
        }
    })
}

#[test]
fn every_checked_program_lowers() {
    install();
    let lang = dir("tests/lang");
    std::env::set_current_dir(&lang).unwrap();
    let (n, mut failed) = lowered(&lang);
    let (m, more) = lowered(&dir("tests/bench"));
    failed.extend(more);
    let report: Vec<String> = failed.iter().map(|(p, e)| format!("{p}: {e}")).collect();
    assert!(failed.is_empty(), "{} of {} programs not lowered:\n{}", failed.len(), n + m, report.join("\n"));
}

#[test]
fn instances_made_one_at_a_time_are_those_made_whole() {
    install();
    let lang = dir("tests/lang");
    std::env::set_current_dir(&lang).unwrap();
    let (n, mut failed) = made_lazily(&lang);
    let (m, more) = made_lazily(&dir("tests/bench"));
    failed.extend(more);
    let report: Vec<String> = failed.iter().take(4).map(|(p, e)| format!("{p}: {e}")).collect();
    assert!(failed.is_empty(), "{} of {} programs differ:\n{}", failed.len(), n + m, report.join("\n"));
}

#[test]
fn snapshots_of_the_benchmark_programs() {
    install();
    let update = std::env::var("UPDATE_GOLDEN").is_ok_and(|v| !v.is_empty() && v != "0");
    let mut differ = Vec::new();
    for (name, d) in [("fib", "tests/bench"), ("junc", "tests/bench"), ("tree", "tests/bench"), ("tuples", "tests/bench"), ("traits", "tests/bench"), ("methods", "tests/ir")] {
        let src = std::fs::read_to_string(dir(d).join(format!("{name}.tn"))).unwrap().replace("\r\n", "\n");
        let mut prog = Program::new();
        prog.read(src).unwrap_or_else(|e| panic!("{name}: {e}"));
        let (c, _) = prog.finish().unwrap_or_else(|e| panic!("{name}: {e}"));
        let poly = ir::lower(&c).unwrap_or_else(|e| panic!("{name}: {e}"));
        let owned = ir::compile(&c).unwrap_or_else(|e| panic!("{name}: {e}"));
        let got = format!("{}\n{}", ir::dump(&poly), ir::dump(&owned));
        let path = dir("tests/ir").join(format!("{name}.txt"));
        match update {
            true => {
                std::fs::create_dir_all(path.parent().unwrap()).unwrap();
                std::fs::write(&path, &got).unwrap();
            }
            false if std::fs::read_to_string(&path).map(|w| w.replace("\r\n", "\n")).ok().as_deref() != Some(&got) => differ.push(name),
            false => {}
        }
    }
    assert!(differ.is_empty(), "IR snapshots differ (UPDATE_GOLDEN=1 rewrites them): {differ:?}");
}
