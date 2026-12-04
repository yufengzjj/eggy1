//! Test runners shared by the language and its hosts: `.tn` files of programs with their
//! expectations (`lang_files`), and snapshots of command lines (`golden`).
//!
//! A language file holds programs separated by `# ---` lines, each read, checked and run in a
//! child process of the test, so that what `print` writes to stderr is captured; once by the
//! code compiled from it and once by the evaluator alone, which must give the same. What a
//! program gives is compared with the `# expect ...` lines that end it, and each
//! `# expect signature NAME: SIGNATURE` line with the signature the check gave the `def` or the
//! type of the global variable `NAME`. `UPDATE_GOLDEN=1` rewrites them, keeping the names of the
//! signature lines.
//!
//! A snapshot file `cases.txt` holds command lines (arguments only, `#` comments; `[full]`,
//! `[status]` and `[repl]` start a group). Each case's exit code, stdout and stderr are kept in
//! `out/NNN-slug.txt`; `[status]` cases keep only whether the run was cut; a `[repl]` case is a
//! file of lines fed to `repl` on stdin. Times, panic thread ids and `.exe` are masked.
//! `UPDATE_GOLDEN=1` rewrites them.

use crate::{Library, Obj, Options, Program, Ty, Value, execute, install};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::sync::Mutex;

const EXPECT: &str = "# expect ";
const SEPARATOR: &str = "# ---";
const SIGNATURE: &str = "signature ";
const OLD: &str = "--old";

/// The language files of a test: every `*.tn` in `dir`, run with the libraries `libs` gives
/// installed, a foreign value written by `show_obj`.
pub struct LangFiles {
    pub dir: PathBuf,
    pub libs: fn() -> Vec<Library>,
    pub show_obj: fn(&Obj) -> String,
}

/// The programs of a file, split at its `# ---` lines.
fn sections(text: &str) -> Vec<String> {
    let mut out = vec![String::new()];
    for l in text.lines() {
        match l.trim_end() == SEPARATOR {
            true => out.push(String::new()),
            false => {
                let last = out.last_mut().unwrap();
                last.push_str(l);
                last.push('\n');
            }
        }
    }
    out
}

/// Runs program `section` of the file `path`, without its `# expect` lines, and writes its
/// warnings, value and error to stdout, one per line, tagged `warning: `, `value: ` and `error: `.
fn run_child(files: &LangFiles, path: &Path, section: usize) {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {e}", path.display())).replace("\r\n", "\n");
    let parts = sections(&text);
    let (source, block) = split_block(&parts[section]);
    let tagged = |tag: &str, text: &str| text.lines().for_each(|l| println!("{tag}: {l}"));
    install((files.libs)()).unwrap_or_else(|e| panic!("{e}"));
    let mut program = Program::new();
    let read = program.read(source).and_then(|_| program.finish());
    for name in signature_names(&block) {
        let sig = read.as_ref().ok().and_then(|(c, _)| c.signature(name));
        println!("{SIGNATURE}{name}: {}", sig.as_deref().unwrap_or("(none)"));
    }
    let (compiled, warnings) = match read {
        Ok(r) => r,
        Err(e) => return tagged("error", e.message()),
    };
    warnings.iter().for_each(|w| tagged("warning", w));
    match execute(&compiled, &Options::default()) {
        Ok(ran) => {
            if let Some(v) = ran.value {
                tagged("value", &shown(files, &v, compiled.value_type().as_ref()));
            }
        }
        Err(e) => tagged("error", e.message()),
    }
}

/// The names of the `# expect signature NAME: ...` lines of `block`, in order.
fn signature_names(block: &str) -> Vec<&str> {
    block.lines().filter_map(|l| l.strip_prefix(EXPECT)?.strip_prefix(SIGNATURE)?.split_once(": ").map(|(n, _)| n)).collect()
}

/// A value of type `t` as the expectations write it: a value of `X?` as its value or `none`.
fn shown(files: &LangFiles, v: &Value, t: Option<&Ty>) -> String {
    match (v, t) {
        (Value::Sum(_, x), Some(t)) if let Some(e) = t.opt_of() => x.as_ref().map_or_else(|| "none".into(), |x| shown(files, x, Some(e))),
        (Value::Word(u64::MAX), _) => "inf".into(),
        (Value::Word(n), _) => n.to_string(),
        (Value::Str(t), _) => t.to_string(),
        (Value::Seq(g), t) => format!("[{}]", g.iter().map(|x| shown(files, x, t.and_then(Ty::elem))).collect::<Vec<_>>().join(", ")),
        (Value::Fn(_), _) => "function".into(),
        (Value::Obj(o), _) => (files.show_obj)(o),
        (Value::Tuple(vs), t) => {
            let ts = t.and_then(Ty::positions);
            format!("({})", vs.iter().enumerate().map(|(i, x)| shown(files, x, ts.and_then(|ts| ts.get(i)))).collect::<Vec<_>>().join(", "))
        }
        (Value::Sum(_, None), _) => v.tag_name().unwrap_or_default().to_string(),
        (Value::Sum(_, Some(x)), t) => {
            let name = v.tag_name().unwrap_or_default();
            let carried = match t {
                Some(Ty::Sum(s)) => s.tag(&name).flatten(),
                _ => None,
            };
            format!("({name} {})", shown(files, x, carried))
        }
        (Value::Nothing, _) => unreachable!("no value is a program's value"),
    }
}

/// The expectation block of program `section` of the file `path`, from a run of it in a child
/// process, by the evaluator alone where `old`.
fn expectations(path: &Path, section: usize, old: bool) -> String {
    let out = Command::new(std::env::current_exe().unwrap())
        .arg("--run-file")
        .arg(path)
        .arg(section.to_string())
        .args(old.then_some(OLD))
        .current_dir(path.parent().unwrap())
        .output()
        .unwrap_or_else(|e| panic!("cannot run the child: {e}"));
    let (stdout, stderr) = (String::from_utf8_lossy(&out.stdout).replace("\r\n", "\n"), String::from_utf8_lossy(&out.stderr).replace("\r\n", "\n"));
    let mut block = String::new();
    if !out.status.success() {
        block += &format!("{EXPECT}crash: exit {}\n", out.status.code().map_or("killed".into(), |c| c.to_string()));
    }
    for l in stderr.lines() {
        block += &format!("{EXPECT}stderr: {l}\n");
    }
    for l in stdout.lines() {
        block += &format!("{EXPECT}{l}\n");
    }
    block
}

/// The program `text` split into its source and its ending block of `# expect ` lines.
fn split_block(text: &str) -> (&str, String) {
    let lines: Vec<&str> = text.lines().collect();
    let mut start = lines.len();
    while start > 0 && (lines[start - 1].starts_with(EXPECT) || lines[start - 1].trim().is_empty()) {
        start -= 1;
    }
    let body_end: usize = lines[..start].iter().map(|l| l.len() + 1).sum::<usize>().min(text.len());
    let block: String = lines[start..].iter().filter(|l| l.starts_with(EXPECT)).map(|l| format!("{l}\n")).collect();
    (text[..body_end].trim_end(), block)
}

/// The thread count of `--test-threads=N` or `RUST_TEST_THREADS`, else 8.
fn threads(args: &[String]) -> usize {
    let from_args = args.iter().enumerate().find_map(|(i, a)| match a.strip_prefix("--test-threads") {
        Some(rest) if rest.starts_with('=') => rest[1..].parse().ok(),
        Some("") => args.get(i + 1).and_then(|n| n.parse().ok()),
        _ => None,
    });
    from_args.or_else(|| std::env::var("RUST_TEST_THREADS").ok().and_then(|n| n.parse().ok())).unwrap_or(8usize).max(1)
}

fn updating() -> bool {
    std::env::var("UPDATE_GOLDEN").is_ok_and(|v| !v.is_empty() && v != "0")
}

/// `f` of each of `0..n` on `threads` threads, in order.
fn run_all<T: Send>(n: usize, threads: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let next = Mutex::new(0usize);
    let results: Mutex<Vec<Option<T>>> = Mutex::new((0..n).map(|_| None).collect());
    std::thread::scope(|s| {
        for _ in 0..threads.min(n.max(1)) {
            s.spawn(|| {
                loop {
                    let i = {
                        let mut g = next.lock().unwrap();
                        *g += 1;
                        *g - 1
                    };
                    if i >= n {
                        break;
                    }
                    let r = f(i);
                    results.lock().unwrap()[i] = Some(r);
                }
            });
        }
    });
    results.into_inner().unwrap().into_iter().map(Option::unwrap).collect()
}

/// The `main` of a test without the libtest harness that runs the language files of `files`;
/// arguments not starting with `-` keep the files whose names contain one of them.
pub fn lang_files(files: &LangFiles) -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if let Some(i) = args.iter().position(|a| a == "--run-file") {
        crate::compile::set_old(args.iter().any(|a| a == OLD));
        run_child(files, Path::new(&args[i + 1]), args[i + 2].parse().unwrap());
        return ExitCode::SUCCESS;
    }
    let filters: Vec<&String> = args.iter().enumerate().filter(|(i, a)| !a.starts_with('-') && !(*i > 0 && args[i - 1] == "--test-threads")).map(|(_, a)| a).collect();
    let mut paths: Vec<PathBuf> = std::fs::read_dir(&files.dir)
        .unwrap_or_else(|e| panic!("{}: {e}", files.dir.display()))
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x == "tn"))
        .filter(|p| filters.is_empty() || filters.iter().any(|f| p.file_name().unwrap().to_string_lossy().contains(f.as_str())))
        .collect();
    paths.sort();
    let texts: Vec<String> = paths.iter().map(|p| std::fs::read_to_string(p).unwrap().replace("\r\n", "\n")).collect();
    let jobs: Vec<(usize, usize)> = texts.iter().enumerate().flat_map(|(f, t)| (0..sections(t).len()).map(move |s| (f, s))).collect();
    let update = updating();
    println!("\nrunning {} programs in {} language files", jobs.len(), paths.len());
    let mut results = run_all(jobs.len(), threads(&args), |i| {
        let (path, section) = (&paths[jobs[i].0], jobs[i].1);
        (expectations(path, section, false), expectations(path, section, true))
    })
    .into_iter();
    let (mut failed, mut count) = (Vec::new(), 0);
    for (path, text) in paths.iter().zip(&texts) {
        let name = path.file_name().unwrap().to_string_lossy().to_string();
        let parts = sections(text);
        let mut new = Vec::new();
        for (i, part) in parts.iter().enumerate() {
            count += 1;
            let (got, old) = results.next().unwrap();
            let (body, want) = split_block(part);
            let name = match parts.len() {
                1 => name.clone(),
                _ => format!("{name} [{}]", i + 1),
            };
            if got != old {
                println!("test {name} ... FAILED");
                failed.push(format!("{name}: the code and the evaluator differ:
  code:
{}  evaluator:
{}", indent(&got), indent(&old)));
            } else if update {
                new.push(if got.is_empty() { body.to_string() } else { format!("{body}\n\n{}", got.trim_end()) });
            } else if want == got {
                println!("test {name} ... ok");
            } else {
                println!("test {name} ... FAILED");
                failed.push(format!("{name}:\n  want:\n{}  got:\n{}", indent(&want), indent(&got)));
            }
        }
        if update {
            let new = format!("{}\n", new.join(&format!("\n\n{SEPARATOR}\n")));
            if &new != text {
                std::fs::write(path, new).unwrap();
            }
            println!("test {name} ... updated");
        }
    }
    if failed.is_empty() {
        println!("\ntest result: ok. {count} passed");
        ExitCode::SUCCESS
    } else {
        println!("\nfailures (UPDATE_GOLDEN=1 rewrites the # expect lines):\n");
        failed.iter().for_each(|f| println!("{f}"));
        println!("test result: FAILED. {} passed; {} failed", count - failed.len(), failed.len());
        ExitCode::FAILURE
    }
}

fn indent(block: &str) -> String {
    match block.is_empty() {
        true => "    (nothing)\n".into(),
        false => block.lines().map(|l| format!("    {l}\n")).collect(),
    }
}

/// The snapshots of a command: the cases in `dir/cases.txt`, run in `root` by `command` with
/// the case's arguments added, written as `name` in the snapshots; a `[status]` case was cut
/// when its output contains the text `cut`.
pub struct Golden {
    pub dir: PathBuf,
    pub root: PathBuf,
    pub name: &'static str,
    pub command: fn() -> Command,
    pub cut: Option<&'static str>,
}

#[derive(Clone, Copy, PartialEq)]
enum Group {
    Full,
    Status,
    /// The line names a file of lines, which `repl` reads from stdin.
    Repl,
}

struct Case {
    line: usize,
    text: String,
    args: Vec<String>,
    group: Group,
}

/// The words of a command line: spaces separate them, `"..."` and `'...'` quote, and `\"` and
/// `\\` are escapes inside double quotes.
fn split_args(line: &str) -> Result<Vec<String>, String> {
    let (mut out, mut word, mut in_word) = (Vec::new(), String::new(), false);
    let mut chars = line.chars();
    while let Some(c) = chars.next() {
        match c {
            ' ' | '\t' => {
                if in_word {
                    out.push(std::mem::take(&mut word));
                    in_word = false;
                }
            }
            '"' => {
                in_word = true;
                loop {
                    match chars.next() {
                        Some('"') => break,
                        Some('\\') => match chars.next() {
                            Some(e @ ('"' | '\\')) => word.push(e),
                            Some(e) => {
                                word.push('\\');
                                word.push(e);
                            }
                            None => return Err("line ends after \\".into()),
                        },
                        Some(e) => word.push(e),
                        None => return Err("unclosed \"".into()),
                    }
                }
            }
            '\'' => {
                in_word = true;
                loop {
                    match chars.next() {
                        Some('\'') => break,
                        Some(e) => word.push(e),
                        None => return Err("unclosed '".into()),
                    }
                }
            }
            c => {
                in_word = true;
                word.push(c);
            }
        }
    }
    if in_word {
        out.push(word);
    }
    Ok(out)
}

/// The cases of `cases.txt`; `[full]`, `[status]` and `[repl]` lines start a group, `[full]`
/// first.
fn read_cases(text: &str) -> Vec<Case> {
    let mut group = Group::Full;
    let mut cases = Vec::new();
    for (i, raw) in text.lines().enumerate() {
        let line = raw.trim();
        match line {
            "" => continue,
            "[full]" => group = Group::Full,
            "[status]" => group = Group::Status,
            "[repl]" => group = Group::Repl,
            l if l.starts_with('#') => continue,
            l => {
                let args = split_args(l).unwrap_or_else(|e| panic!("cases.txt line {}: {e}", i + 1));
                cases.push(Case { line: i + 1, text: l.to_string(), args, group });
            }
        }
    }
    cases
}

fn slug(case: &Case, index: usize) -> String {
    let mut s = String::new();
    for c in case.text.chars() {
        if c.is_ascii_alphanumeric() {
            s.push(c.to_ascii_lowercase());
        } else if !s.ends_with('-') && !s.is_empty() {
            s.push('-');
        }
        if s.len() >= 40 {
            break;
        }
    }
    format!("{:03}-{}", index + 1, s.trim_end_matches('-'))
}

/// `text` with every time in seconds or milliseconds (`0.0170s`, `12ms`, `3.5 ms`) written `<t>`.
fn mask_times(text: &str) -> String {
    let b = text.as_bytes();
    let mut out = String::with_capacity(text.len());
    let mut i = 0;
    while i < b.len() {
        let starts = b[i].is_ascii_digit() && (i == 0 || !(b[i - 1].is_ascii_alphanumeric() || b[i - 1] == b'_' || b[i - 1] == b'.'));
        if starts {
            let mut j = i;
            while j < b.len() && b[j].is_ascii_digit() {
                j += 1;
            }
            if j + 1 < b.len() && b[j] == b'.' && b[j + 1].is_ascii_digit() {
                j += 1;
                while j < b.len() && b[j].is_ascii_digit() {
                    j += 1;
                }
            }
            let mut k = j;
            if k < b.len() && b[k] == b' ' {
                k += 1;
            }
            let unit = if text[k..].starts_with("ms") {
                Some(k + 2)
            } else if text[k..].starts_with('s') && k == j {
                Some(k + 1)
            } else {
                None
            };
            if let Some(end) = unit.filter(|&e| e == b.len() || !(b[e].is_ascii_alphanumeric() || b[e] == b'_')) {
                out.push_str("<t>");
                out.push_str(&text[j..end]);
                i = end;
                continue;
            }
            out.push_str(&text[i..j]);
            i = j;
            continue;
        }
        let len = text[i..].chars().next().map_or(1, char::len_utf8);
        out.push_str(&text[i..i + len]);
        i += len;
    }
    out
}

/// `text` with line ends, the command's name, times and panic headers (`thread 'main' (ID)
/// panicked at src\x.rs`) the same on every run and platform.
fn normalize(text: &[u8], name: &str) -> String {
    let s = String::from_utf8_lossy(text).replace("\r\n", "\n").replace(&format!("{name}.exe"), name);
    let lines: Vec<String> = s
        .split('\n')
        .map(|l| match (l.strip_prefix("thread '"), l.find(" panicked at ")) {
            (Some(rest), Some(at)) => {
                let thread = rest.split('\'').next().unwrap_or("");
                format!("thread '{thread}' panicked at {}", l[at + 13..].replace('\\', "/"))
            }
            _ => l.to_string(),
        })
        .collect();
    mask_times(&lines.join("\n"))
}

fn quote(arg: &str) -> String {
    if !arg.is_empty() && arg.chars().all(|c| c.is_ascii_alphanumeric() || "-_=./,+:".contains(c)) {
        arg.to_string()
    } else {
        format!("\"{}\"", arg.replace('\\', "\\\\").replace('"', "\\\""))
    }
}

fn snapshot(g: &Golden, case: &Case) -> String {
    let mut c = (g.command)();
    c.current_dir(&g.root);
    let command: Vec<String> = match case.group {
        Group::Repl => {
            let file = case.args.join(" ");
            let input = std::fs::File::open(g.root.join(&file)).unwrap_or_else(|e| panic!("{file}: {e}"));
            c.arg("repl").stdin(input);
            vec!["repl".into(), "<".into(), quote(&file)]
        }
        _ => {
            c.args(&case.args);
            case.args.iter().map(|a| quote(a)).collect()
        }
    };
    let out = c.output().unwrap_or_else(|e| panic!("cannot run {}: {e}", g.name));
    let code = out.status.code().map_or("killed".to_string(), |c| c.to_string());
    let mut s = format!("==== command\n{} {}\n==== exit\n{code}\n", g.name, command.join(" "));
    let (stdout, stderr) = (normalize(&out.stdout, g.name), normalize(&out.stderr, g.name));
    match case.group {
        Group::Full | Group::Repl => {
            s += &format!("==== stdout\n{stdout}");
            if !stdout.is_empty() && !stdout.ends_with('\n') {
                s.push('\n');
            }
            s += &format!("==== stderr\n{stderr}");
            if !stderr.is_empty() && !stderr.ends_with('\n') {
                s.push('\n');
            }
        }
        Group::Status => {
            let cut = g.cut.is_some_and(|c| stderr.contains(c) || stdout.contains(c));
            s += &format!("==== status\n{}\n", if cut { "cut" } else { "not cut" });
        }
    }
    s
}

/// The first differing lines of `want` and `got`, at most a few.
fn short_diff(want: &str, got: &str) -> String {
    let (w, g): (Vec<&str>, Vec<&str>) = (want.lines().collect(), got.lines().collect());
    let mut out = String::new();
    let mut shown = 0;
    for i in 0..w.len().max(g.len()) {
        let (a, b) = (w.get(i), g.get(i));
        if a != b {
            out += &format!("    line {}:\n      want: {}\n      got:  {}\n", i + 1, a.unwrap_or(&"<none>"), b.unwrap_or(&"<none>"));
            shown += 1;
            if shown == 4 {
                out += "    ...\n";
                break;
            }
        }
    }
    out
}

/// Runs the cases of `g` and compares them with their snapshots, or rewrites the snapshots
/// under `UPDATE_GOLDEN=1`; the number of cases, or the differences.
pub fn golden(g: &Golden) -> Result<usize, String> {
    let cases = read_cases(&std::fs::read_to_string(g.dir.join("cases.txt")).unwrap_or_else(|e| panic!("{}/cases.txt: {e}", g.dir.display())));
    let out_dir = g.dir.join("out");
    let names: Vec<String> = cases.iter().enumerate().map(|(i, c)| slug(c, i)).collect();
    let got = run_all(cases.len(), threads(&std::env::args().collect::<Vec<_>>()), |i| snapshot(g, &cases[i]));
    if updating() {
        std::fs::create_dir_all(&out_dir).unwrap();
        let keep: std::collections::HashSet<String> = names.iter().map(|n| format!("{n}.txt")).collect();
        for e in std::fs::read_dir(&out_dir).unwrap().flatten() {
            let name = e.file_name().to_string_lossy().to_string();
            if name.ends_with(".txt") && !keep.contains(&name) {
                std::fs::remove_file(e.path()).unwrap();
            }
        }
        for (name, s) in names.iter().zip(&got) {
            let path = out_dir.join(format!("{name}.txt"));
            if std::fs::read_to_string(&path).ok().as_deref() != Some(s.as_str()) {
                std::fs::write(&path, s).unwrap();
            }
        }
        return Ok(cases.len());
    }
    let mut failures = String::new();
    let mut count = 0;
    for ((case, name), s) in cases.iter().zip(&names).zip(&got) {
        let path: &Path = &out_dir.join(format!("{name}.txt"));
        match std::fs::read_to_string(path).map(|w| w.replace("\r\n", "\n")) {
            Ok(w) if w == *s => {}
            Ok(w) => {
                count += 1;
                failures += &format!("  {name} (cases.txt line {}): {}\n{}", case.line, case.text, short_diff(&w, s));
            }
            Err(_) => {
                count += 1;
                failures += &format!("  {name} (cases.txt line {}): no snapshot {}\n", case.line, path.display());
            }
        }
    }
    match count {
        0 => Ok(cases.len()),
        _ => Err(format!("{count} of {} golden cases differ (UPDATE_GOLDEN=1 rewrites them):\n{failures}", cases.len())),
    }
}

#[test]
fn masking() {
    assert_eq!(mask_times("  pass/x   2     0.0170s\n"), "  pass/x   2     <t>s\n");
    assert_eq!(mask_times("took 12ms, 3.5 ms; size 12 u8 x2s 1.5"), "took <t>ms, <t> ms; size 12 u8 x2s 1.5");
    assert_eq!(split_args(r#"-n u8 "a \"b\" c" 'd e'"#).unwrap(), ["-n", "u8", "a \"b\" c", "d e"]);
}
