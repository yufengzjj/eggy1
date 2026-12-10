//! `tenonc build`: programs that only declare and call a Rust library knowing nothing of Tenon
//! (`tests/plain-lib`, declared by `tests/plain/plain.tn`) compiled into crates of their own
//! (`target/tenon-rust-build/NAME`, debug), built and run; `tenonc tenon`: the same programs run
//! in process by the `tenon` it builds with the library registered, named `tenon` or by `--name`.

use std::path::PathBuf;
use std::process::Command;

/// What `tests/plain/prog.tn` writes to stderr.
const PROG: &str = "5 42\n1 0\n3 3\nhello, tenon QUIET\n[1, 2, 3, 4] 55\n4 none\n-7 2.5\n[2, 4, 6]\n\
    128 13330 8 -128 -7000\n-3 -3 none [-3, -1, 1]\n6.75 18446744073709551609 2 none\n\
    5 8\n<2 5> <1 5> none 1 0\n[<0 0>, <1 1>, <2 2>] [<0 0>, <1 1>, <2 2>]\nDot Line(4)\n7 <6 2> 6 [0, 1, 2]\n6 4 0\n\
    4 gz none txt none 3 of them\nin 131 plain [x, yy, z]\nx+yy+z yy none [A, B]\n\
    two none (ABC, 3) 12\n6 5\n123\n\
    error: plain.parse: invalid digit found in string\n";

/// What `tests/plain/shared.tn` writes to stderr.
const SHARED: &str = "1 [0, 1, 2] [0, 1, 2]\nerror: plain.sum_x takes its argument, which the program still holds: a value of a type held in an Rc is taken only at its last use\n";

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

/// `tenonc COMMAND FILE ARGS --debug -o target/tenon-rust-build/DIR`: the directory and the
/// executable it gives, named `NAME`.
fn tenonc(command: &str, file: &str, args: &[&str], dir: &str, name: &str) -> (PathBuf, PathBuf) {
    let root = root();
    let dir = root.join("../../target/tenon-rust-build").join(dir);
    let target = root.join("../../target/tenon-rust-build/target");
    let out = Command::new(env!("CARGO_BIN_EXE_tenonc"))
        .args([command, file])
        .args(args)
        .args(["--debug", "-o"])
        .arg(&dir)
        .current_dir(&root)
        .env("CARGO_TARGET_DIR", &target)
        .output()
        .unwrap();
    assert!(out.status.success(), "tenonc {command} failed:\n{}", String::from_utf8_lossy(&out.stderr));
    let exe = PathBuf::from(String::from_utf8_lossy(&out.stdout).trim());
    assert!(exe.ends_with(format!("debug/{name}{}", std::env::consts::EXE_SUFFIX)), "{}", exe.display());
    (dir, exe)
}

/// `tests/plain/NAME.tn` built by `tenonc build`.
fn build(name: &str) -> (PathBuf, PathBuf) {
    tenonc("build", &format!("tests/plain/{name}.tn"), &[], name, name)
}

/// The stderr of `exe ARGS`, which fails.
fn failing(exe: &PathBuf, args: &[&str]) -> String {
    let ran = Command::new(exe).args(args).current_dir(root()).output().unwrap();
    assert!(!ran.status.success(), "the program ends with an error");
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "");
    String::from_utf8_lossy(&ran.stderr).replace("\r\n", "\n")
}

#[test]
fn a_program_calls_a_plain_rust_library_it_declares() {
    let root = root();
    let (dir, exe) = build("prog");
    let manifest = std::fs::read_to_string(dir.join("Cargo.toml")).unwrap();
    let lib = std::fs::canonicalize(root.join("tests/plain-lib")).unwrap();
    let lib = lib.to_string_lossy();
    let lib = lib.strip_prefix(r"\\?\").unwrap_or(&lib).replace('\\', "\\\\");
    assert!(manifest.contains(&format!("\"plain-lib\" = {{ path = \"{lib}\" }}")), "{manifest}");
    assert_eq!(failing(&exe, &[]), PROG);
}

#[test]
fn a_value_held_in_an_rc_is_taken_only_at_its_last_use() {
    let (_, exe) = build("shared");
    assert_eq!(failing(&exe, &[]), SHARED);
}

#[test]
fn tenon_with_the_library_runs_the_programs_in_process() {
    let (_, exe) = tenonc("tenon", "tests/plain/plain.tn", &[], "tenon", "tenon");
    assert_eq!(failing(&exe, &["tests/plain/prog.tn"]), PROG);
    assert_eq!(failing(&exe, &["tests/plain/shared.tn"]), SHARED);
    let (_, named) = tenonc("tenon", "tests/plain/plain.tn", &["--name", "tenon-plain"], "tenon-plain", "tenon-plain");
    assert_eq!(failing(&named, &["tests/plain/shared.tn"]), SHARED);
}

/// The `error:` lines `tenonc COMMAND FILE` writes, which fails, but the last, which counts them;
/// the crate is named `dir`, where the command takes a name.
fn tenonc_errors(command: &str, file: &str, dir: &str) -> Vec<String> {
    let root = root();
    let out = Command::new(env!("CARGO_BIN_EXE_tenonc"))
        .args([command, file, "--debug", "-o"])
        .arg(root.join("../../target/tenon-rust-build").join(dir))
        // A crate of a name of its own: two crates of one name in one target directory can take
        // each other's build as fresh.
        .args(if command == "build" { vec![] } else { vec!["--name", dir] })
        .current_dir(&root)
        .env("CARGO_TARGET_DIR", root.join("../../target/tenon-rust-build/target"))
        .output()
        .unwrap();
    assert!(!out.status.success(), "tenonc {command} {file} fails");
    let err = String::from_utf8_lossy(&out.stderr);
    let mut errors: Vec<String> = err.lines().filter(|l| l.starts_with("error")).map(String::from).collect();
    let last = errors.pop().unwrap_or_default();
    assert!(last.starts_with("error: cargo build of ") && last.ends_with(&format!("{dir} failed: {} errors", errors.len())), "{last}");
    errors
}

#[test]
fn a_rust_function_that_does_not_fit_its_declaration_is_named() {
    let unfit = "the Rust function plain_lib::unfit";
    assert_eq!(
        tenonc_errors("build", "tests/plain/unfit_prog.tn", "unfit_prog"),
        [
            format!("error: unfit.missing: {unfit}::missing does not fit the declaration (missing a:num) num: there is no such Rust function (cannot find value `missing` in module `plain_lib::unfit`)"),
            format!("error: unfit.bump: {unfit}::bump does not fit the declaration (bump x:num) num: its parameter for x:num is `&mut u64`; `&mut` parameters are not supported"),
            format!("error: unfit.below: {unfit}::below does not fit the declaration (below n:num) [num]: it gives `impl Iterator<Item = u64>`; iterators are not supported"),
            format!("error: unfit.shown: {unfit}::shown does not fit the declaration (shown x:text) text: its parameter for x:text is `&dyn std::fmt::Display`; trait objects are not supported"),
            format!("error: unfit.len: {unfit}::len does not fit the declaration (len s:num) num: its parameter for s:num is `&str`, which the value is not passed as (tenonc.md 3.1)"),
            format!("error: unfit.pairs: {unfit}::pairs does not fit the declaration (pairs) [(text, num)]: it gives `Vec<(String, usize)>`, which is not taken as [(text, num)] (tenonc.md 3.2)"),
            format!("error: unfit.single: {unfit}::one does not fit the declaration (single a:num b:num) num: the number of its parameters is not the declaration's 2 (expected a tuple with 1 element, found one with 2 elements)"),
            format!("error: unfit.apply: {unfit}::apply does not fit the declaration (apply f:num->num x:num) num: its parameter for f:num->num is a Rust closure (`impl Fn`); callbacks are not supported"),
        ]
    );
    assert_eq!(
        tenonc_errors("tenon", "tests/plain/unfit_generic.tn", "unfit_generic"),
        [
            format!("error: unfit_generic.bump: {unfit}::bump does not fit the declaration (bump x:num) num: its parameter for x:num is `&mut u64`; `&mut` parameters are not supported"),
            format!("error: unfit_generic.chars: {unfit}::chars does not fit the declaration (chars s:text) num: it is generic: write its type arguments on the path (`@rust PATH::<T>`); `impl Trait` parameters are not supported"),
        ]
    );
}
