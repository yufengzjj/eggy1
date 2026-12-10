//! `tenonc build`: programs that only declare and call a Rust library knowing nothing of Tenon
//! (`tests/plain-lib`, declared by `tests/plain/plain.tn`) compiled into crates of their own
//! (`target/tenon-rust-build/NAME`, debug), built and run.

use std::path::PathBuf;
use std::process::Command;

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

/// `tests/plain/NAME.tn` built by `tenonc build` into `target/tenon-rust-build/NAME`: its
/// directory and executable.
fn build(name: &str) -> (PathBuf, PathBuf) {
    let root = root();
    let dir = root.join("../../target/tenon-rust-build").join(name);
    let target = root.join("../../target/tenon-rust-build/target");
    let out = Command::new(env!("CARGO_BIN_EXE_tenonc"))
        .args(["build", &format!("tests/plain/{name}.tn"), "--debug", "-o"])
        .arg(&dir)
        .current_dir(&root)
        .env("CARGO_TARGET_DIR", &target)
        .output()
        .unwrap();
    assert!(out.status.success(), "tenonc build failed:\n{}", String::from_utf8_lossy(&out.stderr));
    let exe = PathBuf::from(String::from_utf8_lossy(&out.stdout).trim());
    assert!(exe.ends_with(format!("debug/{name}{}", std::env::consts::EXE_SUFFIX)), "{}", exe.display());
    (dir, exe)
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
    let ran = Command::new(&exe).output().unwrap();
    assert!(!ran.status.success(), "the program ends with an error");
    let printed = String::from_utf8_lossy(&ran.stderr).replace("\r\n", "\n");
    let expect = "5 42\n1 0\n3 3\nhello, tenon QUIET\n[1, 2, 3, 4] 55\n4 none\n-7 2.5\n[2, 4, 6]\n\
        128 13330 8 -128 -7000\n-3 -3 none [-3, -1, 1]\n6.75 18446744073709551609 2 none\n\
        5 8\n<2 5> <1 5> none 1 0\n[<0 0>, <1 1>, <2 2>] [<0 0>, <1 1>, <2 2>]\nDot Line(4)\n7 <6 2> 6 [0, 1, 2]\n6 4 0\n\
        4 gz none txt none 3 of them\nin 131 plain [x, yy, z]\nx+yy+z yy none [A, B]\n\
        two none (ABC, 3) 12\n6 5\n123\n\
        error: plain.parse: invalid digit found in string\n";
    assert_eq!(printed, expect);
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "");
}


#[test]
fn a_value_held_in_an_rc_is_taken_only_at_its_last_use() {
    let (_, exe) = build("shared");
    let ran = Command::new(&exe).output().unwrap();
    assert!(!ran.status.success());
    let printed = String::from_utf8_lossy(&ran.stderr).replace("\r\n", "\n");
    assert_eq!(printed, "1 [0, 1, 2] [0, 1, 2]\nerror: plain.sum_x takes its argument, which the program still holds: a value of a type held in an Rc is taken only at its last use\n");
}
