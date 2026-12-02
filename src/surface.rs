//! The crate outside `src/lang/` uses the language only through the names `src/lang/mod.rs`
//! re-exports with `pub use`.

use std::path::{Path, PathBuf};

/// The names `pub use` lines of `text` re-export, `as` names counted.
fn surface(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut rest = text;
    while let Some(at) = rest.find("pub use ") {
        let item = &rest[at + "pub use ".len()..];
        let end = item.find(';').expect("a pub use ends with ;");
        let path = &item[..end];
        let names = match path.find('{') {
            Some(open) => path[open + 1..path.rfind('}').unwrap()].split(',').collect(),
            None => vec![path.rsplit("::").next().unwrap()],
        };
        for n in names.into_iter().map(str::trim).filter(|n| !n.is_empty()) {
            out.push(n.rsplit(" as ").next().unwrap().trim().to_string());
        }
        rest = &item[end..];
    }
    out
}

/// The Rust files under `dir`, but those under `skip`.
fn sources(dir: &Path, skip: &[PathBuf], out: &mut Vec<PathBuf>) {
    for e in std::fs::read_dir(dir).unwrap().map(Result::unwrap) {
        let p = e.path();
        if skip.contains(&p) {
            continue;
        }
        if p.is_dir() {
            sources(&p, skip, out);
        } else if p.extension().is_some_and(|x| x == "rs") {
            out.push(p);
        }
    }
}

/// `text` without its `//` comments.
fn code(text: &str) -> String {
    text.lines().map(|l| l.find("//").map_or(l, |c| &l[..c])).collect::<Vec<_>>().join("\n")
}

/// The names written right after `lang::` in `code`, each with whether `::` follows it: one
/// name, or each first name of a `{...}` group.
fn used(code: &str) -> Vec<(String, bool)> {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let mut out = Vec::new();
    for (at, _) in code.match_indices("lang::") {
        if code[..at].ends_with(word) {
            continue;
        }
        let rest = &code[at + "lang::".len()..];
        let paths: Vec<&str> = match rest.strip_prefix('{') {
            Some(group) => group[..group.find('}').unwrap()].split(',').collect(),
            None => vec![rest],
        };
        for p in paths.into_iter().map(str::trim_start) {
            let name: String = p.chars().take_while(|c| word(*c)).collect();
            if !name.is_empty() && name != "self" {
                out.push((name.clone(), p[name.len()..].starts_with("::")));
            }
        }
    }
    out
}

#[test]
fn only_the_public_surface_is_used_outside_lang() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let public = surface(&std::fs::read_to_string(root.join("src/lang/mod.rs")).unwrap());
    assert!(public.iter().any(|n| n == "Value") && public.iter().any(|n| n == "run"), "{public:?}");
    let skip = [root.join("src/lang"), root.join("src/lang_tests"), root.join("src/surface.rs")];
    let mut files = Vec::new();
    for dir in ["src", "examples", "tests"] {
        sources(&root.join(dir), &skip, &mut files);
    }
    let mut bad = Vec::new();
    for f in &files {
        for (name, path) in used(&code(&std::fs::read_to_string(f).unwrap())) {
            let module = path && name.starts_with(char::is_lowercase);
            if module || !public.contains(&name) {
                bad.push(format!("{}: lang::{name}{}", f.display(), if path { "::" } else { "" }));
            }
        }
    }
    assert!(bad.is_empty(), "names outside the public surface of lang:\n{}", bad.join("\n"));
}

#[test]
fn the_scan_finds_internal_paths() {
    let public = surface("pub use eval::{Last, Value};\npub use run::{run, execute};\n");
    assert_eq!(public, ["Last", "Value", "run", "execute"]);
    let text = "use crate::lang::{Value, eval::Env};\nlet e = lang::eval::Env::new();\n\
                lang::run::within(p);\nlang::Value::Seq(v) // lang::vars";
    let found = used(&code(text));
    let found: Vec<(&str, bool)> = found.iter().map(|(n, p)| (n.as_str(), *p)).collect();
    let want = [("Value", false), ("eval", true), ("eval", true), ("run", true), ("Value", true)];
    assert_eq!(found, want);
}
