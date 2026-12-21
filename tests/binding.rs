//! The algorithms do not know the language: only the files that bind the simplification to it
//! name `tenon_lang` or `tenon_std` (docs/split-design.md 1.4).

use std::path::{Path, PathBuf};

/// The files of `src/` that name `tenon_lang` or `tenon_std`, a directory ending in `/`.
const BINDING: [&str; 12] = [
    "bin/tenon-mba.rs",
    "builtin_passes.rs",
    "cand.rs",
    "cli/",
    "compiled.rs",
    "counter.rs",
    "lang_tests/",
    "lib.rs",
    "lims.rs",
    "main.rs",
    "passes.rs",
    // The pre-pass tests run the default program on a term through the language.
    "linear_mba/tests.rs",
];

fn rust_files(dir: &Path, out: &mut Vec<PathBuf>) {
    for e in std::fs::read_dir(dir).unwrap().flatten() {
        let p = e.path();
        if p.is_dir() {
            rust_files(&p, out);
        } else if p.extension().is_some_and(|x| x == "rs") {
            out.push(p);
        }
    }
}

#[test]
fn only_the_binding_files_name_the_language() {
    let src = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut files = Vec::new();
    rust_files(&src, &mut files);
    let mut naming: Vec<String> = files
        .iter()
        .filter(|p| {
            let text = std::fs::read_to_string(p).unwrap();
            text.contains("tenon_lang") || text.contains("tenon_std")
        })
        .map(|p| p.strip_prefix(&src).unwrap().to_string_lossy().replace('\\', "/"))
        .collect();
    naming.sort();
    let listed = |f: &str| BINDING.iter().any(|b| if b.ends_with('/') { f.starts_with(b) } else { f == *b });
    let outside: Vec<&String> = naming.iter().filter(|f| !listed(f)).collect();
    assert!(outside.is_empty(), "these files name the language and bind nothing: {outside:?}");
    let unused: Vec<&&str> = BINDING.iter().filter(|b| !naming.iter().any(|f| listed(f) && f.starts_with(**b))).collect();
    assert!(unused.is_empty(), "listed as binding files, and they no longer name the language: {unused:?}");
}
