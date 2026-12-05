//! What std's Rust code (`src/std/`) uses of the rest of the crate beyond its public surface
//! (the names `lib.rs` re-exports with `pub use`): the items that would have to become public
//! for std to be a crate of its own.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

/// The items std uses that are not public: `MODULE::NAME` reached by a path, `TYPE::NAME` an
/// item of a type.
const INTERNAL: &[&str] = &[
    "Call::arg_count",
    "Call::dicts",
    "Call::env",
    "Call::failed",
    "Call::holds",
    "Call::run",
    "Call::site",
    "Call::value",
    "Call::values",
    "Dict::eq",
    "Dict::structural",
    "Elem::named",
    "Impl::Operator",
    "Impl::Unstructural",
    "Impl::native",
    "Impl::owned",
    "Impl::unstructural",
    "ImplDef::structural",
    "Library::imp",
    "Lit::Str",
    "Pipe::Lit",
    "Site::code",
    "Site::tuple_code",
    "ast::Lit",
    "ast::Pipe",
    "ast::gives_tuple",
    "builtins::Impl",
    "builtins::Shaped",
    "builtins::shown",
    "builtins::word_of",
    "call::Call",
    "compile::Site",
    "eval::distinct",
    "types::Elem",
    "types::no_args",
];

/// The names `pub use` lines of `text` re-export.
fn surface(text: &str) -> BTreeSet<String> {
    let mut out: BTreeSet<String> = text.lines().filter_map(|l| l.strip_prefix("pub mod ")).map(|m| m.trim_end_matches(';').to_string()).collect();
    for line in text.lines().filter_map(|l| l.strip_prefix("pub use ")) {
        let path = line.trim_end_matches(';');
        let names: Vec<&str> = match path.find('{') {
            Some(open) => path[open + 1..path.rfind('}').unwrap()].split(',').collect(),
            None => vec![path.rsplit("::").next().unwrap()],
        };
        out.extend(names.into_iter().map(str::trim).filter(|n| !n.is_empty()).map(String::from));
    }
    out
}

/// `text` without its `//` comments.
fn code(text: &str) -> String {
    text.lines().map(|l| l.find("//").map_or(l, |c| &l[..c])).collect::<Vec<_>>().join("\n")
}

fn word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// The word at the start of `s`.
fn first_word(s: &str) -> &str {
    &s[..s.find(|c| !word(c)).unwrap_or(s.len())]
}

/// `MODULE::NAME` for each path `super::MODULE::NAME` or `crate::MODULE::NAME` of `code`, a
/// `{...}` group giving one for each name in it.
fn paths(code: &str) -> Vec<String> {
    let mut out = Vec::new();
    for root in ["super::", "crate::"] {
        for (at, _) in code.match_indices(root) {
            if code[..at].ends_with(word) {
                continue;
            }
            let rest = &code[at + root.len()..];
            let module = first_word(rest);
            let Some(after) = rest[module.len()..].strip_prefix("::") else { continue };
            let names: Vec<&str> = match after.strip_prefix('{') {
                Some(group) => group[..group.find('}').unwrap()].split(',').map(str::trim).collect(),
                None => vec![first_word(after)],
            };
            out.extend(names.into_iter().filter(|n| !n.is_empty()).map(|n| format!("{module}::{n}")));
        }
    }
    out
}

/// Names of methods of Rust's own types, which a call by name cannot tell apart.
const STD_METHODS: [&str; 5] = ["get", "is_empty", "iter", "len", "map"];

/// What the rest of the crate defines: its types, and the functions of its types a module
/// outside the crate could not call: `pub(crate)` ones, and `pub` ones of types `lib.rs` does
/// not re-export. Associated functions as `TYPE::NAME`; methods by name, with their types; the
/// names of the methods of public types.
#[derive(Default)]
struct Defined {
    types: BTreeSet<String>,
    assoc: BTreeSet<String>,
    methods: BTreeMap<String, BTreeSet<String>>,
    public_methods: BTreeSet<String>,
}

impl Defined {
    fn read(&mut self, code: &str, public: &BTreeSet<String>) {
        let mut within: Option<String> = None;
        for line in code.lines() {
            for kw in ["struct ", "enum ", "type ", "trait "] {
                if let Some(at) = line.find(kw).filter(|&at| at == 0 || line[..at].ends_with(' ') || line[..at].ends_with(')')) {
                    let name = first_word(&line[at + kw.len()..]);
                    if !name.is_empty() {
                        self.types.insert(name.to_string());
                    }
                }
            }
            if line.starts_with("impl") {
                let head = line.split(" for ").last().unwrap().trim_start_matches("impl").trim_start();
                let head = head.strip_prefix('<').map_or(head, |h| h.split_once("> ").map_or(h, |(_, r)| r));
                within = Some(first_word(head).to_string());
            } else if line.starts_with('}') {
                within = None;
            }
            let fun = line.trim_start();
            let (public_fn, rest) = match (fun.strip_prefix("pub(crate) fn "), fun.strip_prefix("pub fn ")) {
                (Some(r), _) => (false, r),
                (_, Some(r)) => (true, r),
                _ => continue,
            };
            let Some(ty) = &within else { continue };
            let name = first_word(rest);
            let params = rest[rest.find('(').map_or(rest.len(), |i| i + 1)..].trim_start();
            let method = params.starts_with("&self") || params.starts_with("&mut self") || params.starts_with("self");
            match (public_fn && public.contains(ty), method) {
                (true, true) => drop(self.public_methods.insert(name.to_string())),
                (true, false) => {}
                (false, true) => drop(self.methods.entry(name.to_string()).or_default().insert(ty.clone())),
                (false, false) => drop(self.assoc.insert(format!("{ty}::{name}"))),
            }
        }
    }
}

/// The items `code` uses that `public` does not name: paths to other modules, the items of the
/// crate's types that are not public, `pub(crate)` functions of public ones, and the methods `d`
/// has by the names `code` calls: of the receiver's type where `code` writes it for the
/// receiver's name, else of every type that has one by the name unless a public type has one.
fn internal(code: &str, public: &BTreeSet<String>, d: &Defined) -> BTreeSet<String> {
    let public_path = |p: &String| public.contains(p.rsplit("::").next().unwrap()) || public.contains(p.split("::").next().unwrap());
    let mut out: BTreeSet<String> = paths(code).into_iter().filter(|p| !public_path(p)).collect();
    for (at, _) in code.match_indices("::") {
        let ty = &code[..at];
        let ty = &ty[ty.rfind(|c| !word(c)).map_or(0, |i| i + 1)..];
        let f = first_word(&code[at + 2..]);
        let called = code[at + 2 + f.len()..].starts_with('(');
        let item = format!("{ty}::{f}");
        if !f.is_empty() && d.types.contains(ty) && (!public.contains(ty) || called && d.assoc.contains(&item)) {
            out.insert(item);
        }
    }
    let typed = typed_names(code);
    for (at, _) in code.match_indices('.') {
        let m = first_word(&code[at + 1..]);
        if !code[at + 1 + m.len()..].starts_with('(') || STD_METHODS.contains(&m) {
            continue;
        }
        let receiver = &code[..at];
        let receiver = &receiver[receiver.rfind(|c| !word(c)).map_or(0, |i| i + 1)..];
        let types = d.methods.get(m).into_iter().flatten();
        match typed.get(receiver) {
            Some(ty) => out.extend(types.filter(|t| *t == ty).map(|t| format!("{t}::{m}"))),
            None if !d.public_methods.contains(m) => out.extend(types.map(|t| format!("{t}::{m}"))),
            None => {}
        }
    }
    out
}

/// The types `code` gives its names (`c: &Call`, `let mut l = Library::new(...)`), where it
/// gives one type to a name.
fn typed_names(code: &str) -> BTreeMap<&str, &str> {
    let mut out: BTreeMap<&str, Option<&str>> = BTreeMap::new();
    for (at, sep) in code.match_indices(": ").chain(code.match_indices(" = ")) {
        let name = &code[..at];
        let name = &name[name.rfind(|c| !word(c)).map_or(0, |i| i + 1)..];
        let rest = &code[at + sep.len()..];
        let ty = first_word(rest.trim_start_matches('&'));
        let constructed = sep == ": " || rest[ty.len()..].starts_with("::");
        if !name.is_empty() && ty.starts_with(char::is_uppercase) && constructed {
            let e = out.entry(name).or_insert(Some(ty));
            if *e != Some(ty) {
                *e = None;
            }
        }
    }
    out.into_iter().filter_map(|(n, t)| Some((n, t?))).collect()
}

/// The Rust files under `dir`.
fn sources(dir: &Path, out: &mut Vec<std::path::PathBuf>) {
    for e in std::fs::read_dir(dir).unwrap().map(Result::unwrap) {
        let p = e.path();
        if p.is_dir() {
            sources(&p, out);
        } else if p.extension().is_some_and(|x| x == "rs") {
            out.push(p);
        }
    }
}

#[test]
fn std_uses_only_the_listed_internals() {
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let public = surface(&std::fs::read_to_string(src.join("lib.rs")).unwrap());
    assert!(public.contains("Value") && public.contains("Cx"), "{public:?}");
    let (mut files, mut defined) = (Vec::new(), Defined::default());
    sources(&src, &mut files);
    let std_dir = src.join("std");
    let (std_files, rest): (Vec<_>, Vec<_>) = files.into_iter().partition(|f| f.starts_with(&std_dir));
    for f in rest.iter().filter(|f| !f.starts_with(src.join("tests"))) {
        defined.read(&code(&std::fs::read_to_string(f).unwrap()), &public);
    }
    let mut used = BTreeSet::new();
    for f in &std_files {
        used.extend(internal(&code(&std::fs::read_to_string(f).unwrap()), &public, &defined));
    }
    let want: BTreeSet<String> = INTERNAL.iter().map(|s| s.to_string()).collect();
    let new: Vec<&String> = used.difference(&want).collect();
    let gone: Vec<&String> = want.difference(&used).collect();
    assert!(new.is_empty() && gone.is_empty(), "std uses internals not in INTERNAL: {new:?}; listed and no longer used: {gone:?}");
}

#[test]
fn the_scan_finds_internal_items() {
    let public: BTreeSet<String> = surface("pub use eval::{Last, Value};\npub use call::Call;\n");
    assert_eq!(public.iter().map(String::as_str).collect::<Vec<_>>(), ["Call", "Last", "Value"]);
    let mut d = Defined::default();
    let defs = "pub enum Impl {}\npub struct Call;\npub enum Value {}\nimpl Impl {\n    pub fn native(f: F) -> Impl {}\n}\nimpl Call {\n    pub(crate) fn dicts(&self) {}\n    pub fn new(c: C) {}\n    pub fn run(&self) {}\n    pub(crate) fn len(&self) {}\n}\nimpl Value {\n    pub(crate) fn opt(x: X) {}\n}\n";
    d.read(defs, &public);
    let text = "use super::eval::{Run, Value};\nuse crate::call::Call;\nlet v = Value::opt(x) + Impl::native(f) + Call::new(c) + Vec::new();\nc.dicts()[0].len() + c.run() // super::vars::x";
    let found = internal(&code(text), &public, &d);
    assert_eq!(found.iter().map(String::as_str).collect::<Vec<_>>(), ["Call::dicts", "Impl::native", "Value::opt", "eval::Run"]);
}
