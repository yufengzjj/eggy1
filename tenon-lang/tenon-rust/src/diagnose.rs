//! The errors of building a crate `tenonc` wrote, read from Cargo's `--message-format=json`: an
//! error inside the call of a library's Rust function (`rt::wrap(..).ok("M.NAME")`) is written as
//! the `extern` item whose Rust function does not fit its declaration and why, once per item and
//! reason; any other message as the Rust compiler renders it.

use std::path::Path;

use serde_json::Value;
use tenon_lang::ir::ParamRep;

/// What to write to stderr for the messages of `json` (Cargo's output, a JSON value per line) on
/// the target whose source is the file `src` holding `text`, and the number of errors written.
pub fn diagnose(json: &str, src: &Path, text: &str) -> (String, usize) {
    let calls = calls(text);
    let src = canonical(src);
    let mut out = String::new();
    let mut seen: Vec<String> = Vec::new();
    let mut errors = 0;
    for line in json.lines() {
        let Ok(v) = serde_json::from_str::<Value>(line) else { continue };
        if v["reason"] != "compiler-message" || !matches!(v["message"]["level"].as_str(), Some("error" | "warning")) {
            continue;
        }
        let m = &v["message"];
        let error = m["level"] == "error";
        let ours = v["target"]["src_path"].as_str().is_some_and(|p| canonical(Path::new(p)) == src);
        let primary = m["spans"].as_array().and_then(|s| s.iter().find(|s| s["is_primary"] == true));
        let at = primary.and_then(|s| s["byte_start"].as_u64());
        let call = match (error && ours, at) {
            (true, Some(at)) => calls.iter().filter(|c| c.span.0 <= at as usize && at as usize <= c.span.1).min_by_key(|c| c.span.1 - c.span.0),
            _ => None,
        };
        let text = match call {
            Some(c) => format!("error: {}\n", explained(c, at.unwrap_or(0) as usize, m, primary.and_then(|s| s["label"].as_str()).unwrap_or_default())),
            None if error && m["spans"].as_array().is_some_and(|s| s.is_empty()) => continue,
            None => m["rendered"].as_str().unwrap_or_default().to_string(),
        };
        if !seen.contains(&text) {
            errors += error as usize;
            out += &text;
            seen.push(text);
        }
    }
    (out, errors)
}

fn canonical(p: &Path) -> std::path::PathBuf {
    let p = std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
    let s = p.to_string_lossy();
    match s.strip_prefix(r"\\?\") {
        Some(rest) => rest.into(),
        None => p,
    }
}

/// A call of a library's Rust function in the generated text: its bytes, its `extern`'s full
/// name, and the bytes of each argument the Rust function is given.
struct Call {
    span: (usize, usize),
    name: String,
    args: Vec<(usize, usize)>,
}

/// Every `rt::wrap(F(ARGS)).ok("M.NAME")` and `rt::wrap(rt::host(cx, F, (ARGS))).ok("M.NAME")` of
/// `text`, string literals skipped.
fn calls(text: &str) -> Vec<Call> {
    let b = text.as_bytes();
    let (mut open, mut close) = (Vec::new(), vec![usize::MAX; b.len()]);
    let mut i = 0;
    while i < b.len() {
        match b[i] {
            b'"' => {
                i += 1;
                while i < b.len() && b[i] != b'"' {
                    i += if b[i] == b'\\' { 2 } else { 1 };
                }
            }
            b'(' => open.push(i),
            b')' => {
                if let Some(o) = open.pop() {
                    close[o] = i;
                }
            }
            _ => {}
        }
        i += 1;
    }
    let mut out = Vec::new();
    for (start, _) in text.match_indices("rt::wrap(") {
        let o = start + "rt::wrap".len();
        let c = close[o];
        let Some(rest) = text.get(c + 1..).and_then(|r| r.strip_prefix(".ok(\"")) else { continue };
        let Some(n) = rest.find('"') else { continue };
        let name = rest[..n].to_string();
        let end = c + 1 + ".ok(\"".len() + n + 2;
        let inner = o + 1;
        let args = match text[inner..].strip_prefix("rt::host(") {
            Some(_) => {
                let host = inner + "rt::host".len();
                let parts = split(text, host + 1, close[host]);
                match parts.get(2) {
                    Some(&(s, e)) if b[s] == b'(' => split(text, s + 1, e - 1),
                    _ => Vec::new(),
                }
            }
            None => match text[inner..c].find('(') {
                Some(p) => split(text, inner + p + 1, close[inner + p]),
                None => Vec::new(),
            },
        };
        out.push(Call { span: (start, end), name, args });
    }
    out
}

/// The top-level comma-separated parts of `text[from..to]`, as bytes, white space trimmed.
fn split(text: &str, from: usize, to: usize) -> Vec<(usize, usize)> {
    let b = text.as_bytes();
    let (mut parts, mut depth, mut start, mut i) = (Vec::new(), 0i32, from, from);
    let push = |s: usize, e: usize, parts: &mut Vec<(usize, usize)>| {
        let t = &text[s..e];
        let s = s + (t.len() - t.trim_start().len());
        let e = e - (t.len() - t.trim_end().len());
        if s < e {
            parts.push((s, e));
        }
    };
    while i < to {
        match b[i] {
            b'"' => {
                i += 1;
                while i < to && b[i] != b'"' {
                    i += if b[i] == b'\\' { 2 } else { 1 };
                }
            }
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth -= 1,
            b',' if depth == 0 => {
                push(start, i, &mut parts);
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    push(start, to, &mut parts);
    parts
}

/// The installed declaration of the `extern` item `name` (`M.NAME`).
fn declared(name: &str) -> Option<&'static tenon_lang::Builtin> {
    let full = tenon_lang::Full::find(name)?;
    tenon_lang::installed().builtins().iter().find(|b| b.module == full.module() && b.name == full.name())
}

/// The parameter a Rust argument at position `k` is for: the dictionaries of the constraints
/// first, the parameters of many arguments given as one slice.
fn param_of(sig: &tenon_lang::Sig, k: usize) -> Option<&tenon_lang::Param> {
    let dicts = sig.wheres.iter().filter(|(v, _)| Some(*v) != sig.each()).count();
    let mut params: Vec<&tenon_lang::Param> = Vec::new();
    for p in sig.params.iter().chain(&sig.last) {
        if p.rep == ParamRep::Many && params.last().is_some_and(|q| q.rep == ParamRep::Many) {
            continue;
        }
        params.push(p);
    }
    k.checked_sub(dicts).and_then(|k| params.get(k).copied())
}

/// `(NAME PARAM:TYPE ...) RESULT`.
fn written(sig: &tenon_lang::Sig) -> String {
    let params: Vec<String> = sig
        .params
        .iter()
        .chain(&sig.last)
        .map(|p| format!("{}:{}{}", p.name, p.ty, if p.rep == ParamRep::Many { "..." } else { "" }))
        .collect();
    let head = std::iter::once(sig.name.to_string()).chain(params).collect::<Vec<_>>().join(" ");
    match sig.result {
        tenon_lang::Ty::Nothing => format!("({head})"),
        ref r => format!("({head}) {r}"),
    }
}

/// The message of the compiler's error `m` at byte `at` inside the call `c`, `label` what it says
/// there.
fn explained(c: &Call, at: usize, m: &Value, label: &str) -> String {
    let b = declared(&c.name);
    let sig = b.map(|b| &b.sig);
    let path = sig.and_then(|s| tenon_lang::installed().rust_path(s));
    let head = match (sig, &path) {
        (Some(s), Some(p)) => format!("{}: the Rust function {p} does not fit the declaration {}", c.name, written(s)),
        _ => format!("{}: its Rust function does not fit its declaration", c.name),
    };
    let msg = m["message"].as_str().unwrap_or_default();
    let code = m["code"]["code"].as_str().unwrap_or_default();
    let arg = c.args.iter().position(|&(s, e)| s <= at && at < e);
    let shown = |p: &tenon_lang::Param| format!("its parameter for {}:{}", p.name, p.ty);
    let param = match (arg, sig) {
        (Some(k), Some(s)) => param_of(s, k).map(shown),
        _ => None,
    };
    let fns = || sig.map(|s| s.params.iter().chain(&s.last).filter(|p| matches!(p.ty, tenon_lang::Ty::Fn(..))).collect::<Vec<_>>()).unwrap_or_default();
    let callback = match (&param, &fns()[..]) {
        (None, [p]) => shown(p),
        (Some(p), _) => p.clone(),
        _ => String::from("a parameter"),
    };
    let param = param.as_deref().unwrap_or("a parameter");
    let bound = |t: &str| msg.strip_prefix("the trait bound `").and_then(|r| r.split_once(&format!(": {t}<"))).map(|(ty, _)| ty);
    let why = if matches!(code, "E0425" | "E0433" | "E0423" | "E0599" | "E0412") {
        format!("there is no such Rust function ({msg})")
    } else if code == "E0061" || label.starts_with("expected a tuple with") {
        let n = sig.map_or(0, |s| s.params.len() + s.last.is_some() as usize);
        let what = if code == "E0061" { msg } else { label };
        format!("the number of its parameters is not the declaration's {n} ({what})")
    } else if msg.contains("closure, found `StepFn") || msg.contains("closure, found `&StepFn") {
        format!("{callback} is a Rust closure (`impl Fn`); callbacks are not supported")
    } else if let Some(ty) = bound("Pass").or_else(|| bound("Given")) {
        if ty.starts_with("&mut ") {
            format!("{param} is `{ty}`; `&mut` parameters are not supported")
        } else if ty.contains("dyn ") {
            format!("{param} is `{ty}`; trait objects are not supported")
        } else {
            format!("{param} is `{ty}`, which the value is not passed as (tenonc.md 3.1)")
        }
    } else if let Some(ty) = bound("Back") {
        let declared = sig.map(|s| s.result.to_string()).unwrap_or_default();
        if ty.contains("Iterator") {
            format!("it gives `{ty}`; iterators are not supported")
        } else if ty.contains("dyn ") {
            format!("it gives `{ty}`; trait objects are not supported")
        } else {
            format!("it gives `{ty}`, which is not taken as {declared} (tenonc.md 3.2)")
        }
    } else if matches!(code, "E0282" | "E0283" | "E0284") {
        String::from("it is generic: write its type arguments on the path (`@rust PATH::<T>`); `impl Trait` parameters are not supported")
    } else if matches!(code, "E0515" | "E0597" | "E0716" | "E0505" | "E0499" | "E0502") {
        format!("its result borrows a parameter, which is not supported ({msg})")
    } else {
        format!("{msg}{}", if label.is_empty() { String::new() } else { format!(": {label}") })
    };
    format!("{head}: {why}")
}
