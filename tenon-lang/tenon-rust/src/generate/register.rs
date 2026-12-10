//! The code registering a library declared by its source alone, so programs on it run in process
//! (`tenon`, sessions): each `extern` item a function on the values the call is given
//! (`rt::Taken`), which makes its arguments the compiled types (`rt::Conv`) and calls the item's Rust path as compiled code does (`rt::Pass`,
//! `rt::Given`, `rt::Back`); each foreign type held in an `Rc` an `rt::Held`, its name and the
//! wrappers of its `show` and `==` registered by `rt::held`.

use std::fmt::Write;
use tenon_lang::{Carrier, Full, Sym};
use tenon_lang::ir::*;
use super::R;
use super::calls::{back_expr, given, pass_expr};
use super::types::has_vars;

/// A source of a library: its module, the canonical path of its file and its text.
pub struct Source<'a> {
    pub module: &'a str,
    pub file: &'a std::path::Path,
    pub text: &'a str,
}

/// The Rust items registering each library of `sources`, installed with them (each source read,
/// so the `extern` methods of its implementations are known): per library a
/// `pub fn library_MODULE() -> tenon_lang::Library` and its functions, after the `use` items they
/// need, for a module or crate root of their own.
pub fn registration(sources: &[Source]) -> R<String> {
    let modules: Vec<&str> = sources.iter().map(|s| s.module).collect();
    read_impls(&modules)?;
    let mut out = String::from("use tenon_lang::rt::{self, Fallible, Plain};\n\n");
    let mut n = 0;
    for s in sources {
        let module = Sym::of(s.module);
        let mut lib = format!(
            "pub fn library_{m}() -> tenon_lang::Library {{\n    let mut lib = tenon_lang::Library::new({m:?});\n    lib.source_file({m:?}, std::path::Path::new({f:?}), {t:?});\n",
            m = s.module,
            f = s.file.to_string_lossy(),
            t = s.text
        );
        let mut held = Vec::new();
        for (name, carrier, cloned, path) in module_types(module) {
            let path = path.ok_or_else(|| format!("the foreign type {module}.{name} declares no Rust path"))?;
            match (carrier, cloned) {
                (Carrier::Obj, false) if !path.contains('<') => {
                    writeln!(lib, "    lib.carried::<tenon_lang::rt::Held<{path}>>({:?}, {path:?}, tenon_lang::Carrier::Obj);", name.as_str()).unwrap();
                    held.push((name, path));
                }
                (Carrier::Obj, true) => writeln!(lib, "    lib.foreign::<{path}>({path:?});").unwrap(),
                _ => return Err(format!("the foreign type {module}.{name} runs in process only as an obj type without parameters")),
            }
        }
        let mut wrappers = Vec::new();
        for (full, sig, path) in module_externs(module) {
            let path = path.ok_or_else(|| format!("{full} declares no Rust path"))?;
            n += 1;
            writeln!(out, "{}", wrapper(n, full, sig, path)?).unwrap();
            writeln!(lib, "    lib.typed({:?}, tenon_lang::Named {{ f: w{n}, path: {:?} }});", full.to_string(), path.as_str()).unwrap();
            wrappers.push((full, n));
        }
        let method = |role: Role, name: Sym| -> String {
            let found = role_trait(role).into_iter().flat_map(|t| extern_methods(t, 0)).find(|(_, t)| t.foreign_name() == Some(name));
            match found.and_then(|(full, _)| wrappers.iter().find(|(f, _)| *f == full)) {
                Some((_, n)) => format!("Some(w{n})"),
                None => "None".into(),
            }
        };
        for (name, path) in held {
            let (show, eq) = (method(Role::Show, name), method(Role::Eq, name));
            writeln!(lib, "    rt::held::<{path}>(rt::HeldType {{ name: {:?}, show: {show}, eq: {eq} }});", name.as_str()).unwrap();
        }
        lib += "    lib\n}\n\n";
        out += &lib;
    }
    Ok(out)
}

/// The function `w{n}` running the `extern` item `full` declared `sig` at the Rust path `path`:
/// an item's arguments given (`rt::Taken`), a method's borrowed.
fn wrapper(n: usize, full: Full, sig: &tenon_lang::Sig, path: Sym) -> R<String> {
    let unsupported = |what: &str| Err(format!("{full}: {what} does not run in process"));
    if !sig.wheres.is_empty() {
        return unsupported("a function with constraints");
    }
    let params: Vec<&tenon_lang::Param> = sig.params.iter().chain(&sig.last).collect();
    // A dictionary gives a method the values it compares or writes, which it holds.
    let method = full.name().starts_with('(');
    let mut head = Vec::new();
    let mut body = String::new();
    let mut args = Vec::new();
    for (k, p) in params.iter().enumerate() {
        if p.tail || p.rep == ParamRep::Many || matches!(p.ty, Ty::Fn(..)) {
            return unsupported("a function parameter or a parameter of many arguments");
        }
        let t = rust_type(&p.ty).map_err(|e| format!("{full}: {e}"))?;
        match method {
            true => {
                head.push(format!("x{k}: &tenon_lang::Value"));
                writeln!(body, "    let a{k}: {t} = rt::Conv::of(x{k});").unwrap();
            }
            false => {
                head.push(format!("x{k}: rt::Taken<'_>"));
                writeln!(body, "    let a{k}: {t} = x{k}.of();").unwrap();
            }
        }
        args.push(match holds_rc(&p.ty) {
            true => given(&format!("a{k}"), full),
            false => pass_expr(&p.ty, &format!("&a{k}"), full),
        });
    }
    let call = format!("rt::wrap({path}({})).ok({:?})?", args.join(", "), full.to_string());
    let (result, end) = match &sig.result {
        Ty::Nothing => ("()".to_string(), format!("    {call};\n    Ok(())")),
        t => {
            let rt = rust_type(t).map_err(|e| format!("{full}: {e}"))?;
            (String::from("tenon_lang::Value"), format!("    let r: {rt} = {};\n    Ok(rt::Conv::value(&r))", back_expr(t, &call)))
        }
    };
    Ok(format!("fn w{n}({}) -> Result<{result}, tenon_lang::Error> {{\n{body}{end}\n}}\n", head.join(", ")))
}

/// The Rust type compiled code holds a value of type `t` as.
fn rust_type(t: &Ty) -> R<String> {
    match t {
        Ty::Returned(x) => rust_type(x),
        Ty::Tuple(ts) => {
            let parts: Vec<String> = ts.iter().map(rust_type).collect::<R<_>>()?;
            Ok(format!("({},)", parts.join(", ")))
        }
        t if t.opt_of().is_some() => Ok(format!("Option<{}>", rust_type(t.opt_of().unwrap())?)),
        Ty::Foreign(_, xs) => {
            let args: Vec<String> = xs.iter().map(rust_type).collect::<R<_>>()?;
            let path = foreign_path(t, &args).ok_or_else(|| format!("the type {} declares no Rust path", ty_text(t)))?;
            Ok(match in_rc(t) {
                true => format!("std::rc::Rc<{path}>"),
                false => path,
            })
        }
        t => Err(format!("a value of type {} does not run in process", ty_text(t))),
    }
}

/// The Rust function `pub(crate) fn register(l: &mut tenon_lang::Library)` registering the code
/// of the library of `modules`, installed, whose functions and types are a host's own, written
/// for the language (`typed!`, `Foreign`) at the paths its sources declare: each foreign type
/// and `extern` item the host has not registered yet (`Library::has_type`, `has_code`) at its
/// declared path. An item taking a function, with a type variable or a constraint is generic in
/// Rust, at types only the host knows, so it is left to the host, as is a foreign type with
/// parameters.
pub fn host_registration(modules: &[&str]) -> R<String> {
    read_impls(modules)?;
    let mut out = String::from("/// Registers the code of the library's items the host has not registered (`tenon_rust::host_registration`).\npub(crate) fn register(l: &mut tenon_lang::Library) {\n");
    for m in modules {
        let module = Sym::of(m);
        for (name, carrier, _, path) in module_types(module) {
            let Some(path) = path.filter(|p| !p.contains('<')) else { continue };
            let line = match carrier {
                Carrier::Obj => format!("l.foreign::<{path}>({path:?})"),
                Carrier::Word => format!("l.word::<{path}>({:?}, {path:?})", name.as_str()),
                c => format!("l.carried::<{path}>({:?}, {path:?}, tenon_lang::Carrier::{c:?})", name.as_str()),
            };
            writeln!(out, "    if !l.has_type({:?}) {{\n        {line};\n    }}", name.as_str()).unwrap();
        }
        for (full, sig, path) in module_externs(module) {
            let generic = !sig.wheres.is_empty()
                || has_vars(&sig.result)
                || sig.params.iter().chain(&sig.last).any(|p| p.tail || matches!(p.ty, Ty::Fn(..)) || has_vars(&p.ty));
            if generic {
                continue;
            }
            let path = path.ok_or_else(|| format!("{full} declares no Rust path"))?;
            let full = full.to_string();
            writeln!(out, "    if !l.has_code({full:?}) {{\n        l.typed({full:?}, tenon_lang::Named {{ f: {path}, path: {:?} }});\n    }}", path.as_str()).unwrap();
        }
    }
    out += "}\n";
    Ok(out)
}

/// Reads a program importing `modules` (those no library opens, which every program reads), so
/// the `extern` methods of their implementations are known (`ir::module_externs`).
fn read_impls(modules: &[&str]) -> R<()> {
    let opened: Vec<&str> = tenon_lang::installed().modules().into_iter().filter(|m| m.opened).map(|m| m.name).collect();
    let imports: String = modules.iter().filter(|m| !opened.contains(m)).map(|m| format!("(import @qualified {m:?})\n")).collect();
    crate::read(imports).map(|_| ()).map_err(|e| format!("the methods of the implementations of {}: {e}", modules.join(", ")))
}
