//! The code registering a library declared by its source alone, so programs on it run in process
//! (`tenon`, sessions): each `extern` item a function on the values the call is given
//! (`rt::Taken`), which makes its arguments the compiled types (`rt::Conv`) and calls the item's Rust path as compiled code does (`rt::Pass`,
//! `rt::Given`, `rt::Back`); each foreign type held in an `Rc` an `rt::Held`.

use std::fmt::Write;
use tenon_lang::{Carrier, Full, Sym};
use tenon_lang::ir::*;
use super::R;
use super::calls::{back_expr, given, pass_expr};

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
    let imports: String = sources.iter().map(|s| format!("(import @qualified {:?})\n", s.module)).collect();
    crate::read(imports).map_err(|e| format!("the methods of the libraries' implementations: {e}"))?;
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
        for (name, carrier, cloned, path) in module_types(module) {
            let path = path.ok_or_else(|| format!("the foreign type {module}.{name} declares no Rust path"))?;
            match (carrier, cloned) {
                (Carrier::Obj, false) if !path.contains('<') => {
                    writeln!(lib, "    lib.carried::<tenon_lang::rt::Held<{path}>>({:?}, {path:?}, tenon_lang::Carrier::Obj);", name.as_str()).unwrap()
                }
                (Carrier::Obj, true) => writeln!(lib, "    lib.foreign::<{path}>({path:?});").unwrap(),
                _ => return Err(format!("the foreign type {module}.{name} runs in process only as an obj type without parameters")),
            }
        }
        for (full, sig, path) in module_externs(module) {
            let path = path.ok_or_else(|| format!("{full} declares no Rust path"))?;
            n += 1;
            writeln!(out, "{}", wrapper(n, full, sig, path)?).unwrap();
            writeln!(lib, "    lib.typed({:?}, tenon_lang::Named {{ f: w{n}, path: {:?} }});", full.to_string(), path.as_str()).unwrap();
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
