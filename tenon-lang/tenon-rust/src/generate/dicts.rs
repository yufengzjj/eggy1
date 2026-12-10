use rustc_hash::FxHashMap;
use std::fmt::Write;
use tenon_lang::Full;
use tenon_lang::ir::*;
use super::{R, Gen, Pass, CX_ARG};
use super::types::{head_matches, matches_ty, sum_of, unfold, word};
use super::calls::{host_path, short_name};

impl<'p> Gen<'p> {
    // Dictionaries: eq, ord and show of a type, each a function.

    pub(super) fn dict_fn(&mut self, m: Dm, t: &Ty) -> R<String> {
        let t = t.clone();
        let rt = self.rty(&t)?;
        if let Some(n) = self.dicts.get(&(m, rt.clone())) {
            return Ok(n.clone());
        }
        let n = format!("{}_{}", match m {
            Dm::Eq => "eq",
            Dm::Lt => "lt",
            Dm::Le => "le",
            Dm::Show => "show",
        }, self.dicts.len());
        self.dicts.insert((m, rt), n.clone());
        self.dict_queue.push((m, t, n.clone()));
        Ok(n)
    }

    pub(super) fn drain_dicts(&mut self) -> R<()> {
        while let Some((m, t, n)) = self.dict_queue.pop() {
            let rt = self.rty(&t)?;
            let mut body = self.dict_body(m, &t)?;
            if sum_of(&t).is_some() {
                let call = match m {
                    Dm::Show => format!("{n}(cx, x)"),
                    _ => format!("{n}(cx, a, b)"),
                };
                body = format!("    if rt::stack_low() {{
        return rt::on_new_stack(|| {call});
    }}
{body}");
            }
            let text = match m {
                Dm::Eq | Dm::Lt | Dm::Le => format!("fn {n}(cx: &Cx, a: &{rt}, b: &{rt}) -> Result<bool, Error> {{\n{body}\n}}\n\n"),
                Dm::Show => format!("fn {n}(cx: &Cx, x: &{rt}) -> Result<String, Error> {{\n{body}\n}}\n\n"),
            };
            self.dict_out.push_str(&text);
        }
        Ok(())
    }

    /// The zero-sized type that implements the Rust trait of the trait `tr` for the Rust type of
    /// `t`, each method calling the dictionary function of that method (`dict_fn`), or for a trait
    /// without a role the `extern` method of the implementation for `t`.
    pub(super) fn dict_type(&mut self, tr: Full, t: &Ty) -> R<String> {
        let rt = self.rty(t)?;
        let key = (tr, rt.clone());
        if let Some(n) = self.dict_types.get(&key) {
            return Ok(n.clone());
        }
        let n = format!("D{}", self.dict_types.len());
        self.dict_types.insert(key, n.clone());
        let rust = rust_trait(tr).ok_or_else(|| format!("trait {tr} declares no Rust trait"))?;
        let role = role_of(tr);
        let mut methods = String::new();
        for (k, rm) in rust.methods.iter().enumerate() {
            let mut ps = String::new();
            let mut xs = Vec::new();
            for (j, p) in rm.params.iter().enumerate() {
                write!(ps, ", x{j}: &{}", self.rty(&at_type(p, t))?).unwrap();
                xs.push(format!("x{j}"));
            }
            let call = match role {
                Some(m) => format!("{}(cx, {})?", self.dict_fn(Dm::of(m, k), t)?, xs.join(", ")),
                None => {
                    let full = extern_methods(tr, k).into_iter().find(|(_, h)| head_matches(h, t)).map(|(f, _)| f);
                    let full = full.ok_or_else(|| format!("no dictionary of {tr} for {} for the Rust backend", ty_text(t)))?;
                    if extern_decl(full).is_none_or(|d| !d.wheres.is_empty()) {
                        return Err(format!("the method {full} of a trait without a role takes dictionaries"));
                    }
                    let args: Vec<String> = xs.iter().map(|x| format!("rt::Pass::pass({x})")).collect();
                    format!("rt::wrap(rt::host(cx, {}, ({},))).ok({:?})?", host_path(full)?, args.join(", "), full.to_string())
                }
            };
            let r = self.rty(&at_type(&rm.result, t))?;
            writeln!(methods, "    #[inline]\n    fn {}(&self, cx: &Cx{ps}) -> Result<{r}, Error> {{\n        Ok(rt::Back::back({call}))\n    }}", rm.name).unwrap();
        }
        write!(self.dict_out, "pub struct {n};\n\nimpl {}<{rt}> for {n} {{\n{methods}}}\n\n", rust.path).unwrap();
        Ok(n)
    }

    /// The type of a reference to a value of type `t` with its dictionary of `tr`
    /// (`tenon_lang::Apply`), whose `apply` runs the methods of one parameter, and their result's
    /// Rust type.
    pub(super) fn apply_type(&mut self, tr: Full, t: &Ty) -> R<(String, String)> {
        let rt = self.rty(t)?;
        let key = (tr, rt.clone());
        if let Some(n) = self.apply_types.get(&key) {
            return Ok(n.clone());
        }
        let d = self.dict_type(tr, t)?;
        let rust = rust_trait(tr).ok_or_else(|| format!("trait {tr} declares no Rust trait"))?;
        let ones: Vec<(usize, &RustMethod)> = rust.methods.iter().enumerate().filter(|(_, m)| m.params.len() == 1).collect();
        let Some((_, first)) = ones.first() else { return Err(format!("trait {tr} has no method of one parameter")) };
        let r = self.rty(&at_type(&first.result, t))?;
        let n = format!("P{}", self.apply_types.len());
        let mut arms = String::new();
        for (k, m) in &ones {
            writeln!(arms, "            {k} => <{d} as {}<{rt}>>::{}(&{d}, cx, self.0),", rust.path, m.name).unwrap();
        }
        write!(self.dict_out, "pub struct {n}<'a>(pub &'a {rt});\n\nimpl tenon_lang::Apply<{r}> for {n}<'_> {{\n    fn apply(&self, cx: &Cx, k: usize) -> Result<{r}, Error> {{\n        match k {{\n{arms}            _ => unreachable!(\"a method of one parameter\"),\n        }}\n    }}\n}}\n\n").unwrap();
        self.apply_types.insert(key, (n.clone(), r.clone()));
        Ok((n, r))
    }

    fn dict_body(&mut self, m: Dm, t: &Ty) -> R<String> {
        if let Ty::Tuple(ts) = t {
            let mut ds = Vec::new();
            for x in ts.iter() {
                ds.push(self.dict_fn(m, x)?);
            }
            let mut s = String::new();
            match m {
                Dm::Eq => {
                    for (k, d) in ds.iter().enumerate() {
                        writeln!(s, "    if !{d}(cx, &a.{k}, &b.{k})? {{ return Ok(false); }}").unwrap();
                    }
                    s += "    Ok(true)";
                }
                Dm::Lt | Dm::Le => {
                    for (k, x) in ts.iter().enumerate() {
                        let (lt, le) = (self.dict_fn(Dm::Lt, x)?, self.dict_fn(Dm::Le, x)?);
                        writeln!(s, "    if {lt}(cx, &a.{k}, &b.{k})? {{ return Ok(true); }}\n    if !{le}(cx, &a.{k}, &b.{k})? {{ return Ok(false); }}").unwrap();
                    }
                    write!(s, "    Ok({})", m == Dm::Le).unwrap();
                }
                Dm::Show => {
                    let parts: Vec<String> = ds.iter().enumerate().map(|(k, d)| format!("{d}(cx, &x.{k})?")).collect();
                    write!(s, "    Ok(format!(\"({})\", {}))", vec!["{}"; parts.len()].join(", "), parts.join(", ")).unwrap();
                }
            }
            return Ok(s);
        }
        let tr = trait_of(m.role())?;
        let lowered = self.p.impls.iter().find(|i| i.tr == tr && head_matches(&i.head, t)).map(|i| (i.head.clone(), i.methods.get(m.index()).cloned()));
        let read = || extern_methods(tr, m.index()).into_iter().find(|(_, h)| head_matches(h, t)).map(|(f, h)| (h, Some(MethodImpl::Extern(f))));
        let (head, first) = lowered.or_else(read).ok_or_else(|| format!("no implementation of {tr} for {}", ty_text(t)))?;
        if let Some(MethodImpl::Extern(full)) = first {
            let path = host_path(full)?;
            let decl = extern_decl(full).ok_or_else(|| format!("the method {full} without a declaration"))?;
            let mut vars = FxHashMap::default();
            matches_ty(&head, t, &mut vars);
            let mut args = Vec::new();
            for (v, w) in &decl.wheres {
                let at = vars.get(v).ok_or_else(|| format!("{full} without the type of its constraint"))?;
                args.push(format!("&{}", self.dict_type(w.full_name(), at)?));
            }
            let xs: &[&str] = match m {
                Dm::Show => &["x"],
                _ => &["a", "b"],
            };
            for x in xs {
                args.push(match in_rc(t) {
                    true => super::calls::given(&format!("Rc::clone({x})"), full),
                    false => format!("rt::Pass::pass({x})"),
                });
            }
            let call = format!("rt::wrap(rt::host(cx, {path}, ({},))).ok({:?})?", args.join(", "), full.to_string());
            return Ok(match m {
                Dm::Show => format!("    let r: Arc<str> = rt::Back::back({call});\n    Ok(r.to_string())"),
                _ => format!("    let r: u64 = rt::Back::back({call});\n    Ok(r != 0)"),
            });
        }
        let Some(s) = sum_of(t) else { return Err(format!("{} of {}", method_name(m.role()), ty_text(t))) };
        let name = self.rty(t)?;
        match first {
            Some(MethodImpl::Derived) => {
                let mut arms = String::new();
                for (k, (tag, c)) in s.tags.iter().enumerate() {
                    let ct = c.as_ref().map(|c| unfold(c, t));
                    match (m, ct) {
                        (Dm::Eq | Dm::Lt | Dm::Le, Some(ct)) => {
                            let d = self.dict_fn(m, &ct)?;
                            writeln!(arms, "        ({name}::V{k}(x), {name}::V{k}(y)) => {d}(cx, x, y),").unwrap();
                        }
                        (Dm::Eq | Dm::Le, None) => writeln!(arms, "        ({name}::V{k}, {name}::V{k}) => Ok(true),").unwrap(),
                        (Dm::Lt, None) => {}
                        (Dm::Show, Some(ct)) => {
                            let d = self.dict_fn(m, &ct)?;
                            writeln!(arms, "        {name}::V{k}(v) => Ok(format!(\"({} {{}})\", {d}(cx, v)?)),", tag).unwrap();
                        }
                        (Dm::Show, None) => writeln!(arms, "        {name}::V{k} => Ok({:?}.to_string()),", tag.to_string()).unwrap(),
                    }
                }
                Ok(match m {
                    Dm::Eq => format!("    match (a, b) {{\n{arms}        _ => Ok(false),\n    }}"),
                    Dm::Lt | Dm::Le => {
                        let names: Vec<String> = s.tags.iter().enumerate().map(|(k, (tag, c))| match c {
                            Some(_) => format!("            {name}::V{k}(_) => {:?},", tag.to_string()),
                            None => format!("            {name}::V{k} => {:?},", tag.to_string()),
                        }).collect();
                        format!("    let tag = |v: &{name}| match v {{\n{}\n        }};\n    match (a, b) {{\n{arms}        _ => Ok(tag(a) < tag(b)),\n    }}", names.join("\n"))
                    }
                    Dm::Show => format!("    match x {{\n{arms}    }}"),
                })
            }
            Some(MethodImpl::Instances(fs)) => {
                let fs = fs.clone();
                let mut f = None;
                for k in fs.iter().copied() {
                    let g = self.p.function(k);
                    let first = g.params.iter().map(|q| &g.local(q.local).ty).chain(g.input.map(|l| &g.local(l).ty)).next().cloned();
                    if let Some(x) = first
                        && self.rty(&x)? == name
                    {
                        f = Some(k);
                        break;
                    }
                }
                let f = f.ok_or_else(|| format!("no instance of {tr} for {}", ty_text(t)))?;
                let g = self.p.function(f);
                let short = short_name(&g.name);
                let args: Vec<&str> = match m {
                    Dm::Show => vec!["x"],
                    _ => vec!["a", "b"],
                };
                let mut given = Vec::new();
                let mut k = 0;
                for q in &g.params {
                    let pass = self.pass_of(g, q);
                    given.push(match pass {
                        Pass::Ref if !word(&g.local(q.local).ty) => args[k].to_string(),
                        _ => format!("{}.clone()", args[k]),
                    });
                    k += 1;
                }
                if g.input.is_some() {
                    given.push(format!("{}.clone()", args[k]));
                }
                let call = format!("rt::deeper(cx, {short:?}, || f{f}({CX_ARG}{f}{CX_ARG}{}))?", given.join(", "));
                Ok(match m {
                    Dm::Show => format!("    Ok({call}.to_string())"),
                    _ => format!("    Ok({call} != 0)"),
                })
            }
            _ => Err(format!("the implementation of {tr} for {}", ty_text(t))),
        }
    }
}

/// One method of the dictionary of a role, each a function (`dict_fn`): `==`, `<`, `<=`, `show`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Dm {
    Eq,
    Lt,
    Le,
    Show,
}

impl Dm {
    /// The method at place `k` of the trait of the role `r`.
    pub(super) fn of(r: Role, k: usize) -> Dm {
        match (r, k) {
            (Role::Eq, _) => Dm::Eq,
            (Role::Ord, 0) => Dm::Lt,
            (Role::Ord, _) => Dm::Le,
            (Role::Show, _) => Dm::Show,
        }
    }

    fn role(self) -> Role {
        match self {
            Dm::Eq => Role::Eq,
            Dm::Lt | Dm::Le => Role::Ord,
            Dm::Show => Role::Show,
        }
    }

    /// Its place among the methods of its trait.
    fn index(self) -> usize {
        match self {
            Dm::Le => 1,
            _ => 0,
        }
    }
}

/// The trait of the role `m`, whose dictionaries `dict_fn` makes.
fn trait_of(m: Role) -> R<Full> {
    role_trait(m).ok_or_else(|| format!("no trait has the role of {}", method_name(m)))
}

/// `p`, a type in a trait's variable 0, at the type `t`.
fn at_type(p: &Ty, t: &Ty) -> Ty {
    p.map_vars(&mut |k| if k == 0 { t.clone() } else { Ty::Var(k) })
}

fn method_name(m: Role) -> &'static str {
    match m {
        Role::Eq => "eq",
        Role::Ord => "ord",
        Role::Show => "show",
    }
}
