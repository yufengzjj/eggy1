//! The IR of a program written as Rust: a foreign type the Rust type its item declares (`num`
//! `u64`, `[X]` `std::vec::Vec<X>`), `X?` `Option`, another sum an `enum` of its own (carried
//! values in `Rc`), a tuple a tuple, a function value `rt::FnVal`; each
//! function an `fn` returning `Result<_, Error>`, its function parameters generic `&F: rt::Func`, its
//! parameters borrowed or taken as ownership marks them; a function argument a Rust closure
//! borrowing the locals of the run it is written in, with the number `Step::id` gives (`IdRule`);
//! global variables thread-local cells bound in `rt::scope`s, listed for the hosts' `on_start`; a function calling itself in tail position a `loop`. A built-in is
//! called by the Rust path its item declares (`crate::` the crate the code is built in) through
//! `rt::host`, its arguments and result made by `rt::Pass` and `rt::Back`, so the code fits any
//! Rust signature the language takes for the declaration.

use std::collections::{HashMap, HashSet};
use std::fmt::Write;
use tenon_lang::{Carrier, Full, Sym};
use tenon_lang::ir::*;

type R<T> = Result<T, String>;

/// The Rust module of the owned program `p`.
pub fn generate(p: &Program) -> R<String> {
    if p.stage != Stage::Owned {
        return Err("the program is not compiled to its owned form".into());
    }
    p.with_names(|| Gen::new(p).run())
}

/// Marks the place of a function's context parameter and of the context its calls pass, settled
/// once it is known which functions read it.
const CX_PARAM: char = '\u{1}';
const CX_ARG: char = '\u{2}';

struct Gen<'p> {
    p: &'p Program,
    enums: Vec<String>,
    enum_keys: HashMap<String, usize>,
    /// The Rust type of each type, and the parameter and result types of each function type.
    rtys: HashMap<Ty, String>,
    fn_rtys: HashMap<Ty, (String, String)>,
    dicts: HashMap<(Dm, String), String>,
    dict_queue: Vec<(Dm, Ty, String)>,
    dict_out: String,
    /// The type of the dictionary of each trait and Rust type a host function is given, and the
    /// type of a value with it (`tenon_lang::Apply`) and its result.
    dict_types: HashMap<(Full, String), String>,
    apply_types: HashMap<(Full, String), (String, String)>,
    takes_cx: Vec<bool>,
    /// For each function, the functions taking function parameters that it calls and that call it
    /// back, itself included where it calls itself: a function argument whose Rust type is made
    /// from the caller's type parameters is passed to them as `&dyn rt::Func`, so the instances
    /// rustc makes stay finitely many.
    cycles: Vec<HashSet<FnId>>,
}

/// How the Rust code holds a local.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Repr {
    /// A value of its own.
    Plain,
    /// A reference to the caller's value (a borrowed parameter).
    Borrowed,
    /// A `Cell` or `RefCell`: function arguments bind it.
    Cell,
    RefCell,
    /// A reference to an `rt::Func`: a function parameter.
    FnRef,
    /// A Rust closure, called directly.
    ByRef,
    /// `rt::Frozen`: a closure and the maker of its function value.
    Frozen,
    /// `rt::FnVal`.
    FnVal,
    /// `rt::FnArg`: a function parameter a self tail call gives new arguments.
    FnArg,
}

/// How a function takes a parameter in Rust.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Pass {
    Value,
    Ref,
    Fn,
}

impl<'p> Gen<'p> {
    fn new(p: &'p Program) -> Gen<'p> {
        Gen {
            p,
            enums: Vec::new(),
            enum_keys: HashMap::new(),
            rtys: HashMap::new(),
            fn_rtys: HashMap::new(),
            dicts: HashMap::new(),
            dict_queue: Vec::new(),
            dict_out: String::new(),
            dict_types: HashMap::new(),
            apply_types: HashMap::new(),
            takes_cx: vec![false; p.fns.len()],
            cycles: cycles(p),
        }
    }

    fn run(mut self) -> R<String> {
        let mut globals = String::new();
        for (i, g) in self.p.globals.iter().enumerate() {
            if g.ty == Ty::Nothing {
                continue;
            }
            let t = self.rty(&g.ty)?;
            let word = word(&g.ty);
            let (cell, init, read) = match word {
                true => ("rt::WordCell".to_string(), "rt::WordCell::new()".to_string(), "rt::Word::from_word(g.get())".to_string()),
                false => (format!("RefCell<Option<{t}>>"), "RefCell::new(None)".to_string(), format!("g.borrow().clone().expect(\"{} is read before it is bound\")", g.name)),
            };
            writeln!(globals, "thread_local! {{ static G{i}: {cell} = const {{ {init} }}; }}").unwrap();
            writeln!(globals, "fn g{i}() -> {t} {{ G{i}.with(|g| {read}) }}").unwrap();
            let set = match word {
                true => format!("fn set_g{i}(v: {t}) {{ rt::scope::set_word({i}, &G{i}, rt::Word::word(v)) }}"),
                false => format!(
                    "fn set_g{i}(v: {t}) {{ if rt::scope::keeps({i}) {{ let old = G{i}.with(|g| g.borrow_mut().take()); rt::scope::keep({i}, Box::new(move || G{i}.with(|g| *g.borrow_mut() = old))); }} G{i}.with(|g| *g.borrow_mut() = Some(v)); }}"
                ),
            };
            writeln!(globals, "{set}").unwrap();
        }
        let mut bodies = Vec::new();
        for (i, f) in self.p.fns.iter().enumerate() {
            let (text, cx) = self.function(f, Some(i as FnId))?;
            self.takes_cx[i] = cx;
            bodies.push(text);
        }
        let (main, main_cx) = self.function(&self.p.main, None)?;
        let value = match &self.p.value {
            None => "Ok(None)".to_string(),
            Some(_) => {
                let show = self.dict_fn(Dm::Show, &self.p.main.result)?;
                format!("Ok(Some({show}(cx, &v)?))")
            }
        };
        self.drain_dicts()?;
        let mut reset = String::new();
        for (i, g) in self.p.globals.iter().enumerate() {
            match (g.ty == Ty::Nothing, word(&g.ty)) {
                (true, _) => {}
                (false, true) => writeln!(reset, "    G{i}.with(|g| g.put(None));").unwrap(),
                (false, false) => writeln!(reset, "    G{i}.with(|g| *g.borrow_mut() = None);").unwrap(),
            }
        }
        for (i, l) in self.p.literals.iter().enumerate() {
            let t = self.rty(&l.ty)?;
            writeln!(globals, "thread_local! {{ static L{i}: RefCell<Option<{t}>> = const {{ RefCell::new(None) }}; }}").unwrap();
            writeln!(globals, "fn lit{i}() -> {t} {{ L{i}.with(|l| l.borrow().clone().expect(\"the literals are converted when the program starts\")) }}").unwrap();
            let host = l.callee.host.as_ref().ok_or_else(|| format!("the built-in {} without a Rust function", l.callee.name))?;
            let text = format!("{:?}", l.text.to_string());
            let call = match &host.sig {
                Some(s) if !s.takes_cx => format!("rt::Wrap({}({text})).ok()?", host.path),
                _ => format!("rt::Wrap(rt::host(cx, {}, ({text},))).ok()?", host.path),
            };
            writeln!(reset, "    let v: {t} = {};
    L{i}.with(|l| *l.borrow_mut() = Some(v));", back_expr(&l.ty, &call)).unwrap();
        }
        let mut read = Vec::new();
        for (i, g) in self.p.globals.iter().enumerate() {
            if g.ty == Ty::Nothing {
                continue;
            }
            if word(&g.ty) {
                read.push(format!("({:?}, {:?}, rt::global({i}, &G{i}))", g.name.module().as_str(), g.name.name().as_str()));
                continue;
            }
            let mut s = Shapes::default();
            let root = s.build(&g.ty, &mut Vec::new())?;
            if s.has_fn(root) {
                continue;
            }
            let t = self.rty(&g.ty)?;
            writeln!(globals, "fn value_g{i}() -> tenon_lang::Value {{ rt::Conv::value(&g{i}()) }}").unwrap();
            writeln!(globals, "fn bind_g{i}(v: tenon_lang::Value) {{ set_g{i}(<{t} as rt::Conv>::of(&v)) }}").unwrap();
            read.push(format!("({:?}, {:?}, rt::global_value({i}, value_g{i}, bind_g{i}))", g.name.module().as_str(), g.name.name().as_str()));
        }
        writeln!(globals, "/// The global variables hosts read, by full name.\npub static GLOBALS: rt::Globals<{}> = rt::Globals::new([{}]);", read.len(), read.join(", ")).unwrap();
        writeln!(globals, "/// The global variable of full name `full` that hosts read, as `Start::global` gives it.\npub fn global(full: tenon_lang::Full) -> Option<tenon_lang::Global> {{\n    GLOBALS.get(full)\n}}\n").unwrap();
        globals.push_str(&self.settings()?);
        let mut out = String::new();
        out.push_str("use tenon_lang::rt::{self, Func, Plain};\nuse tenon_lang::{Cx, Error};\nuse std::cell::{Cell, RefCell};\nuse std::rc::Rc;\nuse std::sync::Arc;\n\n");
        for e in &self.enums {
            out.push_str(e);
        }
        out.push_str(&globals);
        out.push_str(&self.dict_out);
        for b in bodies {
            out.push_str(&b);
        }
        out.push_str(&main);
        let main_arg = if main_cx { "cx, " } else { "" };
        writeln!(out, "pub fn run(cx: &Cx) -> Result<Option<String>, Error> {{\n    run_with(cx, &Settings::default())\n}}\n").unwrap();
        writeln!(out, "/// `run` with the values of `settings` in place of the right sides of their variables' definitions.\npub fn run_with(cx: &Cx, settings: &Settings) -> Result<Option<String>, Error> {{\n{reset}    let _scope = rt::scope::Scope::open();\n    rt::start(&GLOBALS);\n    let v = top({main_arg}settings)?;\n    {value}\n}}").unwrap();
        Ok(self.settle(out))
    }

    /// `Settings`: a value of its own for each global variable of a type carried by `word`,
    /// `float` or `str`, which its definition binds in place of its right side's.
    fn settings(&mut self) -> R<String> {
        let (mut fields, mut words, mut floats, mut strs) = (String::new(), String::new(), String::new(), String::new());
        for (i, g) in self.p.globals.iter().enumerate() {
            let (arms, v) = match g.ty.carrier() {
                Some(Carrier::Word) => (&mut words, "rt::Word::from_word(v)"),
                Some(Carrier::Float) => (&mut floats, "rt::Float::from_float(v)"),
                Some(Carrier::Str) => (&mut strs, "v.into()"),
                _ => continue,
            };
            let t = self.rty(&g.ty)?;
            writeln!(fields, "    g{i}: Option<{t}>,").unwrap();
            writeln!(arms, "            {:?} => self.g{i} = Some({v}),", g.name.to_string()).unwrap();
        }
        let set = |kind: &str, t: &str, arms: &str| {
            format!("    /// Gives the variable of full name `name`, of a type carried by {kind}, the value `v`; false where the program has none.\n    pub fn set_{kind}(&mut self, name: &str, v: {t}) -> bool {{\n        match name {{\n{arms}            _ => return false,\n        }}\n        true\n    }}\n")
        };
        Ok(format!(
            "/// Values that the definitions of global variables bind in place of their right sides.\n#[derive(Clone, Default)]\npub struct Settings {{\n{fields}}}\n\nimpl Settings {{\n{}{}{}}}\n\n",
            set("word", "u64", &words),
            set("float", "f64", &floats),
            set("str", "&str", &strs)
        ))
    }

    /// `text` with the context parameters and arguments put where the functions read it.
    fn settle(&self, text: String) -> String {
        let mut out = String::with_capacity(text.len());
        let mut rest = text.as_str();
        while let Some(k) = rest.find([CX_PARAM, CX_ARG]) {
            out.push_str(&rest[..k]);
            let mark = rest[k..].chars().next().unwrap();
            let tail = &rest[k + mark.len_utf8()..];
            let end = tail.find(mark).expect("a closed mark");
            let f: usize = tail[..end].parse().expect("a function number");
            if self.takes_cx[f] {
                out.push_str(if mark == CX_PARAM { "cx: &Cx, " } else { "cx, " });
            }
            rest = &tail[end + mark.len_utf8()..];
        }
        out.push_str(rest);
        out
    }

    // Types.

    /// The Rust type of `t`: a sum is the `enum` of its shape, the same for every way the type
    /// is written (a recursive sum unfolded or not).
    fn rty(&mut self, t: &Ty) -> R<String> {
        if let Some(r) = self.rtys.get(t) {
            return Ok(r.clone());
        }
        let mut g = Shapes::default();
        let root = g.build(t, &mut Vec::new())?;
        g.minimize();
        let r = self.render(&g, root)?;
        self.rtys.insert(t.clone(), r.clone());
        Ok(r)
    }

    /// The parameter and result types of a function type: one parameter as it is, several as a tuple.
    fn fn_parts(&mut self, t: &Ty) -> R<(String, String)> {
        if let Some(r) = self.fn_rtys.get(t) {
            return Ok(r.clone());
        }
        let mut g = Shapes::default();
        let root = g.build(t, &mut Vec::new())?;
        g.minimize();
        let r = match &g.nodes[root] {
            Node::Fn(ps, r) => {
                let (ps, r) = (ps.clone(), *r);
                (self.params(&g, &ps)?, self.render(&g, r)?)
            }
            _ => return Err(format!("{} is no function type", ty_text(t))),
        };
        self.fn_rtys.insert(t.clone(), r.clone());
        Ok(r)
    }

    fn params(&mut self, g: &Shapes, ps: &[usize]) -> R<String> {
        match ps.len() {
            1 => self.render(g, ps[0]),
            _ => {
                let mut s = String::from("(");
                for p in ps {
                    s += &self.render(g, *p)?;
                    s += ", ";
                }
                Ok(s + ")")
            }
        }
    }

    fn render(&mut self, g: &Shapes, n: usize) -> R<String> {
        if tenon_lang::rt::stack_low() {
            return tenon_lang::rt::on_new_stack(|| self.render(g, n));
        }
        Ok(match &g.nodes[n] {
            Node::Nothing => "()".into(),
            Node::Foreign(t, ks) => {
                let ks = ks.clone();
                let mut args = Vec::new();
                for k in ks {
                    args.push(self.render(g, k)?);
                }
                foreign_path(t, &args).ok_or_else(|| format!("the foreign type {} without a Rust path", ty_text(t)))?
            }
            Node::Tuple(ts) => {
                if ts.len() > 12 {
                    return Err(format!("a tuple of {} positions", ts.len()));
                }
                let mut s = String::from("(");
                for x in ts {
                    s += &self.render(g, *x)?;
                    s += ", ";
                }
                s + ")"
            }
            Node::Fn(ps, r) => {
                let (ps, r) = (ps.clone(), *r);
                format!("rt::FnVal<{}, {}>", self.params(g, &ps)?, self.render(g, r)?)
            }
            Node::Sum(tags) if is_opt(tags) => {
                let v = tags.iter().find_map(|(_, c)| *c).expect("a carried value");
                format!("Option<{}>", self.render(g, v)?)
            }
            Node::Sum(tags) => {
                let key = g.key(n);
                if let Some(i) = self.enum_keys.get(&key) {
                    return Ok(format!("S{i}"));
                }
                let i = self.enums.len();
                let name = format!("S{i}");
                self.enums.push(String::new());
                self.enum_keys.insert(key, i);
                let tags = tags.clone();
                let mut def = format!("#[derive(Clone)]\npub enum {name} {{\n");
                let mut same = String::new();
                for (k, (_, c)) in tags.iter().enumerate() {
                    match c {
                        None => {
                            writeln!(def, "    V{k},").unwrap();
                            writeln!(same, "            ({name}::V{k}, {name}::V{k}) => true,").unwrap();
                        }
                        Some(c) => {
                            let ct = self.render(g, *c)?;
                            writeln!(def, "    V{k}(rt::Carried<{ct}>),").unwrap();
                            writeln!(same, "            ({name}::V{k}(a), {name}::V{k}(b)) => rt::Same::same(a, b),").unwrap();
                        }
                    }
                }
                def += "}\n\n";
                write!(def, "impl rt::Same for {name} {{\n    fn same(&self, o: &{name}) -> bool {{\n        match (self, o) {{\n{same}            _ => false,\n        }}\n    }}\n}}\n\n").unwrap();
                if !g.has_fn(n) {
                    let (mut value, mut of) = (String::new(), String::new());
                    for (k, (_, c)) in tags.iter().enumerate() {
                        match c {
                            None => {
                                writeln!(value, "            {name}::V{k} => rt::sum_value({name}_TAGS.get({k}), None),").unwrap();
                                writeln!(of, "            (Some({k}), None) => {name}::V{k},").unwrap();
                            }
                            Some(_) => {
                                writeln!(value, "            {name}::V{k}(x) => rt::sum_value({name}_TAGS.get({k}), Some(rt::Conv::value(x))),").unwrap();
                                writeln!(of, "            (Some({k}), Some(x)) => {name}::V{k}(rt::Conv::of(x)),").unwrap();
                            }
                        }
                    }
                    let names: Vec<String> = tags.iter().map(|(t, _)| format!("{:?}", t.as_str())).collect();
                    write!(
                        def,
                        "static {name}_TAGS: rt::Tags<{}> = rt::Tags::new([{}]);

    impl rt::Conv for {name} {{
        fn value(&self) -> tenon_lang::Value {{
        match self {{
    {value}        }}
        }}
        fn of(v: &tenon_lang::Value) -> {name} {{
        let (t, c) = rt::sum_parts(v);
        match ({name}_TAGS.at(t), c) {{
    {of}            _ => unreachable!(\"a value of the sum, which the check gives\"),
        }}
        }}
    }}

    ",
                        tags.len(),
                        names.join(", ")
                    )
                    .unwrap();
                }
                self.enums[i] = def;
                name
            }
            Node::Pending => return Err("a recursive sum without its tags".into()),
        })
    }

    // Dictionaries: eq, ord and show of a type, each a function.

    fn dict_fn(&mut self, m: Dm, t: &Ty) -> R<String> {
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

    fn drain_dicts(&mut self) -> R<()> {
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
    fn dict_type(&mut self, tr: Full, t: &Ty) -> R<String> {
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
                    format!("rt::Wrap(rt::host(cx, {}, ({},))).ok()?", host_path(full)?, args.join(", "))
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
    fn apply_type(&mut self, tr: Full, t: &Ty) -> R<(String, String)> {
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
            let mut vars = HashMap::new();
            matches_ty(&head, t, &mut vars);
            let mut args = Vec::new();
            for (v, w) in &decl.wheres {
                let at = vars.get(v).ok_or_else(|| format!("{full} without the type of its constraint"))?;
                args.push(format!("&{}", self.dict_type(w.full_name(), at)?));
            }
            match m {
                Dm::Show => args.push("rt::Pass::pass(x)".into()),
                _ => args.extend(["rt::Pass::pass(a)".to_string(), "rt::Pass::pass(b)".to_string()]),
            }
            let call = format!("rt::Wrap(rt::host(cx, {path}, ({},))).ok()?", args.join(", "));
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

    // Functions.

    fn pass_of(&self, g: &FnDef, q: &Param) -> Pass {
        let t = &g.local(q.local).ty;
        match q.kind {
            ParamKind::Fn => Pass::Fn,
            ParamKind::Value if word(t) || q.own == Own::Take || g.loops => Pass::Value,
            ParamKind::Value => Pass::Ref,
        }
    }

    /// The Rust function of `f`, `me` its number (none for the top level), and whether it reads
    /// the run's context.
    fn function(&mut self, f: &'p FnDef, me: Option<FnId>) -> R<(String, bool)> {
        let mut fc = Fc::new(self, f)?;
        fc.me = me;
        let mut sig = String::new();
        let mut generics = Vec::new();
        for q in &f.params {
            let t = &f.local(q.local).ty;
            let ty = match self.pass_of(f, q) {
                Pass::Fn => {
                    let (a, b) = self.fn_parts(t)?;
                    generics.push(format!("F{}: rt::Func<{a}, {b}> + ?Sized", q.local));
                    format!("&F{}", q.local)
                }
                Pass::Value => self.rty(t)?,
                Pass::Ref => format!("&{}", self.rty(t)?),
            };
            let m = if f.loops { "mut " } else { "" };
            write!(sig, "{m}l{}: {ty}, ", q.local).unwrap();
        }
        if let Some(l) = f.input {
            let m = if f.loops { "mut " } else { "" };
            write!(sig, "{m}l{l}: {}, ", self.rty(&f.local(l).ty)?).unwrap();
        }
        let result = self.rty(&f.result)?;
        let mut body = String::new();
        if f.scope && me.is_some() {
            body += "let _scope = rt::scope::Scope::open();\n";
        }
        for (k, q) in f.params.iter().enumerate() {
            if q.kind == ParamKind::Fn && me.is_some_and(|i| gives_new(&f.body, i, k, q.local)) {
                fc.repr[q.local as usize] = Repr::FnArg;
                let (a, b) = self.fn_parts(&f.local(q.local).ty)?;
                writeln!(body, "let mut l{0}: rt::FnArg<'_, F{0}, {a}, {b}> = rt::FnArg::Given(l{0});", q.local).unwrap();
            }
        }
        for q in &f.params {
            fc.declared.last_mut().unwrap().insert(q.local);
        }
        if let Some(l) = f.input {
            fc.declared.last_mut().unwrap().insert(l);
        }
        let (stmts, ret) = fc.block_parts(self, &f.body)?;
        match f.loops {
            true => write!(body, "'top: loop {{\n{stmts}break 'top Ok({ret});\n}}\n").unwrap(),
            false => write!(body, "{stmts}Ok({ret})\n").unwrap(),
        }
        let name = match me {
            Some(i) => format!("f{i}"),
            None => "top".into(),
        };
        let cx_param = match me {
            Some(i) => format!("{CX_PARAM}{i}{CX_PARAM}"),
            None if fc.used_cx => "cx: &Cx, settings: &Settings, ".into(),
            None => "settings: &Settings, ".into(),
        };
        let generics = match generics.is_empty() {
            true => String::new(),
            false => format!("<{}>", generics.join(", ")),
        };
        let text = format!("fn {name}{generics}({cx_param}{sig}) -> Result<{result}, Error> {{\n{body}}}\n\n");
        Ok((text, fc.used_cx))
    }
}

/// What the code of one function needs while it is written.
struct Fc<'f> {
    f: &'f FnDef,
    /// The number of the function, none for the top level.
    me: Option<FnId>,
    /// The type of each literal of the program.
    lit_tys: Vec<Ty>,
    repr: Vec<Repr>,
    used_cx: bool,
    closure_depth: u32,
    declared: Vec<HashSet<LocalId>>,
    inline_tail: HashMap<LocalId, &'f Closure>,
    /// The function values applied where they are made, written in place.
    inline_apply: HashMap<LocalId, &'f Closure>,
    /// The scope guards opened in the body of the function since its loop started.
    guards: Vec<String>,
    fresh: u32,
    moves: Vec<LocalId>,
    uses: HashMap<LocalId, u32>,
    /// Every closure of the function by the local it is bound to.
    all: HashMap<LocalId, &'f Closure>,
    /// The code written so far in the run under way has bound a local variable, so a function
    /// argument written there is not bare (`IdRule::IfBare`).
    bound_var: bool,
    /// `bound_var` where each closure of a step was made, by its address.
    made_at: HashMap<usize, bool>,
}

impl<'f> Fc<'f> {
    fn atom_ty(&self, a: &Atom) -> Ty {
        match a {
            Atom::Local(l) => self.f.local(*l).ty.clone(),
            Atom::Word(_, t) | Atom::Float(_, t) => t.clone(),
            Atom::Lit(i) => self.lit_tys[*i as usize].clone(),
            Atom::Nothing => Ty::Nothing,
        }
    }

    fn new(g: &mut Gen, f: &'f FnDef) -> R<Fc<'f>> {
        let mut repr = vec![Repr::Plain; f.locals.len()];
        for (i, l) in f.locals.iter().enumerate() {
            repr[i] = match (&l.ty, l.shared) {
                (Ty::Fn(..), _) => Repr::FnVal,
                (t, true) if word(t) => Repr::Cell,
                (_, true) => Repr::RefCell,
                _ => Repr::Plain,
            };
        }
        for q in &f.params {
            repr[q.local as usize] = match g.pass_of(f, q) {
                Pass::Fn => Repr::FnRef,
                Pass::Ref => Repr::Borrowed,
                Pass::Value => Repr::Plain,
            };
        }
        let mut fc = Fc {
            f,
            me: None,
            lit_tys: g.p.literals.iter().map(|l| l.ty.clone()).collect(),
            repr,
            used_cx: false,
            closure_depth: 0,
            declared: vec![HashSet::new()],
            inline_tail: HashMap::new(),
            inline_apply: HashMap::new(),
            guards: Vec::new(),
            fresh: 0,
            moves: Vec::new(),
            uses: HashMap::new(),
            all: HashMap::new(),
            bound_var: false,
            made_at: HashMap::new(),
        };
        let mut lets = Vec::new();
        walk_closures(&f.body, &mut lets);
        fc.all = lets.into_iter().collect();
        fc.closures(&f.body);
        Ok(fc)
    }

    /// Decides how each closure of `b` is held: called by the code (`ByRef`), inlined where a
    /// `@tail` parameter takes it, or `Frozen` where a function takes it or a function value
    /// copies it.
    fn closures(&mut self, b: &'f Block) {
        if tenon_lang::rt::stack_low() {
            return tenon_lang::rt::on_new_stack(|| self.closures(b));
        }
        let mut uses: HashMap<LocalId, Vec<Use>> = HashMap::new();
        let mut inner: HashMap<LocalId, Vec<LocalId>> = HashMap::new();
        collect_uses(b, &mut uses, &mut inner);
        let mut lets: Vec<(LocalId, &'f Closure)> = Vec::new();
        walk_closures(b, &mut lets);
        for (l, c) in lets {
            if c.kind != ClosureKind::ByRef {
                continue;
            }
            let us = uses.get(&l).cloned().unwrap_or_default();
            if us.len() == 1 && us[0] == Use::Tail {
                self.inline_tail.insert(l, c);
                continue;
            }
            self.repr[l as usize] = match us.iter().all(|u| matches!(u, Use::Builtin | Use::Apply)) {
                true => Repr::ByRef,
                false => Repr::Frozen,
            };
        }
        // A closure a frozen one calls is frozen too: a function value copies what it reads.
        let mut changed = true;
        while changed {
            changed = false;
            for (c, ls) in &inner {
                if self.repr[*c as usize] != Repr::Frozen {
                    continue;
                }
                for l in ls {
                    if self.repr[*l as usize] == Repr::ByRef && self.all.get(l).is_some_and(|k| k.kind == ClosureKind::ByRef) {
                        self.repr[*l as usize] = Repr::Frozen;
                        changed = true;
                    }
                }
            }
        }
        let mut blocks = Vec::new();
        all_blocks(b, &mut blocks);
        for blk in blocks {
            for (i, st) in blk.stmts.iter().enumerate() {
                let StmtKind::Let(l, Rhs::Closure(c)) = &st.kind else { continue };
                if c.kind != ClosureKind::Copy || !uses.get(l).is_some_and(|u| u.len() == 1) {
                    continue;
                }
                for later in &blk.stmts[i + 1..] {
                    if let StmtKind::Let(_, Rhs::Apply(a)) = &later.kind
                        && a.f == Atom::Local(*l)
                    {
                        if a.args.len() + usize::from(a.last.is_some()) >= c.params.len() {
                            self.inline_apply.insert(*l, c);
                        }
                        break;
                    }
                    if c.captures.iter().any(|(o, _)| stmt_binds(later, *o)) {
                        break;
                    }
                }
            }
        }
    }

    fn name(&self, l: LocalId) -> String {
        format!("l{l}")
    }

    /// The number the function argument or value `a` holds tells itself apart by in memo keys
    /// (`Step::id`), as a Rust expression of `Option<u64>`.
    fn id_of(&self, a: &Atom) -> R<String> {
        let Atom::Local(l) = a else { return Ok("None".into()) };
        match self.repr[*l as usize] {
            Repr::FnRef | Repr::FnVal | Repr::Frozen | Repr::FnArg => Ok(format!("{}.id()", self.name(*l))),
            _ => match self.all.get(l) {
                Some(c) => self.rule_id(c),
                None => Err(format!("the number of {} held as {:?}", self.name(*l), self.repr[*l as usize])),
            },
        }
    }

    /// `bound_var` where the closure of a step `c` was made.
    fn bound_at(&self, c: &Closure) -> bool {
        self.made_at.get(&(std::ptr::from_ref(c) as usize)).copied().unwrap_or(self.bound_var)
    }

    /// The number of the closure `c` made here (`IdRule`).
    fn rule_id(&self, c: &Closure) -> R<String> {
        Ok(match c.id {
            IdRule::None => "None".into(),
            IdRule::Fixed(n) => format!("Some({n})"),
            IdRule::IfBare(n) => match c.kind {
                ClosureKind::ByRef if !self.bound_at(c) => format!("Some({n})"),
                ClosureKind::Copy if c.captures.is_empty() => format!("Some({n})"),
                _ => "None".into(),
            },
            IdRule::Same(x) => self.id_of(&Atom::Local(x))?,
        })
    }

    fn cx(&mut self) -> &'static str {
        if self.closure_depth == 0 {
            self.used_cx = true;
        }
        "cx"
    }

    fn fresh(&mut self, base: &str) -> String {
        self.fresh += 1;
        format!("{base}{}", self.fresh)
    }

    fn is_declared(&self, l: LocalId) -> bool {
        self.declared.iter().any(|s| s.contains(&l))
    }

    // Atoms.

    /// The value of `a`, moved where this statement reads it for the last time and once.
    fn read(&mut self, _g: &mut Gen, a: &Atom) -> R<String> {
        Ok(match a {
            Atom::Word(n, t) => match _g.rty(t)?.as_str() {
                "u64" => format!("{n}u64"),
                r => format!("<{r} as rt::Word>::from_word({n}u64)"),
            },
            Atom::Float(x, t) => match _g.rty(t)?.as_str() {
                "f64" => format!("{x:?}f64"),
                r => format!("<{r} as rt::Float>::from_float({x:?}f64)"),
            },
            Atom::Lit(i) => format!("lit{i}()"),
            Atom::Nothing => "()".into(),
            Atom::Local(l) => {
                let n = self.name(*l);
                let ty = &self.f.local(*l).ty;
                match self.repr[*l as usize] {
                    Repr::Plain if word(ty) || *ty == Ty::Nothing => n,
                    Repr::Plain if self.moves.contains(l) && self.uses.get(l).copied().unwrap_or(0) <= 1 => n,
                    Repr::Plain | Repr::Borrowed => format!("{n}.clone()"),
                    Repr::Cell => format!("{n}.get()"),
                    Repr::RefCell => format!("{n}.borrow().clone()"),
                    Repr::FnVal => format!("{n}.clone()"),
                    Repr::FnRef | Repr::Frozen | Repr::FnArg => format!("{n}.freeze()"),
                    Repr::ByRef => return Err(format!("the closure {n} read as a value")),
                }
            }
        })
    }

    /// A reference to the value of `a`.
    fn refer(&mut self, g: &mut Gen, a: &Atom) -> R<String> {
        Ok(match a {
            Atom::Local(l) => {
                let n = self.name(*l);
                match self.repr[*l as usize] {
                    Repr::Plain | Repr::FnVal | Repr::Frozen | Repr::FnArg => format!("&{n}"),
                    Repr::Borrowed | Repr::FnRef => n,
                    Repr::Cell => format!("&{n}.get()"),
                    Repr::RefCell => format!("&{n}.borrow().clone()"),
                    Repr::ByRef => return Err(format!("the closure {n} read as a value")),
                }
            }
            a => format!("&{}", self.read(g, a)?),
        })
    }

    /// The call of the function `a` on `x`.
    fn call_fn(&mut self, a: &Atom, x: &str) -> R<String> {
        let Atom::Local(l) = a else { return Err("a call of no function".into()) };
        let n = self.name(*l);
        let cx = self.cx();
        Ok(match self.repr[*l as usize] {
            Repr::ByRef => format!("{n}({cx}, {x})"),
            Repr::FnRef | Repr::Frozen | Repr::FnVal | Repr::FnArg => format!("{n}.call({cx}, {x})"),
            r => return Err(format!("a call of {n} held as {r:?}")),
        })
    }

    /// `a` as the argument of a function parameter, `&dyn rt::Func` where `erase` and its Rust
    /// type is made from the type parameters of the function written.
    fn fn_arg(&mut self, g: &mut Gen, a: &Atom, erase: bool) -> R<String> {
        let Atom::Local(l) = a else { return Err("a function argument that is no local".into()) };
        let n = self.name(*l);
        Ok(match self.repr[*l as usize] {
            Repr::FnRef => n,
            Repr::FnVal => format!("&{n}"),
            Repr::Frozen | Repr::FnArg if erase => {
                let (pa, pr) = g.fn_parts(&self.f.local(*l).ty)?;
                format!("&{n} as &dyn rt::Func<{pa}, {pr}>")
            }
            Repr::Frozen | Repr::FnArg => format!("&{n}"),
            r => return Err(format!("the function argument {n} held as {r:?}")),
        })
    }

    /// Binds `l` to the value `v` in the current Rust scope: a `let` where it is new, else an
    /// assignment.
    fn bind(&mut self, g: &mut Gen, l: LocalId, v: &str, out: &mut String) -> R<()> {
        if self.f.local(l).kind == LocalKind::Var {
            self.bound_var = true;
        }
        let n = self.name(l);
        let ty = self.f.local(l).ty.clone();
        if self.is_declared(l) {
            match self.repr[l as usize] {
                Repr::Cell => writeln!(out, "{n}.set({v});").unwrap(),
                Repr::RefCell => writeln!(out, "*{n}.borrow_mut() = {v};").unwrap(),
                _ => writeln!(out, "{n} = {v};").unwrap(),
            }
            return Ok(());
        }
        self.declared.last_mut().unwrap().insert(l);
        let rt = self.local_ty(g, l, &ty)?;
        match self.repr[l as usize] {
            Repr::Cell => writeln!(out, "let {n}: Cell<{rt}> = Cell::new({v});").unwrap(),
            Repr::RefCell => writeln!(out, "let {n}: RefCell<{rt}> = RefCell::new({v});").unwrap(),
            Repr::FnRef => writeln!(out, "let {n}: {rt} = {v};").unwrap(),
            _ => writeln!(out, "let mut {n}: {rt} = {v};").unwrap(),
        }
        Ok(())
    }

    fn local_ty(&mut self, g: &mut Gen, l: LocalId, ty: &Ty) -> R<String> {
        match self.repr[l as usize] {
            Repr::FnRef => {
                let (a, b) = g.fn_parts(ty)?;
                Ok(format!("&dyn rt::Func<{a}, {b}>"))
            }
            _ => g.rty(ty),
        }
    }

    // Blocks and statements.

    /// The statements of `b` and the expression of its value.
    fn block_parts(&mut self, g: &mut Gen, b: &'f Block) -> R<(String, String)> {
        if tenon_lang::rt::stack_low() {
            return tenon_lang::rt::on_new_stack(|| self.block_parts(g, b));
        }
        let mut out = String::new();
        for s in &b.stmts {
            self.stmt(g, s, &mut out)?;
        }
        self.moves.clear();
        self.uses.clear();
        if let Atom::Local(l) = b.ret
            && self.repr[l as usize] == Repr::Plain
            && self.declared.last().is_some_and(|d| d.contains(&l))
        {
            self.moves.push(l);
        }
        let ret = self.read(g, &b.ret)?;
        Ok((out, ret))
    }

    /// `b` as a Rust block expression, its locals its own.
    fn block_expr(&mut self, g: &mut Gen, b: &'f Block) -> R<String> {
        self.declared.push(HashSet::new());
        let r = self.block_parts(g, b);
        self.declared.pop();
        let (stmts, ret) = r?;
        Ok(format!("{{\n{stmts}{ret}\n}}"))
    }

    fn stmt(&mut self, g: &mut Gen, s: &'f Stmt, out: &mut String) -> R<()> {
        if tenon_lang::rt::stack_low() {
            return tenon_lang::rt::on_new_stack(|| self.stmt(g, s, out));
        }
        self.moves = s.moves.clone();
        self.uses.clear();
        count_atoms(s, &mut self.uses);
        match &s.kind {
            StmtKind::Let(l, r) => {
                if self.inline_tail.contains_key(l) || self.inline_apply.contains_key(l) {
                    return Ok(());
                }
                if let Rhs::Scope(b) = r {
                    let guard = self.fresh("scope");
                    writeln!(out, "let {guard} = rt::scope::Scope::open();").unwrap();
                    self.guards.push(guard.clone());
                    for st in &b.stmts {
                        self.stmt(g, st, out)?;
                    }
                    self.moves.clear();
                    self.uses.clear();
                    let v = self.read(g, &b.ret)?;
                    let tmp = self.fresh("v");
                    writeln!(out, "let {tmp} = {v};\ndrop({guard});").unwrap();
                    self.guards.pop();
                    return self.bind(g, *l, &tmp, out);
                }
                if let Rhs::Closure(c) = r
                    && c.kind == ClosureKind::ByRef
                {
                    let e = self.by_ref(g, *l, c)?;
                    let n = self.name(*l);
                    self.declared.last_mut().unwrap().insert(*l);
                    writeln!(out, "let {n} = {e};").unwrap();
                    return Ok(());
                }
                let ty = self.f.local(*l).ty.clone();
                let e = self.rhs(g, r, &ty)?;
                self.bind(g, *l, &e, out)
            }
            StmtKind::Do(Rhs::Define(gl, b)) => {
                let v = self.block_expr(g, b)?;
                let t = &g.p.globals[*gl as usize].ty;
                match matches!(t.carrier(), Some(Carrier::Word | Carrier::Float | Carrier::Str)) {
                    true => writeln!(out, "set_g{gl}(match &settings.g{gl} {{\nSome(v) => v.clone(),\nNone => {v}\n}});").unwrap(),
                    false => writeln!(out, "set_g{gl}({v});").unwrap(),
                }
                Ok(())
            }
            StmtKind::Do(r) => {
                let e = self.rhs(g, r, &Ty::Nothing)?;
                writeln!(out, "let _ = {e};").unwrap();
                Ok(())
            }
            StmtKind::SetGlobal(gl, a) => {
                let v = self.read(g, a)?;
                writeln!(out, "set_g{gl}({v});").unwrap();
                Ok(())
            }
            StmtKind::Unpack(ls, a) => {
                let v = self.read(g, a)?;
                let tmp = self.fresh("t");
                writeln!(out, "let {tmp} = {v};").unwrap();
                for (k, l) in ls.iter().enumerate() {
                    if let Some(l) = l {
                        self.bind(g, *l, &format!("{tmp}.{k}"), out)?;
                    }
                }
                Ok(())
            }
        }
    }

    /// The expression of `r`, a value of type `ty`.
    fn rhs(&mut self, g: &mut Gen, r: &'f Rhs, ty: &Ty) -> R<String> {
        Ok(match r {
            Rhs::Atom(a) => match a {
                Atom::Local(l) if matches!(self.f.local(*l).ty, Ty::Fn(..)) => match self.repr[*l as usize] {
                    Repr::FnVal => format!("{}.clone()", self.name(*l)),
                    _ => format!("{}.freeze()", self.name(*l)),
                },
                a => self.read(g, a)?,
            },
            Rhs::Global(i) => format!("g{i}()"),
            Rhs::Call(c) => self.call(g, c)?,
            Rhs::Builtin(b) => self.builtin(g, b, ty)?,
            Rhs::Same(a, b) => {
                let a = self.refer(g, a)?;
                let b = self.refer(g, b)?;
                format!("(rt::Same::same({a}, {b}) as u64)")
            }
            Rhs::Method(m) => self.method(g, m, ty)?,
            Rhs::Case(c) => self.case(g, c)?,
            Rhs::Tag(t) => {
                let tt = ty.clone();
                match tt.opt_of() {
                    Some(_) => match &t.value {
                        Some(v) => format!("Some({})", self.read(g, v)?),
                        None => "None".into(),
                    },
                    None => {
                        let name = g.rty(&tt)?;
                        let s = sum_of(&tt).ok_or("a tag of no sum")?;
                        let k = s.tags.iter().position(|(n, _)| **n == *t.name).ok_or("a tag the sum lacks")?;
                        match &t.value {
                            Some(v) => format!("{name}::V{k}(rt::Carried::new({}))", self.read(g, v)?),
                            None => format!("{name}::V{k}"),
                        }
                    }
                }
            }
            Rhs::Tuple(xs) => {
                let mut s = String::from("(");
                for x in xs {
                    s += &self.read(g, x)?;
                    s += ", ";
                }
                s + ")"
            }
            Rhs::Closure(c) => self.copy_closure(g, c, ty)?,
            Rhs::Apply(a) => self.apply(g, a, ty)?,
            Rhs::Freeze(a) => match a {
                Atom::Local(l) if self.repr[*l as usize] == Repr::FnVal => format!("{}.clone()", self.name(*l)),
                Atom::Local(l) => format!("{}.freeze()", self.name(*l)),
                _ => return Err("a freeze of no local".into()),
            },
            Rhs::Then(a, c) => {
                let f = match a {
                    Atom::Local(l) if self.repr[*l as usize] == Repr::FnVal => format!("{}.clone()", self.name(*l)),
                    Atom::Local(l) => format!("{}.freeze()", self.name(*l)),
                    _ => return Err("a conversion of no function".into()),
                };
                let (pa, _) = g.fn_parts(&self.f.local(local(a)?).ty)?;
                let (_, pr) = g.fn_parts(ty)?;
                self.closure_depth += 1;
                let rin = params_of(&self.f.local(local(a)?).ty).1.clone();
                let conv = self.conv_expr(g, c, "r", &rin, params_of(ty).1);
                self.closure_depth -= 1;
                let conv = conv?;
                format!("{{ let f = {f}; rt::FnVal::new(f.name(), f.id(), move |cx: &Cx, x: {pa}| -> Result<{pr}, Error> {{ let r = f.call(cx, x)?; Ok({conv}) }}) }}")
            }
            Rhs::Convert(c, a) => {
                let v = self.read(g, a)?;
                let tmp = self.fresh("c");
                let e = self.conv_expr(g, c, &tmp, &self.atom_ty(a), ty)?;
                format!("{{ let {tmp} = {v}; {e} }}")
            }
            Rhs::Scope(_) => return Err("a scope outside a binding".into()),
            Rhs::Define(..) => return Err("a definition inside an expression".into()),
        })
    }

    /// The conversion `c` of the value the Rust expression `v` gives, a value of `in_ty`, to a
    /// value of `out`.
    fn conv_expr(&mut self, g: &mut Gen, c: &Conv, v: &str, in_ty: &Ty, out: &Ty) -> R<String> {
        match c {
            Conv::Fn { f, .. } => {
                let h = g.p.function(*f);
                let short = short_name(&h.name);
                let mut args = Vec::new();
                for q in &h.params {
                    args.push(match g.pass_of(h, q) {
                        Pass::Ref => format!("&{v}"),
                        Pass::Value => v.to_string(),
                        Pass::Fn => return Err("a conversion of a function".into()),
                    });
                }
                if h.input.is_some() {
                    args.push(v.to_string());
                }
                let cx = self.cx();
                Ok(format!("rt::deeper({cx}, {short:?}, || f{f}({CX_ARG}{f}{CX_ARG}{}))?", args.join(", ")))
            }
            Conv::Builtin { callee, .. } if callee.host.is_none() => {
                let tag = callee.name.name();
                match out.opt_of() {
                    Some(_) if tag == "some" => Ok(format!("Some({v})")),
                    _ => {
                        let name = g.rty(out)?;
                        let s = sum_of(out).ok_or_else(|| format!("the built-in {} without a Rust function", callee.name))?;
                        let k = s.tags.iter().position(|(n, c)| **n == *tag && c.is_some()).ok_or_else(|| format!("the built-in {} without a Rust function", callee.name))?;
                        Ok(format!("{name}::V{k}(rt::Carried::new({v}))"))
                    }
                }
            }
            Conv::Builtin { callee, .. } => {
                let b = BuiltinCall { callee: callee.clone(), types: Vec::new(), dicts: Vec::new(), args: Vec::new(), last: None, tail: false };
                self.host_call(g, &b, &[], Some(HostLast::Expr(v.to_string(), in_ty.clone())), out)
            }
        }
    }

    fn call(&mut self, g: &mut Gen, c: &Call) -> R<String> {
        let h = g.p.function(c.f);
        if let Tail::Loop { through } = c.tail {
            if self.closure_depth > 0 {
                return Err("a self tail call inside a closure".into());
            }
            let mut sets = String::new();
            let mut tmps = Vec::new();
            for (q, a) in h.params.iter().zip(&c.args) {
                if q.kind == ParamKind::Fn {
                    if through || *a == Atom::Local(q.local) {
                        continue;
                    }
                    let v = self.made_arg(g, a)?;
                    let t = self.fresh("a");
                    writeln!(sets, "let {t} = rt::FnArg::Made({v});").unwrap();
                    tmps.push((q.local, t));
                    continue;
                }
                let v = self.read(g, a)?;
                let t = self.fresh("a");
                writeln!(sets, "let {t} = {v};").unwrap();
                tmps.push((q.local, t));
            }
            if let Some(l) = h.input {
                let v = self.read(g, &c.input)?;
                let t = self.fresh("a");
                writeln!(sets, "let {t} = {v};").unwrap();
                tmps.push((l, t));
            }
            for (l, t) in tmps {
                writeln!(sets, "{} = {t};", self.name(l)).unwrap();
            }
            for guard in self.guards.iter().rev() {
                writeln!(sets, "{guard}.hand_over();").unwrap();
            }
            return Ok(format!("{{\n{sets}continue 'top\n}}"));
        }
        let mut args = Vec::new();
        let erase = self.me.is_some_and(|me| g.cycles[me as usize].contains(&c.f));
        for (q, a) in h.params.iter().zip(&c.args) {
            args.push(match g.pass_of(h, q) {
                Pass::Fn => self.fn_arg(g, a, erase)?,
                Pass::Value => self.read(g, a)?,
                Pass::Ref => self.refer(g, a)?,
            });
        }
        if h.input.is_some() {
            args.push(self.read(g, &c.input)?);
        }
        let mut e = format!("f{}({CX_ARG}{}{CX_ARG}{})", c.f, c.f, args.join(", "));
        let short = short_name(&h.name);
        for _ in 0..c.depth {
            let cx = self.cx();
            e = format!("rt::deeper({cx}, {short:?}, || {e})");
        }
        Ok(format!("{e}?"))
    }

    // Built-ins.

    fn builtin(&mut self, g: &mut Gen, b: &BuiltinCall, ty: &Ty) -> R<String> {
        self.host_call(g, b, &b.args, b.last.clone().map(HostLast::Atom), ty)
    }

    /// A call of a host function, its declaration telling each argument's kind: `args` its
    /// arguments before the last, `last` the last's value, `ty` the type of its result (`Nothing`
    /// where it is not read). The Rust code fits any Rust signature the language takes for the
    /// declaration: the context first or not, a `Result` or not, a value as the Rust type the
    /// function takes (`rt::Pass`, `rt::Back`).
    fn host_call(&mut self, g: &mut Gen, b: &BuiltinCall, args: &[Atom], last: Option<HostLast>, ty: &Ty) -> R<String> {
        let host = b.callee.host.as_ref().ok_or_else(|| format!("the built-in {} without a Rust function", b.callee.name))?;
        let sig = declared(&b.callee).ok_or_else(|| format!("the built-in {} without a declaration", b.callee.name))?;
        let path = host.path;
        let mut given = Vec::new();
        let mut tails: Vec<(usize, Atom)> = Vec::new();
        let mut many: Option<(usize, Vec<String>)> = None;
        let (args, last) = match last {
            Some(HostLast::Atom(a)) if sig.last.is_none() => ([args, std::slice::from_ref(&a)].concat(), None),
            l => (args.to_vec(), l),
        };
        let each = sig.each();
        for (v, tr) in sig.wheres.iter().filter(|(v, _)| Some(*v) != each) {
            let t = b.types.get(*v as usize).ok_or_else(|| format!("{} without the type of its constraint", b.callee.name))?;
            given.push(format!("&{}", g.dict_type(tr.full_name(), t)?));
        }
        for (k, a) in args.iter().enumerate() {
            let p = sig.param(k).ok_or_else(|| format!("{} takes no argument {k}", b.callee.name))?;
            let e = self.host_arg(g, b, sig, k, p, a, &mut tails)?;
            match p.rep {
                ParamRep::Many => match &mut many {
                    Some((_, es)) => es.push(e),
                    None => many = Some((given.len(), vec![e])),
                },
                _ => given.push(e),
            }
        }
        if let Some(p) = sig.params.iter().find(|p| p.rep == ParamRep::Many) {
            let (at, es) = many.take().unwrap_or((given.len(), Vec::new()));
            let e = match &p.ty {
                Ty::Fn(..) => {
                    let mut known = true;
                    let t = p.ty.map_vars(&mut |v| b.types.get(v as usize).cloned().unwrap_or_else(|| {
                        known = false;
                        Ty::Var(v)
                    }));
                    if !known {
                        return Err(format!("{} without the types of its parameter {}", b.callee.name, p.name));
                    }
                    let (pa, pr) = g.fn_parts(&t)?;
                    let cond = host.sig.as_ref().is_some_and(|h| h.params.iter().any(|q| matches!(&q.shape, Shape::Many(s) if matches!(**s, Shape::Cond(_)))));
                    let obj = match cond {
                        true => format!("dyn tenon_lang::Cond<{pa}>"),
                        false => format!("dyn tenon_lang::Step<{pa}, {pr}>"),
                    };
                    match &es[..] {
                        [e] => format!("std::slice::from_ref({e})"),
                        _ => {
                            let es: Vec<String> = es.iter().map(|e| format!("{e} as &{obj}")).collect();
                            format!("&[{}] as &[&{obj}]", es.join(", "))
                        }
                    }
                }
                _ => format!("&[{}][..]", es.join(", ")),
            };
            given.insert(at, e);
        }
        if let Some(l) = last {
            let k = args.len();
            let e = match l {
                HostLast::Atom(a) => {
                    let p = sig.last.as_ref().ok_or_else(|| format!("{} takes no last argument", b.callee.name))?;
                    self.host_arg(g, b, sig, k, p, &a, &mut tails)?
                }
                HostLast::Expr(v, vt) => {
                    let p = sig.last.as_ref().or_else(|| sig.param(k)).ok_or_else(|| format!("{} takes no last argument", b.callee.name))?;
                    match p.ty {
                        Ty::Var(_) => v,
                        _ => {
                            let rt = g.rty(&vt)?;
                            format!("rt::Pass::pass(&{{ let v: {rt} = {v}; v }})")
                        }
                    }
                }
            };
            given.push(e);
        }
        let call = self.host_expr(&path, host.sig.as_ref(), &given);
        if sig.params.iter().any(|p| p.tail) {
            let mut arms = String::new();
            for (k, a) in tails {
                let body = match a {
                    Atom::Local(l) if self.inline_tail.contains_key(&l) => {
                        let c = self.inline_tail[&l];
                        let ty = self.f.local(l).ty.clone();
                        self.inline_body(g, c, "x", &ty)?
                    }
                    a => format!("{}?", self.call_fn(&a, "x")?),
                };
                writeln!(arms, "{k} => {body},").unwrap();
            }
            return Ok(format!("{{ let (k, x) = rt::tail_parts({call}); match k {{\n{arms}_ => unreachable!(\"a @tail parameter\"),\n}} }}"));
        }
        if *ty == Ty::Nothing || has_vars(&sig.result) {
            return Ok(call);
        }
        Ok(back_expr(ty, &call))
    }

    /// The call of the host function at `path` on the Rust expressions `args`: given the context
    /// where it takes one or its signature is not known (`rt::host`), else called directly.
    fn host_expr(&mut self, path: &str, sig: Option<&HostSig>, args: &[String]) -> String {
        if sig.is_some_and(|s| !s.takes_cx) {
            return format!("rt::Wrap({path}({})).ok()?", args.join(", "));
        }
        let cx = self.cx();
        let tuple = match args.len() {
            1 => format!("({},)", args[0]),
            _ => format!("({})", args.join(", ")),
        };
        format!("rt::Wrap(rt::host({cx}, {path}, {tuple})).ok()?")
    }

    /// Argument `k` of the host function `b` declared `sig`, `a`, for its declared parameter `p`:
    /// a `@tail` parameter's number (its closure called after, `tails`), a function as an
    /// `rt::StepFn` (a `Step`, or a `Cond` where it gives a word, as the host function takes
    /// it), a value of a parameter whose arguments each have a type of their own with its
    /// dictionary (`tenon_lang::Apply`), a value of a type variable as it is, any other value
    /// passed.
    #[allow(clippy::too_many_arguments)]
    fn host_arg(&mut self, g: &mut Gen, b: &BuiltinCall, sig: &tenon_lang::Sig, k: usize, p: &tenon_lang::Param, a: &Atom, tails: &mut Vec<(usize, Atom)>) -> R<String> {
        if let Ty::Var(v) = p.ty
            && p.rep == ParamRep::Many
            && sig.each() == Some(v)
        {
            let (_, tr) = sig.wheres.iter().find(|(w, _)| *w == v).ok_or_else(|| format!("{} without the constraint of its arguments", b.callee.name))?;
            let (n, r) = g.apply_type(tr.full_name(), &self.atom_ty(a))?;
            let x = self.refer(g, a)?;
            return Ok(format!("&{n}({x}) as &dyn tenon_lang::Apply<{r}>"));
        }
        if p.tail {
            let (pa, _) = g.fn_parts(&self.atom_ty(a))?;
            tails.push((k, a.clone()));
            return Ok(format!("rt::tail_param::<{pa}>({k})"));
        }
        if let Ty::Fn(..) = &p.ty {
            let t = self.atom_ty(a);
            let (pa, pr) = g.fn_parts(&t)?;
            let id = self.id_of(a)?;
            self.closure_depth += 1;
            let call = self.call_fn(a, "x");
            self.closure_depth -= 1;
            let call = call?;
            return Ok(format!("&rt::StepFn(|cx: &Cx, x: {pa}| -> Result<{pr}, Error> {{ {call} }}, {id})"));
        }
        if let Ty::Var(_) = p.ty {
            return self.read(g, a);
        }
        let moved = matches!(a, Atom::Local(l) if self.moves.contains(l) && self.repr[*l as usize] == Repr::Plain && self.uses.get(l).copied().unwrap_or(0) <= 1);
        let owned = b.host_param(k).is_some_and(|h| !h.borrowed && matches!(h.shape, Shape::Seq(_) | Shape::Any));
        if moved && owned {
            return self.read(g, a);
        }
        Ok(pass_expr(&self.atom_ty(a), &self.refer(g, a)?))
    }

    /// The function value of the function argument `a` a self tail call gives: what it reads of
    /// this round kept with it, as the round that made it lasts while the call does.
    fn made_arg(&mut self, g: &mut Gen, a: &Atom) -> R<String> {
        let l = local(a)?;
        let n = self.name(l);
        match self.repr[l as usize] {
            Repr::FnVal => Ok(format!("{n}.clone()")),
            Repr::FnRef | Repr::FnArg => Ok(format!("{n}.freeze()")),
            _ => {
                let c = *self.all.get(&l).ok_or_else(|| format!("the function argument {n} held as {:?}", self.repr[l as usize]))?;
                let ty = self.f.local(l).ty.clone();
                let (pa, pr) = g.fn_parts(&ty)?;
                let params = self.closure_params(c);
                let id = self.rule_id(c)?;
                let (pre, body) = self.kept(g, c, &ty, true)?;
                Ok(format!("{{\n{pre}rt::FnVal::new({:?}, {id}, move |cx: &Cx, {params}: {pa}| -> Result<{pr}, Error> {body})\n}}", c.name))
            }
        }
    }

    /// The body of the closure `c` in place, its parameter the value of the Rust expression `x`.
    fn inline_body(&mut self, g: &mut Gen, c: &'f Closure, x: &str, ty: &Ty) -> R<String> {
        self.declared.push(HashSet::new());
        let mut pre = String::new();
        if let [p] = c.params[..] {
            self.bind(g, p, x, &mut pre)?;
        }
        let r = self.block_parts(g, &c.body);
        let conv = match (&c.out, &r) {
            (Some(conv), Ok((_, ret))) => Some(self.conv_expr(g, conv, &format!("{{ {ret} }}"), &self.atom_ty(&c.body.ret), params_of(ty).1)),
            _ => None,
        };
        self.declared.pop();
        let (stmts, ret) = r?;
        let ret = match conv {
            Some(e) => e?,
            None => ret,
        };
        Ok(format!("{{\n{pre}{stmts}{ret}\n}}"))
    }

    // Methods, case.

    fn method(&mut self, g: &mut Gen, m: &MethodCall, ty: &Ty) -> R<String> {
        let given: Vec<&Atom> = m.args.iter().chain(&m.last).collect();
        if let DictExpr::Impl { imp, subs, .. } = &m.dict
            && subs.is_empty()
            && let Some(MethodImpl::Extern(full)) = g.p.impls.get(*imp as usize).and_then(|i| i.methods.get(m.index))
        {
            let path = tenon_lang::ir::extern_path(*full).ok_or_else(|| format!("the method {full} without a Rust path"))?;
            let mut args = Vec::new();
            for a in &given {
                args.push(pass_expr(&self.atom_ty(a), &self.refer(g, a)?));
            }
            let call = self.host_expr(&path, tenon_lang::ir::extern_sig(*full).as_ref(), &args);
            return Ok(match *ty == Ty::Nothing {
                true => call,
                false => back_expr(ty, &call),
            });
        }
        let t = self.atom_ty(given[0]);
        let cx = self.cx();
        let Some(r) = role_of(m.tr) else { return Err(format!("the method {} {} of {}", m.tr, m.method, ty_text(&t))) };
        let d = g.dict_fn(Dm::of(r, m.index), &t)?;
        Ok(match r {
            Role::Eq | Role::Ord => format!("({d}({cx}, {}, {})? as u64)", self.refer(g, given[0])?, self.refer(g, given[1])?),
            Role::Show => format!("Arc::<str>::from({d}({cx}, {})?)", self.refer(g, given[0])?),
        })
    }

    fn case(&mut self, g: &mut Gen, c: &'f Case) -> R<String> {
        let t = self.atom_ty(&c.on);
        let moved = matches!(&c.on, Atom::Local(l) if self.moves.contains(l) && self.repr[*l as usize] == Repr::Plain);
        let on = match moved {
            true => self.read(g, &c.on)?,
            false => self.refer(g, &c.on)?,
        };
        let opt = t.opt_of().is_some();
        let s = sum_of(&t).ok_or("case on no sum")?.clone();
        let name = if opt { String::new() } else { g.rty(&t)? };
        let mut arms = String::new();
        let before = self.bound_var;
        let mut after = before;
        for a in &c.arms {
            self.bound_var = before;
            let k = match &a.tag {
                Some(n) => Some(s.tags.iter().position(|(m, _)| *m == *n).ok_or("a tag the sum lacks")?),
                None => None,
            };
            let carries = k.is_some_and(|k| s.tags[k].1.is_some());
            let pat = |inner: &str| -> String {
                match (k, opt) {
                    (None, _) => "_".into(),
                    (Some(_), true) if carries => format!("Some({inner})"),
                    (Some(_), true) => "None".into(),
                    (Some(k), false) if carries => format!("{name}::V{k}({inner})"),
                    (Some(k), false) => format!("{name}::V{k}"),
                }
            };
            self.declared.push(HashSet::new());
            let mut pre = String::new();
            let pattern = match (a.form, a.bind) {
                (Form::Carried, Some(l)) => {
                    let v = match (moved, opt) {
                        (true, true) => "p".to_string(),
                        (true, false) => "rt::Carried::into_inner(p)".to_string(),
                        (false, true) => "p.clone()".to_string(),
                        (false, false) => "(**p).clone()".to_string(),
                    };
                    self.bind(g, l, &v, &mut pre)?;
                    pat("p")
                }
                (Form::Whole, Some(l)) => {
                    let v = if moved { "w" } else { "w.clone()" };
                    self.bind(g, l, v, &mut pre)?;
                    format!("w @ {}", pat("_"))
                }
                _ => pat("_"),
            };
            let r = self.block_parts(g, &a.body);
            self.declared.pop();
            let (stmts, ret) = r?;
            writeln!(arms, "{pattern} => {{\n{pre}{stmts}{ret}\n}}").unwrap();
            after |= self.bound_var;
        }
        self.bound_var = after;
        Ok(format!("match {on} {{\n{arms}#[allow(unreachable_patterns)]\n_ => unreachable!(\"a case without the branch\"),\n}}"))
    }

    // Closures and applications.

    /// A closure of a function argument: a Rust closure borrowing the locals of this run, with
    /// the maker of its function value where it is `Frozen`.
    fn by_ref(&mut self, g: &mut Gen, l: LocalId, c: &'f Closure) -> R<String> {
        self.made_at.insert(std::ptr::from_ref(c) as usize, self.bound_var);
        let id = self.rule_id(c)?;
        let ty = self.f.local(l).ty.clone();
        let (pa, pr) = g.fn_parts(&ty)?;
        let params = self.closure_params(c);
        let body = self.closure_body(g, c, &ty, "")?;
        let call = format!("|cx: &Cx, {params}: {pa}| -> Result<{pr}, Error> {body}");
        if self.repr[l as usize] != Repr::Frozen {
            return Ok(call);
        }
        let (pre, fbody) = self.kept(g, c, &ty, false)?;
        Ok(format!("rt::Frozen({:?}, {id}, {call}, || {{\n{pre}rt::FnVal::new({:?}, {id}, move |cx: &Cx, {params}: {pa}| -> Result<{pr}, Error> {fbody})\n}})", c.name, c.value_name))
    }

    /// The function value of the function argument `c` of type `ty`: the copies of what it reads
    /// made now (`pre`) and its body. `shared`: the variables it binds stay bound from one call
    /// to the next (an argument a self tail call gives, which runs in the round that made it);
    /// else each call starts from the copies.
    fn kept(&mut self, g: &mut Gen, c: &'f Closure, ty: &Ty, shared: bool) -> R<(String, String)> {
        let free = free_locals(&c.body, &c.params);
        let saved = self.repr.clone();
        let mut pre = String::new();
        let mut prelude = String::new();
        for x in &free {
            let n = self.name(*x);
            let lt = self.f.local(*x).ty.clone();
            match (&lt, self.repr[*x as usize]) {
                (Ty::Fn(..), Repr::FnVal) => writeln!(pre, "let {n} = {n}.clone();").unwrap(),
                (Ty::Fn(..), Repr::FnRef | Repr::Frozen | Repr::FnArg) => writeln!(pre, "let {n} = {n}.freeze();").unwrap(),
                (Ty::Fn(..), r) => return Err(format!("a function value of {n} held as {r:?}")),
                (_, Repr::Cell) if shared => writeln!(pre, "let {n} = Rc::new(Cell::new({n}.get()));").unwrap(),
                (_, Repr::RefCell) if shared => writeln!(pre, "let {n} = Rc::new(RefCell::new({n}.borrow().clone()));").unwrap(),
                (_, Repr::Cell) => {
                    writeln!(pre, "let {n} = {n}.get();").unwrap();
                    writeln!(prelude, "let {n} = Cell::new({n});").unwrap();
                }
                (_, Repr::RefCell) => {
                    writeln!(pre, "let {n} = {n}.borrow().clone();").unwrap();
                    writeln!(prelude, "let {n} = RefCell::new({n}.clone());").unwrap();
                }
                _ => writeln!(pre, "let {n} = {n}.clone();").unwrap(),
            }
            self.repr[*x as usize] = match (&lt, self.repr[*x as usize]) {
                (Ty::Fn(..), _) => Repr::FnVal,
                (_, r @ (Repr::Cell | Repr::RefCell)) => r,
                _ => Repr::Plain,
            };
        }
        let at = self.bound_at(c);
        let bound = std::mem::replace(&mut self.bound_var, at);
        let hidden = self.hide_own(c);
        let fbody = self.closure_body(g, c, ty, &prelude);
        self.unhide(hidden);
        self.bound_var = bound;
        self.repr = saved;
        Ok((pre, fbody?))
    }

    fn closure_params(&self, c: &Closure) -> String {
        match c.params.len() {
            1 => self.name(c.params[0]),
            _ => format!("({})", c.params.iter().map(|p| format!("mut {}", self.name(*p))).collect::<Vec<_>>().join(", ")),
        }
    }

    /// The body of a closure as a Rust block giving `Result`, its result taking its conversion.
    fn closure_body(&mut self, g: &mut Gen, c: &'f Closure, out: &Ty, prelude: &str) -> R<String> {
        self.closure_depth += 1;
        self.declared.push(c.params.iter().copied().chain(c.handed).chain(c.captures.iter().map(|(_, i)| *i)).collect());
        let guards = std::mem::take(&mut self.guards);
        let r = self.block_parts(g, &c.body);
        let conv = match (&c.out, &r) {
            (Some(conv), Ok((_, ret))) => Some(self.conv_expr(g, conv, &format!("{{ {ret} }}"), &self.atom_ty(&c.body.ret), params_of(out).1)),
            _ => None,
        };
        self.guards = guards;
        self.declared.pop();
        self.closure_depth -= 1;
        let (stmts, ret) = r?;
        let handed = match (c.handed.filter(|h| free_locals(&c.body, &[]).contains(h)), c.params.last()) {
            (Some(h), Some(p)) => format!("let {} = {}.clone();\n", self.name(h), self.name(*p)),
            _ => String::new(),
        };
        let ret = match conv {
            Some(e) => e?,
            None => ret,
        };
        Ok(format!("{{\n{prelude}{handed}{stmts}Ok({ret})\n}}"))
    }

    /// A function value: a closure over copies of what it reads.
    fn copy_closure(&mut self, g: &mut Gen, c: &'f Closure, ty: &Ty) -> R<String> {
        let (pa, pr) = g.fn_parts(ty)?;
        let id = self.rule_id(c)?;
        let mut pre = String::new();
        let mut prelude = String::new();
        for (o, i) in &c.captures {
            let src = self.copy_of(*o)?;
            let n = self.name(*i);
            writeln!(pre, "let {n} = {src};").unwrap();
            let local = self.f.local(*i);
            self.repr[*i as usize] = match &local.ty {
                Ty::Fn(..) => Repr::FnVal,
                t if local.shared && word(t) => {
                    writeln!(prelude, "let {n} = Cell::new({n});").unwrap();
                    Repr::Cell
                }
                _ if local.shared => {
                    writeln!(prelude, "let {n} = RefCell::new({n}.clone());").unwrap();
                    Repr::RefCell
                }
                _ if binds(&c.body, *i) => {
                    writeln!(prelude, "let mut {n} = {n}.clone();").unwrap();
                    Repr::Plain
                }
                _ => Repr::Plain,
            };
        }
        for p in c.params.iter().chain(&c.handed) {
            if !matches!(self.f.local(*p).ty, Ty::Fn(..)) {
                self.repr[*p as usize] = Repr::Plain;
            }
        }
        let params = self.closure_params(c);
        let bound = std::mem::replace(&mut self.bound_var, !c.captures.is_empty());
        let hidden = self.hide_own(c);
        let body = self.closure_body(g, c, ty, &prelude);
        self.unhide(hidden);
        self.bound_var = bound;
        let body = body?;
        Ok(format!("{{\n{pre}rt::FnVal::new({:?}, {id}, move |cx: &Cx, {params}: {pa}| -> Result<{pr}, Error> {body})\n}}", c.name))
    }

    fn apply(&mut self, g: &mut Gen, a: &Apply, ty: &Ty) -> R<String> {
        let fl = local(&a.f)?;
        let ft = self.f.local(fl).ty.clone();
        let (ps, _) = params_of(&ft);
        let n = ps.len();
        let given = a.args.len() + usize::from(a.last.is_some());
        if let (Some(h), Some(l)) = (&a.handed, &a.last)
            && h != l
            && !self.inline_apply.contains_key(&fl)
            && self.reads_handed(fl)
        {
            return Err("an application handing its function another value than its last argument".into());
        }
        let inner = self.application(g, a, fl, &ft, n, given, ty)?;
        Ok(match &a.written {
            Some(w) => {
                let cx = self.cx();
                format!("rt::deeper({cx}, {w:?}, || {inner})?")
            }
            None => format!("{inner}?"),
        })
    }

    /// The application `a` of the function `fl` of type `ft`, of `n` parameters and `given`
    /// arguments, as a Rust expression giving a `Result`: one call deeper where all are given.
    #[allow(clippy::too_many_arguments)]
    fn application(&mut self, g: &mut Gen, a: &Apply, fl: LocalId, ft: &Ty, n: usize, given: usize, ty: &Ty) -> R<String> {
        if let Some(c) = self.inline_apply.get(&fl).copied() {
            return self.applied(g, a, c, ft);
        }
        if given >= n {
            let mut xs = Vec::new();
            for x in a.args.iter().chain(&a.last) {
                xs.push(self.read(g, x)?);
            }
            let arg = match xs.len() {
                1 => xs.pop().unwrap(),
                _ => format!("({},)", xs.join(", ")),
            };
            let call = self.call_fn(&a.f, &arg)?;
            let cx = self.cx();
            let name = match self.repr[fl as usize] {
                Repr::ByRef => format!("{:?}", self.closure_name(fl)),
                _ => format!("{}.name()", self.name(fl)),
            };
            return Ok(format!("rt::deeper({cx}, {name}, || {call})"));
        }
        let f = match self.repr[fl as usize] {
            Repr::FnVal => format!("{}.clone()", self.name(fl)),
            Repr::FnRef | Repr::Frozen | Repr::FnArg => format!("{}.freeze()", self.name(fl)),
            r => return Err(format!("a partial application of a function held as {r:?}")),
        };
        let mut pre = format!("let f = {f};\n");
        let mut slots: Vec<Option<String>> = vec![None; n];
        for (k, x) in a.args.iter().enumerate() {
            let v = self.read(g, x)?;
            writeln!(pre, "let a{k} = {v};").unwrap();
            slots[k] = Some(format!("a{k}.clone()"));
        }
        if let Some(x) = &a.last {
            let v = self.read(g, x)?;
            writeln!(pre, "let z = {v};").unwrap();
            slots[n - 1] = Some("z.clone()".into());
        }
        let left: Vec<usize> = (0..n).filter(|k| slots[*k].is_none()).collect();
        let (pa, pr) = g.fn_parts(ty)?;
        let pat = match left.len() {
            1 => format!("r{}", left[0]),
            _ => format!("({})", left.iter().map(|k| format!("r{k}")).collect::<Vec<_>>().join(", ")),
        };
        let all: Vec<String> = (0..n).map(|k| slots[k].clone().unwrap_or_else(|| format!("r{k}"))).collect();
        let arg = format!("({},)", all.join(", "));
        Ok(format!("Ok({{\n{pre}rt::FnVal::new(f.name(), None, move |cx: &Cx, {pat}: {pa}| -> Result<{pr}, Error> {{ f.call(cx, {arg}) }})\n}})"))
    }

    /// Whether the function value of `l` may read the value an application hands it: it is not
    /// a closure of this function whose body leaves that value unread.
    fn reads_handed(&self, l: LocalId) -> bool {
        let mut lets = Vec::new();
        walk_closures(&self.f.body, &mut lets);
        match lets.iter().find(|(x, _)| *x == l) {
            Some((_, c)) => c.handed.is_some_and(|h| free_locals(&c.body, &[]).contains(&h)),
            None => true,
        }
    }

    /// The function value `c` applied by `a` where it is made: its body in place, one call deeper.
    fn applied(&mut self, g: &mut Gen, a: &Apply, c: &'f Closure, ft: &Ty) -> R<String> {
        let mut pre = String::new();
        let given: Vec<&Atom> = a.args.iter().chain(&a.last).collect();
        let mut vals = Vec::new();
        for x in &given {
            vals.push(self.read(g, x)?);
        }
        let handed = match (c.handed, &a.handed) {
            (Some(_), Some(h)) => Some(self.read(g, h)?),
            _ => None,
        };
        for (o, i) in &c.captures {
            let src = self.copy_of(*o)?;
            let n = self.name(*i);
            let local = self.f.local(*i);
            self.repr[*i as usize] = match &local.ty {
                Ty::Fn(..) => Repr::FnVal,
                t if local.shared && word(t) => Repr::Cell,
                _ if local.shared => Repr::RefCell,
                _ => Repr::Plain,
            };
            match self.repr[*i as usize] {
                Repr::Cell => writeln!(pre, "let {n} = Cell::new({src});").unwrap(),
                Repr::RefCell => writeln!(pre, "let {n} = RefCell::new({src});").unwrap(),
                _ => writeln!(pre, "let mut {n} = {src};").unwrap(),
            }
        }
        for (p, v) in c.params.iter().zip(&vals) {
            writeln!(pre, "let mut {} = {v};", self.name(*p)).unwrap();
            if !matches!(self.f.local(*p).ty, Ty::Fn(..)) {
                self.repr[*p as usize] = Repr::Plain;
            }
        }
        if let Some(h) = c.handed.filter(|h| free_locals(&c.body, &[]).contains(h)) {
            let v = match handed {
                Some(v) => v,
                None => format!("{}.clone()", self.name(*c.params.last().ok_or("a function value without parameters")?)),
            };
            writeln!(pre, "let {} = {v};", self.name(h)).unwrap();
        }
        let hidden = self.hide_own(c);
        self.declared.push(c.params.iter().copied().chain(c.handed).chain(c.captures.iter().map(|(_, i)| *i)).collect());
        let guards = std::mem::take(&mut self.guards);
        let r = self.block_parts(g, &c.body);
        let conv = match (&c.out, &r) {
            (Some(conv), Ok((_, ret))) => Some(self.conv_expr(g, conv, &format!("{{ {ret} }}"), &self.atom_ty(&c.body.ret), params_of(ft).1)),
            _ => None,
        };
        self.guards = guards;
        self.declared.pop();
        self.unhide(hidden);
        let (stmts, ret) = r?;
        let ret = match conv {
            Some(e) => e?,
            None => ret,
        };
        let cx = self.cx();
        Ok(format!("rt::deeper({cx}, {:?}, || {{\n{pre}{stmts}Ok({ret})\n}})", c.name))
    }

    /// Takes out of the declared locals those the body of the function value `c` binds before
    /// reading them: each call binds its own, never a variable of the run that made it.
    fn hide_own(&mut self, c: &Closure) -> Vec<(usize, LocalId)> {
        let free = free_locals(&c.body, &c.params);
        let mut own = Vec::new();
        bound_in(&c.body, &mut own);
        let mut hidden = Vec::new();
        for l in own.into_iter().filter(|l| !free.contains(l)) {
            for (k, d) in self.declared.iter_mut().enumerate() {
                if d.remove(&l) {
                    hidden.push((k, l));
                }
            }
        }
        hidden
    }

    fn unhide(&mut self, hidden: Vec<(usize, LocalId)>) {
        for (k, l) in hidden {
            self.declared[k].insert(l);
        }
    }

    /// A copy of the local `o` for a function value.
    fn copy_of(&self, o: LocalId) -> R<String> {
        let n = self.name(o);
        Ok(match self.repr[o as usize] {
            Repr::FnVal | Repr::Plain | Repr::Borrowed => format!("{n}.clone()"),
            Repr::FnRef | Repr::Frozen | Repr::FnArg => format!("{n}.freeze()"),
            Repr::Cell => format!("{n}.get()"),
            Repr::RefCell => format!("{n}.borrow().clone()"),
            Repr::ByRef => return Err("a function value copying a closure".into()),
        })
    }

    fn closure_name(&self, l: LocalId) -> String {
        let mut lets = Vec::new();
        walk_closures(&self.f.body, &mut lets);
        match lets.iter().find(|(x, _)| *x == l) {
            Some((_, c)) => c.name.to_string(),
            None => "function value".into(),
        }
    }
}

/// The value of the last parameter of a host function's call: a local or literal, or a Rust
/// expression of the type.
enum HostLast {
    Atom(Atom),
    Expr(String, Ty),
}

/// The value parameter of a host function made of the compiled value of type `t` the reference
/// `r` reads: a tuple's positions each made one (`rt::Pass`).
fn pass_expr(t: &Ty, r: &str) -> String {
    if tenon_lang::rt::stack_low() {
        return tenon_lang::rt::on_new_stack(|| pass_expr(t, r));
    }
    match t {
        Ty::Tuple(ts) => {
            let parts: Vec<String> = (0..ts.len()).map(|k| pass_expr(&ts[k], &format!("&t.{k}"))).collect();
            format!("{{ let t = {r}; ({},) }}", parts.join(", "))
        }
        Ty::Returned(x) => pass_expr(x, r),
        _ => format!("rt::Pass::pass({r})"),
    }
}

/// The compiled value of type `t` of the host function's result `e`: a tuple's positions each
/// made one (`rt::Back`).
fn back_expr(t: &Ty, e: &str) -> String {
    if tenon_lang::rt::stack_low() {
        return tenon_lang::rt::on_new_stack(|| back_expr(t, e));
    }
    match t {
        Ty::Tuple(ts) => {
            let parts: Vec<String> = ts.iter().enumerate().map(|(k, x)| back_expr(x, &format!("r.{k}"))).collect();
            format!("{{ let r = {e}; ({},) }}", parts.join(", "))
        }
        Ty::Returned(x) => back_expr(x, e),
        _ => format!("rt::Back::back({e})"),
    }
}

/// Whether `t` names a type variable.
fn has_vars(t: &Ty) -> bool {
    if tenon_lang::rt::stack_low() {
        return tenon_lang::rt::on_new_stack(|| has_vars(t));
    }
    match t {
        Ty::Var(_) => true,
        Ty::Foreign(_, ts) | Ty::Tuple(ts) => ts.iter().any(has_vars),
        Ty::Fn(a, b) => has_vars(a) || has_vars(b),
        Ty::Returned(x) => has_vars(x),
        Ty::Sum(s) | Ty::Rec(s) => s.tags.iter().any(|(_, c)| c.as_ref().is_some_and(has_vars)),
        _ => false,
    }
}

// The structure of the IR.

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Use {
    /// A function argument of a built-in, which calls it.
    Builtin,
    /// The function of an application.
    Apply,
    /// A `@tail` argument of a built-in.
    Tail,
    Other,
}

/// How `b` uses each local; in a closure's body, a local bound outside it is a value read there,
/// but a by-reference closure's call of another stays a call, the closures it calls so recorded
/// in `inner`.
fn collect_uses(b: &Block, out: &mut HashMap<LocalId, Vec<Use>>, inner: &mut HashMap<LocalId, Vec<LocalId>>) {
    if tenon_lang::rt::stack_low() {
        return tenon_lang::rt::on_new_stack(|| collect_uses(b, out, inner));
    }
    let add = |a: &Atom, u: Use, out: &mut HashMap<LocalId, Vec<Use>>| {
        if let Atom::Local(l) = a {
            out.entry(*l).or_default().push(u);
        }
    };
    for s in &b.stmts {
        let at = match &s.kind {
            StmtKind::Let(l, _) => Some(*l),
            _ => None,
        };
        match &s.kind {
            StmtKind::Let(_, r) | StmtKind::Do(r) => match r {
                Rhs::Builtin(c) => {
                    let sig = declared(&c.callee);
                    for (k, a) in c.args.iter().enumerate() {
                        let u = match sig.and_then(|s| s.param(k)).is_some_and(|p| p.tail) {
                            true => Use::Tail,
                            false => Use::Builtin,
                        };
                        add(a, u, out);
                    }
                    if let Some(a) = &c.last {
                        add(a, Use::Other, out);
                    }
                }
                Rhs::Apply(a) => {
                    add(&a.f, Use::Apply, out);
                    for x in a.args.iter().chain(&a.last).chain(&a.handed) {
                        add(x, Use::Other, out);
                    }
                }
                Rhs::Closure(c) => {
                    for (o, _) in &c.captures {
                        add(&Atom::Local(*o), Use::Other, out);
                    }
                    let mut more = HashMap::new();
                    collect_uses(&c.body, &mut more, inner);
                    let mut bound = Vec::new();
                    bound_in(&c.body, &mut bound);
                    let bound: HashSet<LocalId> = bound.into_iter().collect();
                    for (l, us) in more {
                        let own = bound.contains(&l);
                        let calls = !own && c.kind == ClosureKind::ByRef && us.iter().all(|u| matches!(u, Use::Builtin | Use::Apply));
                        if calls && let Some(at) = at {
                            inner.entry(at).or_default().push(l);
                        }
                        out.entry(l).or_default().extend(us.into_iter().map(|u| if own || calls { u } else { Use::Other }));
                    }
                }
                r => {
                    rhs_atoms(r, &mut |a| add(a, Use::Other, out));
                    for blk in rhs_blocks(r) {
                        collect_uses(blk, out, inner);
                    }
                }
            },
            StmtKind::SetGlobal(_, a) | StmtKind::Unpack(_, a) => add(a, Use::Other, out),
        }
    }
    add(&b.ret, Use::Other, out);
}

/// `b` and the blocks inside it.
fn all_blocks<'f>(b: &'f Block, out: &mut Vec<&'f Block>) {
    if tenon_lang::rt::stack_low() {
        return tenon_lang::rt::on_new_stack(|| all_blocks(b, out));
    }
    out.push(b);
    for s in &b.stmts {
        if let StmtKind::Let(_, r) | StmtKind::Do(r) = &s.kind {
            for blk in rhs_blocks(r) {
                all_blocks(blk, out);
            }
        }
    }
}

/// The closures `b` binds, inside its blocks too.
fn walk_closures<'f>(b: &'f Block, out: &mut Vec<(LocalId, &'f Closure)>) {
    if tenon_lang::rt::stack_low() {
        return tenon_lang::rt::on_new_stack(|| walk_closures(b, out));
    }
    for s in &b.stmts {
        if let StmtKind::Let(l, Rhs::Closure(c)) = &s.kind {
            out.push((*l, c));
        }
        if let StmtKind::Let(_, r) | StmtKind::Do(r) = &s.kind {
            for blk in rhs_blocks(r) {
                walk_closures(blk, out);
            }
        }
    }
}

/// The atoms `r` reads itself, not those of its blocks.
fn rhs_atoms(r: &Rhs, f: &mut dyn FnMut(&Atom)) {
    match r {
        Rhs::Atom(a) | Rhs::Freeze(a) | Rhs::Then(a, _) | Rhs::Convert(_, a) => f(a),
        Rhs::Global(_) | Rhs::Scope(_) | Rhs::Define(..) => {}
        Rhs::Call(c) => {
            c.args.iter().for_each(&mut *f);
            f(&c.input);
        }
        Rhs::Builtin(c) => c.args.iter().chain(&c.last).for_each(f),
        Rhs::Tuple(xs) => xs.iter().for_each(f),
        Rhs::Same(a, b) => {
            f(a);
            f(b);
        }
        Rhs::Method(m) => m.args.iter().chain(&m.last).for_each(f),
        Rhs::Case(c) => f(&c.on),
        Rhs::Tag(t) => t.value.iter().for_each(f),
        Rhs::Closure(c) => c.captures.iter().for_each(|(o, _)| f(&Atom::Local(*o))),
        Rhs::Apply(a) => {
            f(&a.f);
            a.args.iter().chain(&a.last).chain(&a.handed).for_each(f);
        }
    }
}

fn rhs_blocks(r: &Rhs) -> Vec<&Block> {
    match r {
        Rhs::Case(c) => c.arms.iter().map(|a| &a.body).collect(),
        Rhs::Closure(c) => vec![&c.body],
        Rhs::Scope(b) | Rhs::Define(_, b) => vec![b],
        _ => Vec::new(),
    }
}

/// How many times statement `s` reads each local itself.
fn count_atoms(s: &Stmt, out: &mut HashMap<LocalId, u32>) {
    let mut add = |a: &Atom| {
        if let Atom::Local(l) = a {
            *out.entry(*l).or_default() += 1;
        }
    };
    match &s.kind {
        StmtKind::Let(_, r) | StmtKind::Do(r) => rhs_atoms(r, &mut add),
        StmtKind::SetGlobal(_, a) | StmtKind::Unpack(_, a) => add(a),
    }
}

/// `Gen::cycles` of the program `p`.
fn cycles(p: &Program) -> Vec<HashSet<FnId>> {
    let generic = |f: &FnDef| f.params.iter().any(|q| q.kind == ParamKind::Fn);
    let calls: Vec<HashSet<FnId>> = p
        .fns
        .iter()
        .map(|f| {
            let mut out = HashSet::new();
            if generic(f) {
                calls_in(&f.body, &mut out);
                out.retain(|&h| generic(p.function(h)));
            }
            out
        })
        .collect();
    let reach: Vec<HashSet<FnId>> = (0..calls.len())
        .map(|i| {
            let mut seen = HashSet::new();
            let mut todo: Vec<FnId> = calls[i].iter().copied().collect();
            while let Some(h) = todo.pop() {
                if seen.insert(h) {
                    todo.extend(calls[h as usize].iter().copied());
                }
            }
            seen
        })
        .collect();
    (0..calls.len()).map(|i| calls[i].iter().copied().filter(|&h| reach[h as usize].contains(&(i as FnId))).collect()).collect()
}

/// The functions `b` calls, inside its blocks too, self tail calls left out.
fn calls_in(b: &Block, out: &mut HashSet<FnId>) {
    if tenon_lang::rt::stack_low() {
        return tenon_lang::rt::on_new_stack(|| calls_in(b, out));
    }
    for s in &b.stmts {
        if let StmtKind::Let(_, r) | StmtKind::Do(r) = &s.kind {
            if let Rhs::Call(c) = r
                && !matches!(c.tail, Tail::Loop { .. })
            {
                out.insert(c.f);
            }
            for blk in rhs_blocks(r) {
                calls_in(blk, out);
            }
        }
    }
}

/// Whether a call of the function `me` in `b` calls it in tail position giving its function
/// parameter `q`, its `k`-th, an argument other than `q`.
fn gives_new(b: &Block, me: FnId, k: usize, q: LocalId) -> bool {
    if tenon_lang::rt::stack_low() {
        return tenon_lang::rt::on_new_stack(|| gives_new(b, me, k, q));
    }
    b.stmts.iter().any(|s| match &s.kind {
        StmtKind::Let(_, r) | StmtKind::Do(r) => {
            let here = matches!(r, Rhs::Call(c) if c.f == me && c.tail == Tail::Loop { through: false } && c.args.get(k) != Some(&Atom::Local(q)));
            here || rhs_blocks(r).into_iter().any(|b| gives_new(b, me, k, q))
        }
        _ => false,
    })
}

/// Whether the statement `s` binds the local `l`, inside its blocks too.
fn stmt_binds(s: &Stmt, l: LocalId) -> bool {
    binds(&Block { stmts: vec![s.clone()], ret: Atom::Nothing }, l)
}

/// Whether `b` binds the local `l`, inside its blocks too.
fn binds(b: &Block, l: LocalId) -> bool {
    if tenon_lang::rt::stack_low() {
        return tenon_lang::rt::on_new_stack(|| binds(b, l));
    }
    b.stmts.iter().any(|s| match &s.kind {
        StmtKind::Let(x, r) => *x == l || rhs_binds(r, l),
        StmtKind::Do(r) => rhs_binds(r, l),
        StmtKind::Unpack(ls, _) => ls.contains(&Some(l)),
        StmtKind::SetGlobal(..) => false,
    })
}

/// The locals `b` binds, inside its blocks too.
fn bound_in(b: &Block, out: &mut Vec<LocalId>) {
    if tenon_lang::rt::stack_low() {
        return tenon_lang::rt::on_new_stack(|| bound_in(b, out));
    }
    for s in &b.stmts {
        match &s.kind {
            StmtKind::Let(x, r) => {
                out.push(*x);
                rhs_bound(r, out);
            }
            StmtKind::Do(r) => rhs_bound(r, out),
            StmtKind::Unpack(ls, _) => out.extend(ls.iter().flatten().copied()),
            StmtKind::SetGlobal(..) => {}
        }
    }
}

fn rhs_bound(r: &Rhs, out: &mut Vec<LocalId>) {
    if let Rhs::Case(c) = r {
        out.extend(c.arms.iter().filter_map(|a| a.bind));
    }
    for b in rhs_blocks(r) {
        bound_in(b, out);
    }
}

fn rhs_binds(r: &Rhs, l: LocalId) -> bool {
    let arms = match r {
        Rhs::Case(c) => c.arms.iter().any(|a| a.bind == Some(l)),
        _ => false,
    };
    arms || rhs_blocks(r).into_iter().any(|b| binds(b, l))
}

/// The locals `b` reads that it does not bind, `params` bound.
fn free_locals(b: &Block, params: &[LocalId]) -> Vec<LocalId> {
    let mut bound: HashSet<LocalId> = params.iter().copied().collect();
    let mut used = Vec::new();
    free_in(b, &mut bound, &mut used);
    let mut seen = HashSet::new();
    used.retain(|l| seen.insert(*l));
    used
}

fn free_in(b: &Block, bound: &mut HashSet<LocalId>, used: &mut Vec<LocalId>) {
    if tenon_lang::rt::stack_low() {
        return tenon_lang::rt::on_new_stack(|| free_in(b, bound, used));
    }
    let read = |a: &Atom, bound: &HashSet<LocalId>, used: &mut Vec<LocalId>| {
        if let Atom::Local(l) = a
            && !bound.contains(l)
        {
            used.push(*l);
        }
    };
    for s in &b.stmts {
        match &s.kind {
            StmtKind::Let(_, r) | StmtKind::Do(r) => {
                rhs_atoms(r, &mut |a| read(a, bound, used));
                match r {
                    Rhs::Closure(c) => {
                        let mut inner = bound.clone();
                        inner.extend(c.params.iter().copied().chain(c.handed).chain(c.captures.iter().map(|(_, i)| *i)));
                        free_in(&c.body, &mut inner, used);
                    }
                    Rhs::Case(c) => {
                        for a in &c.arms {
                            let mut inner = bound.clone();
                            inner.extend(a.bind);
                            free_in(&a.body, &mut inner, used);
                        }
                    }
                    Rhs::Scope(blk) | Rhs::Define(_, blk) => free_in(blk, bound, used),
                    _ => {}
                }
                if let StmtKind::Let(l, _) = &s.kind {
                    bound.insert(*l);
                }
            }
            StmtKind::SetGlobal(_, a) => read(a, bound, used),
            StmtKind::Unpack(ls, a) => {
                read(a, bound, used);
                bound.extend(ls.iter().flatten().copied());
            }
        }
    }
    read(&b.ret, bound, used);
}

fn local(a: &Atom) -> R<LocalId> {
    match a {
        Atom::Local(l) => Ok(*l),
        _ => Err("an atom that is no local".into()),
    }
}


/// The parameters of a function type and its result.
fn params_of(t: &Ty) -> (Vec<&Ty>, &Ty) {
    let (mut ps, mut t) = (Vec::new(), t);
    while let Ty::Fn(a, b) = t {
        ps.push(&**a);
        t = b;
    }
    match t {
        Ty::Returned(f) => (ps, f),
        t => (ps, t),
    }
}

/// Whether values of `t` are carried by `word`.
fn word(t: &Ty) -> bool {
    t.carrier() == Some(Carrier::Word)
}

fn sum_of(t: &Ty) -> Option<&Sum> {
    match t {
        Ty::Sum(s) | Ty::Rec(s) => Some(s),
        _ => None,
    }
}

/// The type a tag of `whole` carries, `whole` put for its references to itself.
fn unfold(c: &Ty, whole: &Ty) -> Ty {
    match whole {
        Ty::Rec(_) => put_rec(c, 0, whole),
        _ => c.clone(),
    }
}

fn put_rec(t: &Ty, depth: u32, whole: &Ty) -> Ty {
    if tenon_lang::rt::stack_low() {
        return tenon_lang::rt::on_new_stack(|| put_rec(t, depth, whole));
    }
    match t {
        Ty::RecVar(k) if *k == depth => whole.clone(),
        Ty::Rec(s) => Ty::Rec(std::sync::Arc::new(Sum { tags: s.tags.iter().map(|(n, c)| (*n, c.as_ref().map(|c| put_rec(c, depth + 1, whole)))).collect(), hint: s.hint.clone() })),
        Ty::Sum(s) => Ty::Sum(std::sync::Arc::new(Sum { tags: s.tags.iter().map(|(n, c)| (*n, c.as_ref().map(|c| put_rec(c, depth, whole)))).collect(), hint: s.hint.clone() })),
        Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(|x| put_rec(x, depth, whole)).collect()),
        Ty::Foreign(e, ts) => Ty::Foreign(*e, ts.iter().map(|x| put_rec(x, depth, whole)).collect()),
        Ty::Fn(a, b) => Ty::Fn(std::sync::Arc::new(put_rec(a, depth, whole)), std::sync::Arc::new(put_rec(b, depth, whole))),
        Ty::Returned(x) => Ty::Returned(std::sync::Arc::new(put_rec(x, depth, whole))),
        t => t.clone(),
    }
}

/// The shapes of types as a graph, a recursive sum a cycle: each type, however written, is
/// one node once `minimize` has merged the nodes no unfolding tells apart.
#[derive(Default)]
struct Shapes {
    nodes: Vec<Node>,
    class: Vec<usize>,
}

#[derive(Clone, PartialEq)]
enum Node {
    Nothing,
    /// A foreign type and the nodes of its arguments.
    Foreign(Ty, Vec<usize>),
    Tuple(Vec<usize>),
    Fn(Vec<usize>, usize),
    Sum(Vec<(Sym, Option<usize>)>),
    Pending,
}

impl Shapes {
    fn add(&mut self, n: Node) -> usize {
        self.nodes.push(n);
        self.nodes.len() - 1
    }

    fn build(&mut self, t: &Ty, recs: &mut Vec<usize>) -> R<usize> {
        if tenon_lang::rt::stack_low() {
            return tenon_lang::rt::on_new_stack(|| self.build(t, recs));
        }
        Ok(match t {
            Ty::Returned(x) => self.build(x, recs)?,
            Ty::Nothing => self.add(Node::Nothing),
            Ty::Foreign(_, args) => {
                let mut ks = Vec::new();
                for x in args.iter() {
                    ks.push(self.build(x, recs)?);
                }
                self.add(Node::Foreign(t.clone(), ks))
            }
            Ty::Tuple(ts) => {
                let mut ks = Vec::new();
                for x in ts.iter() {
                    ks.push(self.build(x, recs)?);
                }
                self.add(Node::Tuple(ks))
            }
            Ty::Fn(..) => {
                let (ps, r) = params_of(t);
                let mut ks = Vec::new();
                for x in ps {
                    ks.push(self.build(x, recs)?);
                }
                let r = self.build(r, recs)?;
                self.add(Node::Fn(ks, r))
            }
            Ty::Sum(s) => {
                let mut tags = Vec::new();
                for (n, c) in s.tags.iter() {
                    tags.push((*n, match c {
                        Some(c) => Some(self.build(c, recs)?),
                        None => None,
                    }));
                }
                self.add(Node::Sum(tags))
            }
            Ty::Rec(s) => {
                let me = self.add(Node::Pending);
                recs.push(me);
                let mut tags = Vec::new();
                for (n, c) in s.tags.iter() {
                    let c = match c {
                        Some(c) => Some(self.build(c, recs)?),
                        None => None,
                    };
                    tags.push((*n, c));
                }
                recs.pop();
                self.nodes[me] = Node::Sum(tags);
                me
            }
            Ty::RecVar(k) => *recs.iter().rev().nth(*k as usize).ok_or("a recursive reference outside its sum")?,
            Ty::Var(_) => return Err("a type variable after mono".into()),
        })
    }

    fn label(&self, n: usize) -> String {
        match &self.nodes[n] {
            Node::Nothing => "nothing".into(),
            Node::Foreign(t, _) => format!("foreign {}", t.foreign_name().unwrap_or_default()),
            Node::Tuple(ts) => format!("tuple{}", ts.len()),
            Node::Fn(ps, _) => format!("fn{}", ps.len()),
            Node::Sum(tags) => format!("sum<{}>", tags.iter().map(|(n, c)| format!("{n}{}", if c.is_some() { ":" } else { "" })).collect::<Vec<_>>().join("|")),
            Node::Pending => "pending".into(),
        }
    }

    /// Whether a value of node `n` can hold a function value.
    fn has_fn(&self, n: usize) -> bool {
        let mut seen = vec![false; self.nodes.len()];
        let mut todo = vec![n];
        while let Some(n) = todo.pop() {
            if std::mem::replace(&mut seen[n], true) {
                continue;
            }
            if matches!(self.nodes[n], Node::Fn(..)) {
                return true;
            }
            todo.extend(self.kids(n));
        }
        false
    }

    fn kids(&self, n: usize) -> Vec<usize> {
        match &self.nodes[n] {
            Node::Foreign(_, ks) => ks.clone(),
            Node::Tuple(ts) => ts.clone(),
            Node::Fn(ps, r) => ps.iter().copied().chain([*r]).collect(),
            Node::Sum(tags) => tags.iter().filter_map(|(_, c)| *c).collect(),
            _ => Vec::new(),
        }
    }

    /// Merges the nodes that no unfolding tells apart: without a cycle, those of the same label
    /// and kids, found after their kids.
    fn minimize(&mut self) {
        if let Some(order) = self.after_kids() {
            let mut ids: HashMap<(String, Vec<usize>), usize> = HashMap::new();
            let mut class = vec![0; self.nodes.len()];
            for n in order {
                let sig = (self.label(n), self.kids(n).iter().map(|k| class[*k]).collect());
                let k = ids.len();
                class[n] = *ids.entry(sig).or_insert(k);
            }
            self.class = class;
            return;
        }
        let mut ids: HashMap<String, usize> = HashMap::new();
        self.class = (0..self.nodes.len()).map(|n| {
            let l = self.label(n);
            let k = ids.len();
            *ids.entry(l).or_insert(k)
        }).collect();
        loop {
            let mut ids: HashMap<(usize, Vec<usize>), usize> = HashMap::new();
            let next: Vec<usize> = (0..self.nodes.len()).map(|n| {
                let sig = (self.class[n], self.kids(n).iter().map(|k| self.class[*k]).collect());
                let k = ids.len();
                *ids.entry(sig).or_insert(k)
            }).collect();
            let done = ids.len() == self.class.iter().collect::<HashSet<_>>().len();
            self.class = next;
            if done {
                return;
            }
        }
    }

    /// The nodes, each after its kids; `None` where a node is a kid of itself through others.
    fn after_kids(&self) -> Option<Vec<usize>> {
        let mut state = vec![0u8; self.nodes.len()];
        let mut out = Vec::with_capacity(self.nodes.len());
        for root in 0..self.nodes.len() {
            if state[root] != 0 {
                continue;
            }
            let mut stack = vec![(root, 0usize)];
            state[root] = 1;
            while let Some((n, i)) = stack.pop() {
                let kids = self.kids(n);
                match kids.get(i) {
                    Some(&k) => {
                        stack.push((n, i + 1));
                        match state[k] {
                            0 => {
                                state[k] = 1;
                                stack.push((k, 0));
                            }
                            1 => return None,
                            _ => {}
                        }
                    }
                    None => {
                        state[n] = 2;
                        out.push(n);
                    }
                }
            }
        }
        Some(out)
    }

    /// A text that names the type of node `n`: the same for nodes of the same type.
    fn key(&self, n: usize) -> String {
        let mut seen: HashMap<usize, usize> = HashMap::new();
        let mut out = String::new();
        self.key_into(n, &mut seen, &mut out);
        out
    }

    fn key_into(&self, n: usize, seen: &mut HashMap<usize, usize>, out: &mut String) {
        if tenon_lang::rt::stack_low() {
            return tenon_lang::rt::on_new_stack(|| self.key_into(n, seen, out));
        }
        let c = self.class[n];
        if let Some(k) = seen.get(&c) {
            write!(out, "@{k}").unwrap();
            return;
        }
        let k = seen.len();
        seen.insert(c, k);
        write!(out, "#{k}{}(", self.label(n)).unwrap();
        for x in self.kids(n) {
            self.key_into(x, seen, out);
            out.push(',');
        }
        out.push(')');
    }
}

/// Whether a sum is `X?`.
fn is_opt(tags: &[(Sym, Option<usize>)]) -> bool {
    tags.len() == 2 && opt_tags().is_some_and(|o| tags.iter().zip(o).all(|((n, c), (m, carries))| *n == m && c.is_some() == carries))
}

/// Whether the head of an implementation, in its letters, matches `t`.
fn head_matches(head: &Ty, t: &Ty) -> bool {
    let mut vars: HashMap<u32, Ty> = HashMap::new();
    matches_ty(head, t, &mut vars)
}

fn matches_ty(p: &Ty, t: &Ty, vars: &mut HashMap<u32, Ty>) -> bool {
    if tenon_lang::rt::stack_low() {
        return tenon_lang::rt::on_new_stack(|| matches_ty(p, t, vars));
    }
    match (p, t) {
        (Ty::Var(k), _) => match vars.get(k) {
            Some(x) => x == t,
            None => {
                vars.insert(*k, t.clone());
                true
            }
        },
        (Ty::Returned(x), y) | (y, Ty::Returned(x)) => matches_ty(y, x, vars),
        (Ty::Foreign(e, ps), Ty::Foreign(f, ts)) => e == f && ps.len() == ts.len() && ps.iter().zip(ts.iter()).all(|(p, t)| matches_ty(p, t, vars)),
        (Ty::Tuple(ps), Ty::Tuple(ts)) => ps.len() == ts.len() && ps.iter().zip(ts.iter()).all(|(p, t)| matches_ty(p, t, vars)),
        (Ty::Sum(a) | Ty::Rec(a), Ty::Sum(b) | Ty::Rec(b)) => {
            a.tags.len() == b.tags.len()
                && a.tags.iter().zip(b.tags.iter()).all(|((n, x), (m, y))| {
                    n == m
                        && match (x, y) {
                            (Some(x), Some(y)) => matches!(x, Ty::RecVar(_)) || matches!(y, Ty::RecVar(_)) || matches_ty(x, y, vars),
                            (None, None) => true,
                            _ => false,
                        }
                })
        }
        (Ty::Fn(a1, b1), Ty::Fn(a2, b2)) => matches_ty(a1, a2, vars) && matches_ty(b1, b2, vars),
        (a, b) => a == b,
    }
}

/// The Rust path of the `extern` item of full name `full`, as it declares it.
fn host_path(full: Full) -> R<Sym> {
    extern_path(full).ok_or_else(|| format!("the built-in {full} without a Rust path"))
}


/// The declaration of the built-in `c` calls.
fn declared(c: &Callee) -> Option<&'static tenon_lang::Sig> {
    c.id.map(|i| tenon_lang::installed().builtins()[i].sig)
}

/// One method of the dictionary of a role, each a function (`dict_fn`): `==`, `<`, `<=`, `show`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Dm {
    Eq,
    Lt,
    Le,
    Show,
}

impl Dm {
    /// The method at place `k` of the trait of the role `r`.
    fn of(r: Role, k: usize) -> Dm {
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

/// The name of a function as the depth error writes it: its definition's own name.
fn short_name(full: &str) -> &str {
    let full = full.trim_end_matches(" (role)");
    full.rsplit('.').next().unwrap_or(full)
}

