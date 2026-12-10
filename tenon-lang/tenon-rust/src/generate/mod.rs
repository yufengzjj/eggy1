//! The IR of a program written as Rust: a foreign type the Rust type its item declares (`num`
//! `u64`, `[X]` `std::vec::Vec<X>`), `X?` `Option`, another sum an `enum` of its own (carried
//! values in `Rc`), a tuple a tuple, a function value `rt::FnVal`; each
//! function an `fn` returning `Result<_, Error>`, its function parameters generic `&F: rt::Func`, its
//! parameters borrowed or taken as ownership marks them; a function argument a Rust closure
//! borrowing the locals of the run it is written in, with the number `Step::id` gives (`IdRule`);
//! global variables thread-local cells bound in `rt::scope`s, listed for the hosts' `on_start`; a function calling itself in tail position a `loop`; the name
//! of a closure a slice of a static of the source text it is written in, each emitted once. A built-in is
//! called by the Rust path its item declares (`crate::` the crate the code is built in) through
//! `rt::host`, its arguments and result made by `rt::Pass` and `rt::Back`, so the code fits any
//! Rust signature the language takes for the declaration.

mod body;
mod calls;
mod closures;
mod dicts;
mod register;
mod types;
mod uses;

use rustc_hash::{FxHashMap, FxHashSet};
use std::fmt::Write;
use tenon_lang::{Carrier, Full};
use tenon_lang::ir::*;
use types::{Types, word};
use dicts::Dm;
use body::Fc;
use calls::back_expr;
use uses::{cycles, gives_new};

pub use register::{Source, host_registration, registration};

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

/// Marks the place of a block's statements kept in `Gen::pieces`, so that the text of a block is
/// copied once however deep it is nested.
const PIECE: char = '\u{3}';

struct Gen<'p> {
    p: &'p Program,
    enums: Vec<String>,
    enum_keys: FxHashMap<String, usize>,
    /// The Rust type of each type, and the parameter and result types of each function type.
    rtys: FxHashMap<Ty, String>,
    fn_rtys: FxHashMap<Ty, (String, String)>,
    dicts: FxHashMap<(Dm, String), String>,
    dict_queue: Vec<(Dm, Ty, String)>,
    dict_out: String,
    /// The type of the dictionary of each trait and Rust type a host function is given, and the
    /// type of a value with it (`tenon_lang::Apply`) and its result.
    dict_types: FxHashMap<(Full, String), String>,
    apply_types: FxHashMap<(Full, String), (String, String)>,
    takes_cx: Vec<bool>,
    /// For each function, the functions taking function parameters that it calls and that call it
    /// back, itself included where it calls itself: a function argument whose Rust type is made
    /// from the caller's type parameters is passed to them as `&dyn rt::Func`, so the instances
    /// rustc makes stay finitely many.
    cycles: Vec<FxHashSet<FnId>>,
    pieces: Vec<String>,
    types: Types,
    /// The source texts the names of closures are parts of, each emitted once as `S{k}`: where
    /// each starts in memory, its length and its text.
    sources: Vec<(usize, usize, String)>,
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
            enum_keys: FxHashMap::default(),
            rtys: FxHashMap::default(),
            fn_rtys: FxHashMap::default(),
            dicts: FxHashMap::default(),
            dict_queue: Vec::new(),
            dict_out: String::new(),
            dict_types: FxHashMap::default(),
            apply_types: FxHashMap::default(),
            takes_cx: vec![false; p.fns.len()],
            cycles: cycles(p),
            pieces: Vec::new(),
            types: Types::default(),
            sources: Vec::new(),
        }
    }

    /// The Rust expression of the text `t`: a slice of the static of the source text it is part
    /// of, else a literal.
    fn text(&mut self, t: &Text) -> String {
        let Some((whole, start, end)) = t.source() else { return format!("{:?}", t.as_str()) };
        let key = (whole.as_ptr() as usize, whole.len());
        let k = match self.sources.iter().position(|(p, n, _)| (*p, *n) == key) {
            Some(k) => k,
            None => {
                self.sources.push((key.0, key.1, whole.to_string()));
                self.sources.len() - 1
            }
        };
        format!("&S{k}[{start}..{end}]")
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
                false => {
                    writeln!(globals, "thread_local! {{ static K{i}: RefCell<Vec<Option<{t}>>> = const {{ RefCell::new(Vec::new()) }}; }}").unwrap();
                    writeln!(globals, "fn back_g{i}(put: bool) {{ let old = K{i}.with(|k| k.borrow_mut().pop()).flatten(); if put {{ G{i}.with(|g| *g.borrow_mut() = old); }} }}").unwrap();
                    format!(
                        "fn set_g{i}(v: {t}) {{ if rt::scope::keeps({i}) {{ let old = G{i}.with(|g| g.borrow_mut().take()); K{i}.with(|k| k.borrow_mut().push(old)); rt::scope::keep({i}, back_g{i}); }} G{i}.with(|g| *g.borrow_mut() = Some(v)); }}"
                    )
                }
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
                (false, false) => writeln!(reset, "    G{i}.with(|g| *g.borrow_mut() = None);\n    K{i}.with(|k| k.borrow_mut().clear());").unwrap(),
            }
        }
        for (i, l) in self.p.literals.iter().enumerate() {
            let t = self.rty(&l.ty)?;
            writeln!(globals, "thread_local! {{ static L{i}: RefCell<Option<{t}>> = const {{ RefCell::new(None) }}; }}").unwrap();
            writeln!(globals, "fn lit{i}() -> {t} {{ L{i}.with(|l| l.borrow().clone().expect(\"the literals are converted when the program starts\")) }}").unwrap();
            let host = l.callee.host.as_ref().ok_or_else(|| format!("the built-in {} without a Rust function", l.callee.name))?;
            let text = format!("{:?}", l.text.to_string());
            let call = match &host.sig {
                Some(s) if !s.takes_cx => format!("rt::wrap({}({text})).ok({:?})?", host.path, l.callee.name.to_string()),
                _ => format!("rt::wrap(rt::host(cx, {}, ({text},))).ok({:?})?", host.path, l.callee.name.to_string()),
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
            if self.valueless(&g.ty)? {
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
        out.push_str("use tenon_lang::rt::{self, Fallible, Func, Plain};\nuse tenon_lang::{Cx, Error};\nuse std::cell::{Cell, RefCell};\nuse std::rc::Rc;\nuse std::sync::Arc;\n\n");
        for e in &self.enums {
            out.push_str(e);
        }
        out.push_str(&globals);
        for (k, (_, _, s)) in self.sources.iter().enumerate() {
            writeln!(out, "static S{k}: &str = {s:?};").unwrap();
        }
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
        let mut todo = vec![text.as_str()];
        while let Some(rest) = todo.pop() {
            let Some(k) = rest.find([CX_PARAM, CX_ARG, PIECE]) else {
                out.push_str(rest);
                continue;
            };
            out.push_str(&rest[..k]);
            let mark = rest[k..].chars().next().unwrap();
            let tail = &rest[k + mark.len_utf8()..];
            let end = tail.find(mark).expect("a closed mark");
            let n: usize = tail[..end].parse().expect("a number");
            todo.push(&tail[end + mark.len_utf8()..]);
            match mark {
                PIECE => todo.push(&self.pieces[n]),
                _ if self.takes_cx[n] => out.push_str(if mark == CX_PARAM { "cx: &Cx, " } else { "cx, " }),
                _ => {}
            }
        }
        out
    }

    /// The mark of `text` kept in `pieces`, which `settle` puts back.
    fn piece(&mut self, text: String) -> String {
        self.pieces.push(text);
        format!("{PIECE}{}{PIECE}", self.pieces.len() - 1)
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
            fc.declared.insert(q.local);
        }
        if let Some(l) = f.input {
            fc.declared.insert(l);
        }
        let (stmts, ret) = fc.block_parts(self, &f.body)?;
        let head = fc.declared.take_head();
        match f.loops {
            true => write!(body, "'top: loop {{\n{head}{stmts}break 'top Ok({ret});\n}}\n").unwrap(),
            false => writeln!(body, "{head}{stmts}Ok({ret})").unwrap(),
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
