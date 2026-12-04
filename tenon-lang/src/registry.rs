//! The libraries a process installs (`install`): their sources, the Rust code of their `extern`
//! items by full name, the Rust types of their foreign types, the modules every program opens,
//! and what each does when a program starts.

use super::builtins::Impl;
use super::error::Error;
use super::hash::FastMap;
use super::builtins::NativeFn;
use super::rep::{Carrier, Native, Shape};
use super::types::{Sig, Ty};
use super::value::Foreign;
use std::any::{Any, TypeId};
use std::sync::{Arc, Mutex, OnceLock};

type Factory = Arc<dyn Fn(&'static Sig) -> Impl + Send + Sync>;
type Around = Arc<dyn Fn(&'static Sig, Impl) -> Impl + Send + Sync>;
type OnStart = Arc<dyn Fn(&Start) + Send + Sync>;

/// The Rust type that holds the values of a foreign type.
pub struct RustType {
    /// The foreign type's name.
    pub name: &'static str,
    pub id: TypeId,
    /// Its Rust path as registered, the letters of the foreign type standing for the Rust types
    /// of its parameters (`std::vec::Vec<a>`).
    pub path: &'static str,
    pub carrier: Carrier,
}

/// What a host registers with the language: its sources, the Rust code of each `extern` item
/// they declare, by full name, the Rust types of the foreign types they declare, the modules
/// every program opens, a wrapper around its own code, and what it does when a program starts.
pub struct Library {
    name: &'static str,
    /// Its sources alone, without code (`declared`).
    declared: bool,
    sources: Vec<(&'static str, &'static str, &'static str)>,
    opens: Vec<&'static str>,
    types: Vec<RustType>,
    defs: Vec<(String, Factory)>,
    around: Option<Around>,
    on_start: Option<OnStart>,
}

impl Library {
    /// A library named `name`, with nothing registered yet.
    pub fn new(name: &'static str) -> Library {
        Library {
            name,
            declared: false,
            sources: Vec::new(),
            opens: Vec::new(),
            types: Vec::new(),
            defs: Vec::new(),
            around: None,
            on_start: None,
        }
    }

    /// A library named `name` of sources alone, for a process that reads, checks and lowers
    /// programs without running them: its `extern` items have no code and its foreign types no
    /// Rust types.
    pub fn declared(name: &'static str) -> Library {
        Library { declared: true, ..Library::new(name) }
    }

    /// The source `text` of the module `module`, read in the order sources are registered, and
    /// what the module is, in a few words for listings (`the language`).
    pub fn source(
        &mut self,
        module: &'static str,
        text: &'static str,
        about: &'static str,
    ) -> &mut Library {
        self.sources.push((module, text, about));
        self
    }

    /// Every program opens the module `module`, one of this library's sources.
    pub fn opens(&mut self, module: &'static str) -> &mut Library {
        self.opens.push(module);
        self
    }

    /// `T` holds the values of the foreign type `T::NAME`, carried as `obj`; `path` is its Rust
    /// path (`rust_path!`).
    pub fn foreign<T: Foreign>(&mut self, path: &'static str) -> &mut Library {
        self.rust_type::<T>(T::NAME, path, Carrier::Obj)
    }

    /// `T` holds the values of the foreign type `name` carried as `carrier`.
    pub(crate) fn rust_type<T: Any>(
        &mut self,
        name: &'static str,
        path: &'static str,
        carrier: Carrier,
    ) -> &mut Library {
        self.types.push(RustType { name, id: TypeId::of::<T>(), path, carrier });
        self
    }

    /// The code of the `extern` item of full name `full`, made from its declaration.
    pub fn define(
        &mut self,
        full: &str,
        f: impl Fn(&'static Sig) -> NativeFn + Send + Sync + 'static,
    ) -> &mut Library {
        self.defs.push((full.to_string(), Arc::new(move |sig| Impl::Native(f(sig)))));
        self
    }

    /// `define` with code that does not depend on the declaration.
    pub fn native(&mut self, full: &str, f: NativeFn) -> &mut Library {
        self.define(full, move |_| f.clone())
    }

    /// `native` with code of any kind the language has.
    pub(crate) fn imp(&mut self, full: &str, imp: Impl) -> &mut Library {
        self.defs.push((full.to_string(), Arc::new(move |_| imp.clone())));
        self
    }

    /// `define` with the plain Rust function `f` (`native!`).
    pub fn func<M>(&mut self, full: &str, f: Named<impl Native<M>>) -> &mut Library {
        self.native(full, NativeFn::of(f))
    }

    /// `f` makes the native code of each `extern` item of this library from its declaration
    /// and the code registered for it.
    pub fn around(
        &mut self,
        f: impl Fn(&'static Sig, NativeFn) -> NativeFn + Send + Sync + 'static,
    ) -> &mut Library {
        self.around = Some(Arc::new(move |sig, imp| match imp {
            Impl::Native(n) => Impl::Native(f(sig, n)),
            imp => imp,
        }));
        self
    }

    /// `f` runs when a program starts, before its first step.
    pub fn on_start(&mut self, f: impl Fn(&Start) + Send + Sync + 'static) -> &mut Library {
        self.on_start = Some(Arc::new(f));
        self
    }
}

/// A plain Rust function and its Rust path, which `native!` writes.
pub struct Named<F> {
    pub f: F,
    pub path: &'static str,
}

/// The Rust path of the item `p` written in the module the macro is used in.
#[macro_export]
macro_rules! rust_path {
    ($p:path) => {
        concat!(module_path!(), "::", stringify!($p))
    };
}

/// The plain Rust function `f` with its Rust path, for `Library::func`.
#[macro_export]
macro_rules! native {
    ($f:path) => {
        $crate::Named { f: $f, path: $crate::rust_path!($f) }
    };
}

/// An item of a registered source: the line it starts on, the comment line right before it,
/// and its code on one line.
pub(crate) type Item = (usize, Option<String>, String);

/// The items of a registered source the language reads before any program, by their head.
#[derive(Default)]
pub(crate) struct Items {
    pub(crate) foreign: Vec<Item>,
    pub(crate) traits: Vec<Item>,
    pub(crate) types: Vec<Item>,
    pub(crate) externs: Vec<Item>,
    pub(crate) impls: Vec<Item>,
    /// The `extern` items read (`read_externs`), in order.
    pub(crate) read: Vec<super::reader::Extern>,
}

type Bucket = fn(&mut Items) -> &mut Vec<Item>;

impl Items {
    /// The items of `text`, read once.
    pub(crate) fn of(text: &str) -> Result<Items, String> {
        let mut items = Items::default();
        let mut doc: Option<&str> = None;
        let (mut decl, mut decl_doc) = (String::new(), None);
        let (mut open, mut depth, mut kept): (Option<usize>, i32, Option<Bucket>) = (None, 0, None);
        for (n, line) in text.lines().enumerate() {
            let code = super::lexer::code_part(line).trim();
            if open.is_some() {
                if kept.is_some() {
                    decl += " ";
                    decl += code;
                }
            } else if code.is_empty() {
                doc = line.trim().strip_prefix('#').map(str::trim);
                continue;
            } else {
                open = Some(n);
                kept = Items::bucket(code);
                decl_doc = doc.take();
                if kept.is_some() {
                    decl = code.to_string();
                }
            }
            depth += super::lexer::depth_of(code);
            if depth > 0 {
                continue;
            }
            let start = open.take().unwrap_or(n);
            depth = 0;
            if let Some(bucket) = kept.take() {
                let doc = decl_doc.take().filter(|d| !d.is_empty()).map(str::to_string);
                bucket(&mut items).push((start + 1, doc, std::mem::take(&mut decl)));
            }
        }
        if let Some(start) = open {
            let lines = text.lines().skip(start);
            let decl: Vec<&str> = lines.map(|l| super::lexer::code_part(l).trim()).collect();
            return Err(format!("unclosed declaration: {}", decl.join(" ")));
        }
        Ok(items)
    }

    /// Reads the `extern` items into `read`; an error gives the line of the item.
    pub(crate) fn read_externs(&mut self) -> Result<(), String> {
        for (n, _, item) in &self.externs {
            let at = |e: String| format!("line {n}: {e}");
            let e = super::reader::extern_item(&super::lexer::lex(item).map_err(at)?).map_err(at)?;
            self.read.push(e);
        }
        Ok(())
    }

    /// The list an item starting with `code` goes to, by its head.
    fn bucket(code: &str) -> Option<Bucket> {
        let head = code.strip_prefix('(')?;
        let end = head.find(|c: char| c.is_whitespace() || c == '(' || c == ')');
        Some(match &head[..end.unwrap_or(head.len())] {
            "foreign" => |i| &mut i.foreign,
            "trait" => |i| &mut i.traits,
            "type" => |i| &mut i.types,
            "extern" => |i| &mut i.externs,
            "impl" => |i| &mut i.impls,
            _ => return None,
        })
    }
}

/// A registered source, what its module is, and its items.
pub(crate) struct Source {
    pub(crate) module: &'static str,
    pub(crate) text: &'static str,
    pub(crate) about: &'static str,
    pub(crate) items: Items,
}

/// The libraries installed.
pub struct Registry {
    names: Vec<&'static str>,
    sources: Vec<Source>,
    opened: Vec<&'static str>,
    defs: FastMap<String, (Factory, usize)>,
    /// The modules of the sources of the libraries registered without code.
    declared: Vec<&'static str>,
    arounds: Vec<Option<Around>>,
    starts: Vec<OnStart>,
    types: Vec<RustType>,
    outcome: OnceLock<Result<(), Error>>,
}

impl Registry {
    /// Every `extern` item of the installed sources, by `Builtin::id`.
    pub fn builtins(&self) -> &'static [super::builtins::Builtin] {
        &super::builtins::BUILTINS
    }

    /// Every registered source, in the order of the libraries and of their registration.
    pub(crate) fn sources(&self) -> &[Source] {
        &self.sources
    }

    /// The modules every program opens, in the order of the libraries and of their `opens`.
    pub(crate) fn opened(&self) -> &[&'static str] {
        &self.opened
    }

    /// The registered source of `module`.
    pub(crate) fn source(&self, module: &str) -> Option<&Source> {
        self.sources.iter().find(|s| s.module == module)
    }

    /// The code of the `extern` item declared `sig`, wrapped by its library's `around`.
    pub(crate) fn implementation(&self, sig: &'static Sig) -> Option<Impl> {
        let Some((f, lib)) = self.defs.get(&sig.full()) else {
            return self.declared.contains(&sig.module.as_str()).then_some(Impl::Declared);
        };
        let imp = f(sig);
        Some(match &self.arounds[*lib] {
            Some(around) => around(sig, imp),
            None => imp,
        })
    }

    /// The Rust type registered for the foreign type `name`.
    pub fn rust_type(&self, name: &str) -> Option<&RustType> {
        self.types.iter().find(|t| t.name == name)
    }
}

static INSTALLED: OnceLock<&'static Registry> = OnceLock::new();

/// The libraries installed.
#[inline]
pub fn installed() -> &'static Registry {
    match INSTALLED.get() {
        Some(r) => r,
        None => not_installed(),
    }
}

#[cold]
fn not_installed() -> ! {
    panic!("no libraries are installed: call tenon_lang::install first")
}

/// Installs the language's own library and then `libs` for the rest of the process, after
/// `check`ing them. Installing the same libraries again does nothing; others are an error.
pub fn install(libs: Vec<Library>) -> Result<(), Error> {
    static LOCK: Mutex<()> = Mutex::new(());
    let _held = LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let libs: Vec<Library> = std::iter::once(super::std::library()).chain(libs).collect();
    let names: Vec<&'static str> = libs.iter().map(|l| l.name).collect();
    if let Some(r) = INSTALLED.get() {
        if r.names != names {
            let (had, got) = (r.names.join(" "), names.join(" "));
            let msg = format!("the libraries {had} are installed; {got} cannot be installed too");
            return Err(Error::new(msg));
        }
        return r.outcome.get().cloned().unwrap_or(Ok(()));
    }
    let sources = check_names(&libs).map_err(Error::new)?;
    let r: &'static Registry = Box::leak(Box::new(registry(libs, sources)));
    INSTALLED.set(r).unwrap_or_else(|_| unreachable!("installed under the lock"));
    let outcome = build().map_err(Error::new);
    r.outcome.set(outcome.clone()).unwrap_or_else(|_| unreachable!("installed under the lock"));
    outcome
}

/// The registry of `libs`, whose sources' items are `sources`.
fn registry(libs: Vec<Library>, sources: Vec<Items>) -> Registry {
    let mut r = Registry {
        names: libs.iter().map(|l| l.name).collect(),
        sources: Vec::new(),
        opened: Vec::new(),
        defs: FastMap::default(),
        declared: Vec::new(),
        arounds: Vec::new(),
        starts: Vec::new(),
        types: Vec::new(),
        outcome: OnceLock::new(),
    };
    let mut sources = sources.into_iter();
    for (k, lib) in libs.into_iter().enumerate() {
        for (module, text, about) in lib.sources {
            if lib.declared {
                r.declared.push(module);
            }
            let items = sources.next().expect("the items of each source");
            r.sources.push(Source { module, text, about, items });
        }
        r.opened.extend(lib.opens);
        r.defs.extend(lib.defs.into_iter().map(|(n, f)| (n, (f, k))));
        r.arounds.push(lib.around);
        r.starts.extend(lib.on_start);
        r.types.extend(lib.types);
    }
    r
}

/// The language's tables of the installed sources, each read once, the ones a table reads
/// before it: the foreign types, the traits, the types, the `extern` items with
/// their code, which is then checked, and the prelude.
fn build() -> Result<(), String> {
    super::types::foreign_types();
    super::traits::registered();
    super::sums::postfix();
    for b in super::builtins::BUILTINS.iter() {
        check_code(b.sig, &b.imp)?;
    }
    super::source::prelude_names();
    Ok(())
}

/// Checks the libraries `libs` as `install` does without installing them, the declarations of
/// their `extern` items read with the types and traits of the libraries installed.
pub fn check(libs: &[Library]) -> Result<(), Error> {
    let sources = check_names(libs).map_err(Error::new)?;
    let mut items = sources.iter();
    for lib in libs {
        for (module, ..) in &lib.sources {
            let sigs = super::builtins::sigs_of(items.next().expect("the items of each source"), module);
            for sig in sigs.map_err(|e| Error::new(format!("the source of {module}: {e}")))? {
                if lib.declared {
                    continue;
                }
                let sig: &'static Sig = Box::leak(Box::new(sig));
                let full = sig.full();
                let (_, f) = lib.defs.iter().find(|(n, _)| *n == full).expect("its code");
                let imp = f(sig);
                let imp = lib.around.as_ref().map_or(imp.clone(), |a| a(sig, imp));
                check_code(sig, &imp).map_err(Error::new)?;
            }
        }
    }
    Ok(())
}

/// Checks that the modules of the sources of `libs` are distinct, that each library opens only
/// its own, that every `extern` item, an `impl`'s too, has its code in its library and every
/// code an `extern` item, each once, and that the Rust types are those of the `foreign` items
/// of their library, each once and with its carrier; gives the items of each source.
fn check_names(libs: &[Library]) -> Result<Vec<Items>, String> {
    let mut out = Vec::new();
    let mut modules: Vec<&str> = Vec::new();
    for lib in libs {
        let name = lib.name;
        let mut declared: Vec<String> = Vec::new();
        let mut foreign: Vec<(String, Carrier)> = Vec::new();
        for (module, text, _) in &lib.sources {
            if modules.contains(module) {
                return Err(format!("library {name}: module {module} has two sources"));
            }
            modules.push(module);
            let at = |e: String| format!("library {name}: the source of {module}: {e}");
            let mut items = Items::of(text).map_err(at)?;
            read_names(module, &mut items, &mut declared, &mut foreign).map_err(at)?;
            out.push(items);
        }
        if let Some(m) = lib.opens.iter().find(|m| !lib.sources.iter().any(|(s, ..)| s == *m)) {
            return Err(format!("library {name} opens module {m}, which is none of its sources"));
        }
        let twice = declared.iter().enumerate().find(|(i, d)| declared[..*i].contains(d));
        if let Some((_, d)) = twice {
            return Err(format!("library {name}: {d} is declared twice"));
        }
        for (i, (n, _)) in lib.defs.iter().enumerate() {
            if lib.defs[..i].iter().any(|(m, _)| m == n) {
                return Err(format!("library {name}: the code of {n} is registered twice"));
            }
            if !declared.contains(n) {
                let no = format!("its sources declare no extern {n}");
                return Err(format!("library {name}: the code of {n} is registered, and {no}"));
            }
        }
        if lib.declared && let Some((n, _)) = lib.defs.first() {
            return Err(format!("library {name} is declared without code, and the code of {n} is registered"));
        }
        if lib.declared && let Some(t) = lib.types.first() {
            return Err(format!("library {name} is declared without code, and a Rust type is registered for {}", t.name));
        }
        if let Some(d) = declared.iter().find(|d| !lib.declared && !lib.defs.iter().any(|(n, _)| n == *d)) {
            return Err(format!("library {name}: extern {d} has no code: register it"));
        }
        for (i, t) in lib.types.iter().enumerate() {
            let (n, path) = (t.name, t.path);
            if lib.types[..i].iter().any(|u| u.name == n) {
                return Err(format!("library {name}: the Rust type of {n} is registered twice"));
            }
            match foreign.iter().find(|(f, _)| f == n) {
                None => {
                    let what = format!("the foreign type {n}, which its sources do not declare");
                    return Err(format!("library {name}: {path} ({n}) is registered for {what}"));
                }
                Some((_, c)) if *c != t.carrier => {
                    let (c, rc) = (c.name(), t.carrier.name());
                    let rust = format!("{c}; its Rust type {path} is carried as {rc}");
                    let msg = format!("the foreign type {n} is carried as {rust}");
                    return Err(format!("library {name}: {msg}"));
                }
                Some(_) => {}
            }
        }
        if let Some((t, _)) = foreign.iter().find(|(n, _)| !lib.declared && !lib.types.iter().any(|t| t.name == n)) {
            let none = "has no Rust type: register it (Library::foreign)";
            return Err(format!("library {name}: the foreign type {t} {none}"));
        }
    }
    Ok(out)
}

/// Reads the `extern` items of `items`, the source of `module`, and adds to `declared` their
/// full names and those of the `extern` methods of its `impl` items, and to `foreign` its
/// foreign types.
fn read_names(
    module: &str,
    items: &mut Items,
    declared: &mut Vec<String>,
    foreign: &mut Vec<(String, Carrier)>,
) -> Result<(), String> {
    use super::lexer::lex;
    use super::reader::{extern_item, foreign_item, impl_head};
    let at = |n: usize| move |e: String| format!("line {n}: {e}");
    items.read_externs()?;
    declared.extend(items.read.iter().map(|e| super::names::full(module, &e.name)));
    for (n, _, item) in &items.impls {
        let (tr, head) = impl_head(&lex(item).map_err(at(*n))?).map_err(at(*n))?;
        let tr = super::names::split(&tr).1;
        let subs = super::traits::inner_items(item, 1);
        for sub in subs.iter().filter(|s| s.starts_with("(extern")) {
            let e = extern_item(&lex(sub).map_err(at(*n))?).map_err(at(*n))?;
            declared.push(super::names::full(module, &format!("({tr} {head}).{}", e.name)));
        }
    }
    for (n, _, item) in &items.foreign {
        let (_, t, _, carrier) = foreign_item(&lex(item).map_err(at(*n))?).map_err(at(*n))?;
        let unknown = || at(*n)(format!("{t}: unknown carrier {carrier}"));
        foreign.push((t.clone(), Carrier::named(&carrier).ok_or_else(unknown)?));
    }
    Ok(())
}

/// Checks that the code of the `extern` item declared `sig` fits it: an operator's runs in
/// place (`Impl::Operator`) on as many operands as it declares, any other's is native
/// (`check_rust`).
fn check_code(sig: &Sig, imp: &Impl) -> Result<(), String> {
    use super::types::Rep;
    let fits = match imp {
        Impl::Declared => return Ok(()),
        Impl::Missing | Impl::Case(_) | Impl::Method(_) => false,
        Impl::Native(_) | Impl::Unstructural(_) => !sig.is_op(),
        Impl::Operator(o) => {
            let reps: Vec<Rep> = sig.params.iter().map(|p| p.rep).collect();
            let arity: &[Rep] = match o {
                super::std::Operator::Not => &[Rep::One],
                super::std::Operator::And | super::std::Operator::Or => &[Rep::One, Rep::Many],
                _ => &[Rep::One, Rep::One],
            };
            sig.is_op() && reps == arity
        }
    };
    if !fits {
        return Err(format!("{}: no code that fits its declaration", sig.decl_full()));
    }
    let tails = sig.params.iter().any(|p| p.tail);
    match imp {
        Impl::Native(f) | Impl::Unstructural(f) if tails && f.choose().is_none() => {
            let how = "a parameter is @tail, so its code is made by NativeFn::tail";
            return Err(format!("{}: {how}", sig.decl_full()));
        }
        Impl::Native(f) | Impl::Unstructural(f) if !tails && f.choose().is_some() => {
            let how = "its code is made by NativeFn::tail, so a function parameter is @tail";
            return Err(format!("{}: {how}", sig.decl_full()));
        }
        _ => {}
    }
    check_rust(sig, imp)
}

/// Checks that the plain Rust function `imp` runs, where it runs one, takes and gives the
/// carriers, and the Rust types of foreign types, that `sig` declares.
pub(crate) fn check_rust(sig: &Sig, imp: &Impl) -> Result<(), String> {
    let Impl::Native(f) = imp else { return Ok(()) };
    let Some(typed) = f.typed() else { return Ok(()) };
    let declared: Vec<&Ty> = sig.params.iter().chain(&sig.last).map(|p| &p.ty).collect();
    let rust = format!("{} ({})", typed.path, typed.sig);
    let bad = |what: String| Err(format!("{}: {rust} {what}", sig.decl_full()));
    if declared.len() != typed.params.len() {
        return bad(format!("takes {} parameters", typed.params.len()));
    }
    let mut params = typed.params.iter().zip(&declared).enumerate();
    if let Some((i, (s, _))) = params.find(|(_, (s, t))| !fits(s, t)) {
        return bad(format!("takes {s} as parameter {}", i + 1));
    }
    if !fits(&typed.result, &sig.result) {
        return bad(format!("gives {}", typed.result));
    }
    Ok(())
}

/// Whether Rust values of the shape `s` are the values of the type `t`.
fn fits(s: &Shape, t: &Ty) -> bool {
    let carried = |c: Carrier| matches!(t, Ty::Foreign(e, _) if e.ty().carrier == c);
    match (s, t) {
        (Shape::Any, _) => true,
        (Shape::Opt(s), t) => t.opt_of().is_some_and(|x| fits(s, x)),
        (Shape::Tuple(ss), Ty::Tuple(ts)) => {
            ss.len() == ts.len() && ss.iter().zip(ts.iter()).all(|(s, t)| fits(s, t))
        }
        (Shape::Seq(s), Ty::Foreign(_, args)) => {
            carried(Carrier::Seq) && args.first().is_some_and(|a| fits(s, a))
        }
        (Shape::Word, _) => carried(Carrier::Word),
        (Shape::Str, _) => carried(Carrier::Str),
        (Shape::Obj(id, _), Ty::Foreign(e, _)) => {
            let rust = installed().rust_type(e.name());
            carried(Carrier::Obj) && rust.is_some_and(|r| r.id == *id)
        }
        _ => false,
    }
}

/// What a library's `on_start` is given: the global variables of the program starting.
pub struct Start(());

impl Start {
    /// The global variable of full name `full` where the program defines it.
    pub fn global(&self, full: &str) -> Option<Global> {
        super::vars::position(full).filter(|i| super::vars::is_defined(*i)).map(Global)
    }
}

/// A global variable a program defines (`Start::global`, `Compiled::global`).
#[derive(Clone, Copy, Debug)]
pub struct Global(pub(crate) usize);

impl Global {
    /// The number it holds in the scope under way, `INF` outside any run.
    #[inline]
    pub fn word(self) -> u64 {
        super::vars::get(self.0)
    }

    /// The value it holds in the scope under way.
    pub fn value(self) -> super::eval::Value {
        super::vars::value(self.0)
    }

    /// `f` with the variable holding `v`, as an assignment in a sequence of its own would run
    /// it: the value it held comes back after `f`.
    pub fn with<R>(self, v: super::eval::Value, f: impl FnOnce() -> R) -> R {
        super::vars::in_scope(|| {
            super::vars::bind(self.0, v);
            f()
        })
    }
}

/// Runs the `on_start` of each library, as a program starts.
pub(crate) fn start() {
    for f in &installed().starts {
        f(&Start(()));
    }
}

/// Nanoseconds since the process first read the clock, as `clock` gives in milliseconds.
pub fn clock_ns() -> u64 {
    super::vars::epoch_ns()
}
