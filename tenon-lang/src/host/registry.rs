//! The libraries a process installs (`install`): their sources, the Rust code of their `extern`
//! items by full name, the Rust types of their foreign types, the modules every program opens,
//! and what each does when a program starts.

use super::builtins::Impl;
use crate::error::Error;
use crate::hash::FastMap;
use super::builtins::NativeFn;
use super::rep::{Carrier, Native, Shape};
use crate::sym::{Full, Sym};
use crate::types::{Sig, Ty};
use super::value::Foreign;
use std::any::{Any, TypeId};
use std::sync::{Arc, Mutex, OnceLock};

type OnStart = Arc<dyn Fn(&Start) + Send + Sync>;

/// The Rust type that holds the values of a foreign type.
pub struct RustType {
    /// The foreign type's name.
    pub name: Sym,
    pub id: TypeId,
    /// Its Rust path as registered, the letters of the foreign type standing for the Rust types
    /// of its parameters (`std::vec::Vec<a>`).
    pub path: &'static str,
    pub carrier: Carrier,
    /// For a type carried by `word`, the word of a number in its width (`rt::Word`).
    pub(crate) in_width: Option<fn(u64) -> u64>,
}

impl RustType {
    /// The word that holds the number `n` cut to the type's width, sign-extended where it has a
    /// sign: the value of an integer literal of the type.
    pub(crate) fn in_width(&self, n: u64) -> u64 {
        self.in_width.map_or(n, |f| f(n))
    }
}

fn word_in_width<T: crate::rt::Word>(n: u64) -> u64 {
    T::from_word(n).word()
}

/// The word of the number `n` as a value of `ty`, as `RustType::in_width` gives it; `n` where `ty`
/// has no Rust type (a library declared without code).
pub(crate) fn in_width(ty: &Ty, n: u64) -> u64 {
    match ty {
        Ty::Foreign(e, _) => installed().rust_type(e.name()).map_or(n, |r| r.in_width(n)),
        _ => n,
    }
}

/// What a host registers with the language: its sources, the Rust code of each `extern` item
/// they declare, by full name, the Rust types of the foreign types they declare, the modules
/// every program opens, and what it does when a program starts.
pub struct Library {
    name: &'static str,
    /// Its sources alone, without code (`declared`).
    declared: bool,
    sources: Vec<(&'static str, &'static str, &'static str, Option<std::path::PathBuf>)>,
    opens: Vec<&'static str>,
    types: Vec<RustType>,
    defs: Vec<(Full, Impl)>,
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
        self.sources.push((module, text, about, None));
        self
    }

    /// The source `text` of the module `module`, read from the file `path`: `(import "...")` of
    /// that file reads this source, and the directories of its `(crate ...)` items are relative
    /// to the file's.
    pub fn source_file(&mut self, module: &'static str, path: &std::path::Path, text: &'static str) -> &mut Library {
        let file = std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
        self.sources.push((module, text, "", Some(file)));
        self
    }

    /// Every program opens the module `module`, one of this library's sources.
    pub fn opens(&mut self, module: &'static str) -> &mut Library {
        self.opens.push(module);
        self
    }

    /// `T` holds the values of the foreign type `T::NAME`, carried as `obj`; `path` is its Rust
    /// path (`rust_path!`), which the type's `foreign` item declares.
    pub fn foreign<T: Foreign>(&mut self, path: &'static str) -> &mut Library {
        self.carried::<T>(T::NAME, path, Carrier::Obj)
    }

    /// `T` holds the values of the foreign type `name`, carried as `carrier`, any but `word`
    /// (`Library::word`); `path` is its Rust path, which the type's `foreign` item declares, the
    /// letters of the foreign type standing for the Rust types of its parameters
    /// (`std::vec::Vec<a>`).
    pub fn carried<T: Any>(&mut self, name: &'static str, path: &'static str, carrier: Carrier) -> &mut Library {
        self.types.push(RustType { name: Sym::of_static(name), id: TypeId::of::<T>(), path, carrier, in_width: None });
        self
    }

    /// `T` holds the values of the foreign type `name`, carried as `word` (`rt::Word`); `path` is
    /// its Rust path, which the type's `foreign` item declares.
    pub fn word<T: Any + crate::rt::Word>(&mut self, name: &'static str, path: &'static str) -> &mut Library {
        self.types.push(RustType { name: Sym::of_static(name), id: TypeId::of::<T>(), path, carrier: Carrier::Word, in_width: Some(word_in_width::<T>) });
        self
    }

    /// Whether the code of the `extern` item of full name `full` (`M.NAME`) is registered:
    /// code `tenon_rust` generates registers what the host has not.
    pub fn has_code(&self, full: &str) -> bool {
        self.defs.iter().any(|(f, _)| f.to_string() == full)
    }

    /// Whether a Rust type holds the values of the foreign type `name`.
    pub fn has_type(&self, name: &str) -> bool {
        self.types.iter().any(|t| t.name == name)
    }

    /// The code of the `extern` item of full name `full` (`@prefix M.SYM` for an operator
    /// written before its operand): the typed host function `f` (`typed!`), whose path the item
    /// declares.
    pub fn typed<M>(&mut self, full: &'static str, f: Named<impl Native<M>>) -> &mut Library {
        let (prefix, written) = match full.strip_prefix("@prefix ") {
            Some(f) => (true, f),
            None => (false, full),
        };
        let (module, name) = written.split_once('.').unwrap_or(("", written));
        let name = match prefix {
            true => Sym::of_fmt(format_args!("{name}{}", crate::parse::lexer::PREFIX_MARK)),
            false => Sym::of_static(name),
        };
        // Most items are of the module of the one before.
        let module = match self.defs.last() {
            Some((f, _)) if f.module == module => f.module,
            _ => Sym::of_static(module),
        };
        self.defs.push((Full::new(module, name), Impl::Native(NativeFn::of(f))));
        self
    }

    /// `f` runs when a program starts, before its first step.
    pub fn on_start(&mut self, f: impl Fn(&Start) + Send + Sync + 'static) -> &mut Library {
        self.on_start = Some(Arc::new(f));
        self
    }
}

/// A typed host function and its Rust path, which `typed!` writes.
pub struct Named<F> {
    pub f: F,
    pub path: &'static str,
}

/// The Rust path of the item `p` written in the module the macro is used in; a path from
/// `crate::` is from the root of the crate it is used in.
#[macro_export]
macro_rules! rust_path {
    ($crate :: $($p:tt)+) => {
        concat!(env!("CARGO_CRATE_NAME"), "::", stringify!($($p)+))
    };
    ($($p:tt)+) => {
        concat!(module_path!(), "::", stringify!($($p)+))
    };
}

/// The typed host function `f` with its Rust path, for `Library::typed`; a generic one is
/// written at the types it is registered at (`typed!(id::<Value>)`).
#[macro_export]
macro_rules! typed {
    ($($f:tt)+) => {
        $crate::Named { f: $($f)+, path: $crate::rust_path!($($f)+) }
    };
}

/// An item of a registered source: the line it starts on, the comment line right before it,
/// and its code on one line (empty for `extern`, `rust`, `crate` and `impl` items, which are read
/// from their place in the source).
pub(crate) type Item = (usize, Option<String>, String);

/// The items of a registered source the language reads before any program, by their head.
#[derive(Default)]
pub(crate) struct Items {
    pub(crate) foreign: Vec<Item>,
    pub(crate) traits: Vec<Item>,
    pub(crate) types: Vec<Item>,
    pub(crate) externs: Vec<Item>,
    pub(crate) impls: Vec<Item>,
    /// The source's `(rust MODULE)`, one at most.
    pub(crate) rust: Vec<Item>,
    /// The source's `(crate ...)` items, and each read (`read_names`).
    pub(crate) crates: Vec<Item>,
    pub(crate) crate_read: Vec<crate::parse::reader::CrateItem>,
    /// The text of each of `externs`, `foreign` and `rust` in the source.
    pub(crate) extern_spans: Vec<std::ops::Range<usize>>,
    pub(crate) foreign_spans: Vec<std::ops::Range<usize>>,
    pub(crate) rust_spans: Vec<std::ops::Range<usize>>,
    pub(crate) crate_spans: Vec<std::ops::Range<usize>>,
    /// The `extern` items read (`read_externs`), in order.
    pub(crate) read: Vec<crate::parse::reader::Extern>,
    /// What was read of each of `impls`, where it lexes and its parts are those of its text.
    pub(crate) impl_read: Vec<Option<ImplRead>>,
    /// The place in the source of the text of each of `impls`, from its first code as
    /// `source::items_of` starts it, so that its tokens' places are the item's.
    pub(crate) impl_spans: Vec<std::ops::Range<usize>>,
    /// Every item of the source and its line (`source::items_of`), which the prelude reads, and
    /// their tokens where the source lexes (`source::items_lexed`).
    pub(crate) lexed: crate::parse::source::LexedItems<'static>,
}

/// What `install` read of an `impl` item of a registered source, which the prelude's reading of
/// it takes.
pub(crate) struct ImplRead {
    pub(crate) toks: Vec<crate::parse::lexer::Token<'static>>,
    pub(crate) attrs: Vec<Sym>,
    /// The trait's name as written.
    pub(crate) tr: Sym,
    pub(crate) head: Sym,
    /// The places in `toks` of its parts after the head (`traits::inner_tokens`).
    pub(crate) parts: Vec<std::ops::Range<usize>>,
    /// Its `extern` methods, in order, read as far as `install` needs them.
    pub(crate) externs: Vec<crate::parse::reader::ExternHead>,
    /// `traits::spaced_tokens` of `toks`.
    pub(crate) spaced: bool,
}

type Bucket = fn(&mut Items) -> &mut Vec<Item>;

type Spans = fn(&mut Items) -> Option<&mut Vec<std::ops::Range<usize>>>;

impl Items {
    /// The items of `text`, read once.
    pub(crate) fn of(text: &'static str) -> Result<Items, String> {
        let lexed = match crate::parse::source::items_lexed(text) {
            Some(l) => l,
            None => match crate::parse::source::items_of(text) {
                Ok(all) => crate::parse::source::LexedItems::unlexed(all),
                Err(_) => return Items::by_lines(text),
            },
        };
        let mut items = Items::default();
        let at = |l: &str| l.as_ptr() as usize - text.as_ptr() as usize;
        for &(line, item) in &lexed.items {
            let Some((bucket, spans)) = Items::bucket(item) else { continue };
            let span = at(item)..at(item) + item.len();
            if let Some(s) = spans(&mut items) { s.push(span.clone()) }
            // These are read from their place in the source, `extern`, `rust` and `crate` ones
            // written on one line only where they do not lex (`read_item`).
            let from_span = ["(extern", "(rust", "(crate", "(impl"].iter().any(|h| item.starts_with(h));
            let decl = if from_span { String::new() } else { one_line(item) };
            bucket(&mut items).push((line, doc_before(text, at(item)), decl));
            if items.impls.len() > items.impl_spans.len() {
                items.impl_spans.push(span);
            }
        }
        items.lexed = lexed;
        Ok(items)
    }

    /// `of` line by line, for its error where `source::items_of` finds an item unclosed.
    fn by_lines(text: &str) -> Result<Items, String> {
        let mut items = Items::default();
        let mut doc: Option<&str> = None;
        let (mut decl, mut decl_doc) = (String::new(), None);
        let (mut open, mut depth, mut kept): (Option<usize>, i32, Option<(Bucket, Spans)>) = (None, 0, None);
        let at = |l: &str| l.as_ptr() as usize - text.as_ptr() as usize;
        let mut from = 0;
        for (n, line) in text.lines().enumerate() {
            let (code, d) = crate::parse::lexer::code_depth(line);
            let code = code.trim();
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
                from = at(code);
                kept = Items::bucket(code);
                decl_doc = doc.take();
                if kept.is_some() {
                    decl = code.to_string();
                }
            }
            depth += d;
            if depth > 0 {
                continue;
            }
            let start = open.take().unwrap_or(n);
            depth = 0;
            if let Some((bucket, spans)) = kept.take() {
                let doc = decl_doc.take().filter(|d| !d.is_empty()).map(str::to_string);
                bucket(&mut items).push((start + 1, doc, std::mem::take(&mut decl)));
                let span = from..at(line) + line.len();
                if let Some(s) = spans(&mut items) {
                    s.push(span);
                } else if items.impls.len() > items.impl_spans.len() {
                    items.impl_spans.push(span);
                }
            }
        }
        if let Some(start) = open {
            let lines = text.lines().skip(start);
            let decl: Vec<&str> = lines.map(|l| crate::parse::lexer::code_part(l).trim()).collect();
            return Err(format!("unclosed declaration: {}", decl.join(" ")));
        }
        Ok(items)
    }

    /// Reads the `extern` items of the source `text` into `read`; an error gives the line of the
    /// item.
    pub(crate) fn read_externs(&mut self, text: &'static str) -> Result<(), String> {
        for ((n, ..), span) in self.externs.iter().zip(&self.extern_spans) {
            let at = |e: String| format!("line {n}: {e}");
            let e = read_item(text, span.clone(), &self.lexed, crate::parse::reader::extern_item_static, crate::parse::reader::extern_item).map_err(at)?;
            self.read.push(e);
        }
        Ok(())
    }

    /// The list an item starting with `code` goes to, by its head, and the list of its text's
    /// place where it is kept apart from `impl_spans`.
    fn bucket(code: &str) -> Option<(Bucket, Spans)> {
        let head = code.strip_prefix('(')?;
        let end = head.find(|c: char| c.is_whitespace() || c == '(' || c == ')');
        Some(match &head[..end.unwrap_or(head.len())] {
            "foreign" => (|i| &mut i.foreign, |i| Some(&mut i.foreign_spans)),
            "trait" => (|i| &mut i.traits, |_| None),
            "type" => (|i| &mut i.types, |_| None),
            "extern" => (|i| &mut i.externs, |i| Some(&mut i.extern_spans)),
            "impl" => (|i| &mut i.impls, |_| None),
            "rust" => (|i| &mut i.rust, |i| Some(&mut i.rust_spans)),
            "crate" => (|i| &mut i.crates, |i| Some(&mut i.crate_spans)),
            _ => return None,
        })
    }
}

/// The code of the lines of `item`, each trimmed, joined by a space.
fn one_line(item: &str) -> String {
    let mut decl = String::with_capacity(item.len());
    for (k, l) in item.split('\n').enumerate() {
        if k > 0 {
            decl.push(' ');
        }
        decl.push_str(crate::parse::lexer::code_part(l).trim());
    }
    decl
}

/// The comment of the line right before the line of byte `at` of `text`, where that line is a
/// comment line and the comment is not empty.
fn doc_before(text: &str, at: usize) -> Option<String> {
    let line_start = text[..at].rfind('\n').map_or(0, |k| k + 1);
    let before = text[..line_start.checked_sub(1)?].rfind('\n').map_or(0, |k| k + 1);
    let line = &text[before..line_start - 1];
    let line = line.strip_suffix('\r').unwrap_or(line);
    match crate::parse::lexer::code_part(line).trim().is_empty() {
        true => line.trim().strip_prefix('#').map(str::trim).filter(|d| !d.is_empty()).map(str::to_string),
        false => None,
    }
}

/// The item at `span` of the source `text`, read by `of_static` from the text's tokens, or by `of`
/// from its code on one line where the text does not lex as it does.
fn read_item<T>(
    text: &'static str,
    span: std::ops::Range<usize>,
    lexed: &crate::parse::source::LexedItems<'static>,
    of_static: fn(&[crate::parse::lexer::Token<'static>], &'static str) -> Result<T, String>,
    of: fn(&[crate::parse::lexer::Token<'_>], &str) -> Result<T, String>,
) -> Result<T, String> {
    if let Some(t) = lexed.at(span.start) {
        return of_static(t, &text[span]);
    }
    let src = &text[span];
    match crate::parse::lexer::lex(src) {
        Ok(t) => of_static(&t, src),
        Err(_) => {
            let item = one_line(src);
            of(&crate::parse::lexer::lex(&item)?, &item)
        }
    }
}

/// A registered source, what its module is, and its items.
pub(crate) struct Source {
    pub(crate) module: &'static str,
    pub(crate) text: &'static str,
    pub(crate) about: &'static str,
    /// The file it was read from (`Library::source_file`), canonical.
    pub(crate) file: Option<std::path::PathBuf>,
    pub(crate) items: Items,
}

/// The libraries installed.
pub struct Registry {
    names: Vec<&'static str>,
    sources: Vec<Source>,
    opened: Vec<Sym>,
    defs: FastMap<Full, Impl>,
    /// The modules of the sources of the libraries registered without code.
    declared: Vec<&'static str>,
    paths: Paths,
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
    pub(crate) fn opened(&self) -> &[Sym] {
        &self.opened
    }

    /// The registered source of `module`.
    pub(crate) fn source(&self, module: &str) -> Option<&Source> {
        self.sources.iter().find(|s| s.module == module)
    }

    /// The code registered for the `extern` item of full name `full`.
    pub(crate) fn code(&self, full: Full) -> Option<&Impl> {
        self.defs.get(&full)
    }

    /// The code of the `extern` item of full name `full`: `Impl::Declared` in a library declared
    /// without code.
    pub(crate) fn implementation(&self, full: Full) -> Option<Impl> {
        let Some(imp) = self.defs.get(&full) else {
            return self.declared.contains(&full.module.as_str()).then_some(Impl::Declared);
        };
        Some(imp.clone())
    }

    /// The Rust path the `extern` item declared `sig` declares.
    pub fn rust_path(&self, sig: &Sig) -> Option<String> {
        self.paths.of(sig).map(|p| p.to_string())
    }

    pub(crate) fn paths(&self) -> &Paths {
        &self.paths
    }

    /// The Rust type registered for the foreign type `name`.
    pub fn rust_type(&self, name: Sym) -> Option<&RustType> {
        self.types.iter().find(|t| t.name == name)
    }

    /// The Rust packages the installed sources' `(crate ...)` items name, in the order of the
    /// sources and of their items.
    pub fn crates(&self) -> Vec<Crate> {
        let mut out = Vec::new();
        for s in &self.sources {
            for c in &s.items.crate_read {
                let path = c.path.as_ref().map(|p| match s.file.as_ref().and_then(|f| f.parent()) {
                    Some(dir) => dir.join(p),
                    None => std::path::PathBuf::from(p),
                });
                out.push(Crate { module: s.module, name: c.name.clone(), version: c.version.clone(), path });
            }
        }
        out
    }

    /// The registered source read from the file `file` (canonical).
    pub(crate) fn source_of_file(&self, file: &std::path::Path) -> Option<&Source> {
        self.sources.iter().find(|s| s.file.as_deref() == Some(file))
    }
}

/// A Rust package a registered source's code is in, by its `(crate ...)` item.
#[derive(Clone, Debug, PartialEq)]
pub struct Crate {
    /// The module of the source that names it.
    pub module: &'static str,
    /// The package's name, as Cargo writes it.
    pub name: String,
    /// Cargo's version requirement, where written.
    pub version: Option<String>,
    /// The package's directory (`@path`): relative to the directory of the source's file where it
    /// was read from one (`Library::source_file`), else as written.
    pub path: Option<std::path::PathBuf>,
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

/// The items of the installed source whose text is `text` (`Items::all`), where `install` split
/// it into some.
pub(crate) fn items_of_source(text: &str) -> Option<&'static crate::parse::source::LexedItems<'static>> {
    let s = INSTALLED.get()?.sources.iter().find(|s| std::ptr::eq(s.text, text))?;
    (!s.items.lexed.items.is_empty()).then_some(&s.items.lexed)
}

/// The tokens `install` lexed of the `impl` item at line `line` of the installed source of
/// `module`, where `text` is that item's text in the source.
pub(crate) fn impl_tokens(module: &str, line: usize, text: &str) -> Option<&'static [crate::parse::lexer::Token<'static>]> {
    let source = INSTALLED.get()?.source(module)?;
    let items = &source.items;
    let i = items.impls.binary_search_by_key(&line, |(n, ..)| *n).ok()?;
    let read = items.impl_read[i].as_ref()?;
    std::ptr::eq(&source.text[items.impl_spans[i].clone()], text).then_some(&read.toks[..])
}

/// What `install` read of the `impl` item it lexed as `toks`, and the text `item` as the installed
/// sources hold it, for the rest of the process; where they are those.
pub(crate) fn impl_read(toks: &[crate::parse::lexer::Token<'_>], item: &str) -> Option<(&'static ImplRead, &'static str)> {
    let r = INSTALLED.get()?;
    let s = r.sources.iter().find(|s| s.text.as_bytes().as_ptr_range().contains(&item.as_ptr()))?;
    let at = item.as_ptr() as usize - s.text.as_ptr() as usize;
    let i = s.items.impl_spans.binary_search_by_key(&at, |r| r.start).ok()?;
    let read = s.items.impl_read[i].as_ref().filter(|r| std::ptr::eq(&r.toks[..], toks))?;
    Some((read, &s.text[at..at + item.len()]))
}

#[cold]
fn not_installed() -> ! {
    panic!("no libraries are installed: call tenon_lang::install first")
}

/// Installs `libs`, in their order, for the rest of the process, after `check`ing them; the
/// language's own library (`std::library`) is one of them where programs use it. Installing the
/// same libraries again does nothing; others are an error.
pub fn install(libs: Vec<Library>) -> Result<(), Error> {
    static LOCK: Mutex<()> = Mutex::new(());
    let _held = LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let names: Vec<&'static str> = libs.iter().map(|l| l.name).collect();
    if let Some(r) = INSTALLED.get() {
        if r.names != names {
            let (had, got) = (r.names.join(" "), names.join(" "));
            let msg = format!("the libraries {had} are installed; {got} cannot be installed too");
            return Err(Error::new(msg));
        }
        return r.outcome.get().cloned().unwrap_or(Ok(()));
    }
    let (sources, paths) = check_names(&libs).map_err(Error::new)?;
    let r: &'static Registry = Box::leak(Box::new(registry(libs, sources, paths)));
    INSTALLED.set(r).unwrap_or_else(|_| unreachable!("installed under the lock"));
    let outcome = build().map_err(Error::new);
    r.outcome.set(outcome.clone()).unwrap_or_else(|_| unreachable!("installed under the lock"));
    outcome
}

/// The registry of `libs`, whose sources' items are `sources`.
fn registry(libs: Vec<Library>, sources: Vec<Items>, paths: Paths) -> Registry {
    let mut r = Registry {
        names: libs.iter().map(|l| l.name).collect(),
        sources: Vec::new(),
        opened: Vec::new(),
        defs: FastMap::default(),
        declared: Vec::new(),
        paths,
        starts: Vec::new(),
        types: Vec::new(),
        outcome: OnceLock::new(),
    };
    let mut sources = sources.into_iter();
    for lib in libs {
        for (module, text, about, file) in lib.sources {
            if lib.declared {
                r.declared.push(module);
            }
            let items = sources.next().expect("the items of each source");
            r.sources.push(Source { module, text, about, file, items });
        }
        r.opened.extend(lib.opens.iter().map(|m| Sym::of_static(m)));
        r.defs.extend(lib.defs);
        r.starts.extend(lib.on_start);
        r.types.extend(lib.types);
    }
    r
}

/// The language's tables of the installed sources, each read once, the ones a table reads
/// before it: the foreign types, the traits, the types, the `extern` items with
/// their code, which is then checked, and the prelude.
fn build() -> Result<(), String> {
    crate::types::read_foreign_types()?;
    crate::types::traits::read_registered()?;
    crate::types::sums::read_postfix().as_ref().map_err(String::clone)?;
    super::builtins::read_table()?;
    for (b, full) in super::builtins::BUILTINS.iter().zip(super::builtins::fulls()) {
        check_code(&b.sig, *full, &b.imp, &installed().paths)?;
    }
    crate::parse::source::read_prelude()?;
    // A release build reads the methods of the implementations of registered sources when first
    // asked for; a debug build reads them here, so a library's errors in them show at install.
    if cfg!(debug_assertions) {
        crate::types::traits::read_all()?;
    }
    Ok(())
}

/// Checks the libraries `libs` as `install` does without installing them, the declarations of
/// their `extern` items read with the types and traits of the libraries installed.
pub fn check(libs: &[Library]) -> Result<(), Error> {
    let (sources, paths) = check_names(libs).map_err(Error::new)?;
    let mut items = sources.iter();
    for lib in libs {
        for (module, ..) in &lib.sources {
            let sigs = super::builtins::sigs_of(items.next().expect("the items of each source"), Sym::of_static(module));
            for (sig, full) in sigs.map_err(|e| Error::new(format!("the source of {module}: {e}")))? {
                if lib.declared {
                    continue;
                }
                let sig: &'static Sig = Box::leak(Box::new(sig));
                let (_, imp) = lib.defs.iter().find(|(n, _)| *n == full).expect("its code");
                check_code(sig, full, imp, &paths).map_err(Error::new)?;
            }
        }
    }
    Ok(())
}

/// Checks that the modules of the sources of `libs` are distinct, that each library opens only
/// its own, that every `extern` item, an `impl`'s too, has its code in its library and every
/// code an `extern` item, each once, and that the Rust types are those of the `foreign` items
/// of their library, each once, with its carrier and the path its item declares; gives the
/// items of each source and the Rust path each `extern` item declares.
fn check_names(libs: &[Library]) -> Result<(Vec<Items>, Paths), String> {
    let mut out = Vec::new();
    let mut paths = Paths::default();
    let mut modules: Vec<&str> = Vec::new();
    for lib in libs {
        let name = lib.name;
        let mut declared: Vec<Full> = Vec::new();
        let mut foreign: Vec<(Sym, Carrier, Option<Sym>)> = Vec::new();
        for (module, text, ..) in &lib.sources {
            if modules.contains(module) {
                return Err(format!("library {name}: module {module} has two sources"));
            }
            modules.push(module);
            let at = |e: String| format!("library {name}: the source of {module}: {e}");
            let mut items = Items::of(text).map_err(at)?;
            read_names(Sym::of_static(module), text, &mut items, &mut declared, &mut foreign, &mut paths).map_err(at)?;
            out.push(items);
        }
        if let Some(m) = lib.opens.iter().find(|m| !lib.sources.iter().any(|(s, ..)| s == *m)) {
            return Err(format!("library {name} opens module {m}, which is none of its sources"));
        }
        let mut seen: FastMap<Full, ()> = FastMap::with_capacity_and_hasher(declared.len(), Default::default());
        if let Some(d) = declared.iter().find(|d| seen.insert(**d, ()).is_some()) {
            return Err(format!("library {name}: {} is declared twice", crate::parse::lexer::host_name(&d.to_string())));
        }
        let mut coded: FastMap<Full, ()> = FastMap::with_capacity_and_hasher(lib.defs.len(), Default::default());
        for (n, _) in &lib.defs {
            let shown = || crate::parse::lexer::host_name(&n.to_string());
            if coded.insert(*n, ()).is_some() {
                return Err(format!("library {name}: the code of {} is registered twice", shown()));
            }
            if !seen.contains_key(n) {
                let n = &shown();
                let no = format!("its sources declare no extern {n}");
                return Err(format!("library {name}: the code of {n} is registered, and {no}"));
            }
        }
        if lib.declared && let Some((n, _)) = lib.defs.first() {
            return Err(format!("library {name} is declared without code, and the code of {} is registered", crate::parse::lexer::host_name(&n.to_string())));
        }
        if lib.declared && let Some(t) = lib.types.first() {
            return Err(format!("library {name} is declared without code, and a Rust type is registered for {}", t.name));
        }
        if let Some(d) = declared.iter().find(|d| !lib.declared && !coded.contains_key(*d)) {
            return Err(format!("library {name}: extern {} has no code: register it", crate::parse::lexer::host_name(&d.to_string())));
        }
        for (i, t) in lib.types.iter().enumerate() {
            let (n, path) = (t.name, t.path);
            if lib.types[..i].iter().any(|u| u.name == n) {
                return Err(format!("library {name}: the Rust type of {n} is registered twice"));
            }
            if t.carrier == Carrier::Word && t.in_width.is_none() {
                return Err(format!("library {name}: {path} ({n}) is carried as word: register it with Library::word"));
            }
            match foreign.iter().find(|(f, ..)| *f == n) {
                None => {
                    let what = format!("the foreign type {n}, which its sources do not declare");
                    return Err(format!("library {name}: {path} ({n}) is registered for {what}"));
                }
                Some((_, c, _)) if *c != t.carrier => {
                    let (c, rc) = (c.name(), t.carrier.name());
                    let rust = format!("{c}; its Rust type {path} is carried as {rc}");
                    let msg = format!("the foreign type {n} is carried as {rust}");
                    return Err(format!("library {name}: {msg}"));
                }
                Some((_, _, None)) => {
                    return Err(format!("library {name}: the foreign type {n} declares no Rust path: write (foreign @rust {path} ...)"));
                }
                Some((_, _, Some(d))) if !same_path(d, path) => {
                    return Err(format!("library {name}: the foreign type {n} is declared @rust {d}, and its Rust type is {path}"));
                }
                Some(_) => {}
            }
        }
        if let Some((t, ..)) = foreign.iter().find(|(n, ..)| !lib.declared && !lib.types.iter().any(|t| *n == t.name)) {
            let none = "has no Rust type: register it (Library::foreign)";
            return Err(format!("library {name}: the foreign type {t} {none}"));
        }
    }
    Ok((out, paths))
}

/// Whether the Rust path `registered` (`rust_path!`) is the path `declared`, written without
/// spaces: equal, a declared `crate::` standing for the crate it is registered from, the type
/// arguments of a generic function registered at them left out.
fn same_path(declared: &str, registered: &str) -> bool {
    if declared == registered {
        return true;
    }
    let (declared, mut registered) = match declared.strip_prefix("crate::") {
        Some(rest) => match registered.split_once("::") {
            Some((_, r)) => (rest, r),
            None => return false,
        },
        None => (declared, registered),
    };
    let r = registered.as_bytes();
    let mut i = 0;
    for d in declared.bytes() {
        while r.get(i) == Some(&b' ') {
            i += 1;
        }
        match r.get(i) {
            Some(c) if *c == d => i += 1,
            _ => return false,
        }
    }
    registered = &registered[i..];
    let rest = registered.trim();
    rest.is_empty() || rest.strip_prefix("::").is_some_and(|r| r.trim_start().starts_with('<') && r.ends_with('>'))
}

/// The Rust path `p` (`rust_path!`) without spaces and without the type arguments a generic
/// function is registered at.
pub(crate) fn plain_path(p: &str) -> String {
    let p: String = p.chars().filter(|c| !c.is_whitespace()).collect();
    match p.find("::<") {
        Some(at) if p.ends_with('>') => p[..at].to_string(),
        _ => p,
    }
}

/// The Rust paths the registered sources declare, by module: those `@rust` writes, by name, and
/// the source's `(rust MODULE)`.
#[derive(Default)]
pub(crate) struct Paths(FastMap<Sym, ModulePaths>);

#[derive(Default)]
struct ModulePaths {
    module: Option<Sym>,
    written: FastMap<Sym, Sym>,
    /// The Rust paths of the foreign types it declares, by name.
    foreign: FastMap<Sym, Sym>,
}

impl Paths {
    /// The Rust path of the `extern` item declared `sig`: its `@rust PATH`, else `MODULE::NAME`
    /// of its source's `(rust MODULE)` for a name, a method's without its impl, that is a Rust
    /// identifier.
    pub(crate) fn of(&self, sig: &Sig) -> Option<Sym> {
        self.named(sig.full_name())
    }

    /// `of` for the item of full name `full`.
    pub(crate) fn named(&self, full: Full) -> Option<Sym> {
        thread_local! {
            static MADE: std::cell::RefCell<FastMap<Full, Option<Sym>>> = Default::default();
        }
        let m = self.0.get(&full.module)?;
        m.written.get(&full.name).copied().or_else(|| {
            if let Some(p) = MADE.with_borrow(|t| t.get(&full).copied()) {
                return p;
            }
            let name = method_name(&full.name);
            let p = m.module.filter(|_| is_ident(name)).map(|m| Sym::of_fmt(format_args!("{m}::{name}")));
            MADE.with_borrow_mut(|t| t.insert(full, p));
            p
        })
    }

    /// The Rust path the `foreign` item of the type `name` declares.
    pub(crate) fn foreign(&self, name: Sym) -> Option<&'static str> {
        self.0.values().find_map(|m| m.foreign.get(&name)).map(|p| p.as_str())
    }

    /// Whether the Rust path the `extern` item of full name `full` declares (`of`) is
    /// `registered`: else the path it declares, `None` where it declares none.
    fn check(&self, full: Full, registered: &str) -> Result<(), Option<String>> {
        let m = self.0.get(&full.module).ok_or(None)?;
        if let Some(p) = m.written.get(&full.name) {
            return if same_path(p, registered) { Ok(()) } else { Err(Some(p.to_string())) };
        }
        let name = method_name(&full.name);
        let module = m.module.filter(|_| is_ident(name)).ok_or(None)?;
        let r = without_args(registered).strip_suffix(name).and_then(|r| r.trim_end().strip_suffix("::"));
        match r.is_some_and(|r| same_path(&module, r)) {
            true => Ok(()),
            false => Err(Some(format!("{module}::{name}"))),
        }
    }
}

/// The Rust path `r` (`rust_path!`) without the type arguments a generic function is
/// registered at.
fn without_args(r: &str) -> &str {
    let r = r.trim_end();
    match r.find('<') {
        Some(i) if r.ends_with('>') => r[..i].trim_end().strip_suffix("::").map_or(r, str::trim_end),
        _ => r,
    }
}

/// The name of a method `(TRAIT TYPE).NAME` without its impl, any other name as it is.
fn method_name(name: &str) -> &str {
    name.rsplit_once(").").map_or(name, |(_, n)| n)
}

fn is_ident(name: &str) -> bool {
    name.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') && name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

/// Reads the `extern` items of `items`, the source of `module`, and adds to `declared` their
/// full names and those of the `extern` methods of its `impl` items, to `paths` the Rust paths
/// it writes, and to `foreign` its foreign types with their Rust paths.
fn read_names(
    module: Sym,
    text: &'static str,
    items: &mut Items,
    declared: &mut Vec<Full>,
    foreign: &mut Vec<(Sym, Carrier, Option<Sym>)>,
    paths: &mut Paths,
) -> Result<(), String> {
    use crate::parse::lexer::lex;
    use crate::parse::reader::{foreign_item, foreign_item_static, impl_head, impl_head_static, rust_item, rust_item_static};
    let at = |n: usize| move |e: String| format!("line {n}: {e}");
    if let Some((n, ..)) = items.rust.get(1) {
        return Err(at(*n)("a source has one (rust MODULE)".into()));
    }
    let module_path = match (items.rust.first(), items.rust_spans.first()) {
        (Some((n, ..)), Some(span)) => Some(read_item(text, span.clone(), &items.lexed, rust_item_static, rust_item).map_err(at(*n))?),
        _ => None,
    };
    for ((n, ..), span) in items.crates.iter().zip(&items.crate_spans) {
        let src = &text[span.clone()];
        let one = || one_line(src);
        let toks = items.lexed.at(span.start).map_or_else(|| lex(src), |t| Ok(t.to_vec()));
        let c = toks.and_then(|t| crate::parse::reader::crate_item(&t, src)).or_else(|_| lex(&one()).and_then(|t| crate::parse::reader::crate_item(&t, &one()))).map_err(at(*n))?;
        if items.crate_read.iter().any(|d| d.name == c.name) {
            return Err(at(*n)(format!("crate \"{}\" is written twice", c.name)));
        }
        items.crate_read.push(c);
    }
    let mut own = ModulePaths { module: module_path, written: FastMap::default(), foreign: FastMap::default() };
    items.read_externs(text)?;
    let symbol = |name: &str| format!("extern {}: an operator's extern writes @rust PATH, since its symbol is no Rust name", crate::parse::lexer::written_name(name));
    for e in &mut items.read {
        declared.push(Full::new(module, e.name));
        if e.path.is_none() && crate::parse::lexer::is_operator_name(&e.name) {
            return Err(symbol(&e.name));
        }
        if let Some(p) = e.path.take() {
            own.written.insert(e.name, p);
        }
    }
    for ((n, ..), span) in items.impls.iter().zip(&items.impl_spans) {
        // Read from its text, as the prelude's reading of it does.
        let src = &text[span.clone()];
        let item = src;
        let head_part = crate::types::traits::impl_head_part(item);
        let whole = items.lexed.at(span.start).map_or_else(|| lex(src).ok(), |t| Some(t.to_vec())).filter(|_| !head_part.contains('"'));
        let (attrs, written_tr, head) = match &whole {
            Some(t) => impl_head_static(t, src),
            None => impl_head(&lex(head_part).map_err(at(*n))?, head_part),
        }
        .map_err(at(*n))?;
        let tr = match crate::parse::names::qualified(&written_tr) {
            Some((_, t)) => Sym::of(t),
            None => written_tr,
        };
        let spaced = whole.as_deref().map_or_else(|| crate::types::traits::spaced(item), crate::types::traits::spaced_tokens);
        // Without a string, the parentheses of the tokens are those of the text.
        let texts = (whole.is_none() || spaced || item.contains('"')).then(|| crate::types::traits::inner_items(item, 1));
        let ranges = whole.as_deref().map(|t| crate::types::traits::inner_token_ranges(t, 1)).filter(|p| texts.as_ref().is_none_or(|s| p.len() == s.len()));
        let parts: Option<Vec<&[crate::parse::lexer::Token<'static>]>> = ranges.as_ref().map(|rs| rs.iter().map(|r| &whole.as_deref().expect("the tokens of the parts")[r.clone()]).collect());
        let count = parts.as_ref().map_or_else(|| texts.as_ref().map_or(0, Vec::len), Vec::len);
        let mut read = Vec::new();
        for j in 0..count {
            let is_extern = match (&parts, &texts) {
                (_, Some(s)) => s[j].starts_with("(extern"),
                (Some(p), None) => crate::types::traits::starts_extern(p[j]),
                (None, None) => false,
            };
            if !is_extern {
                continue;
            }
            let mut e = match &parts {
                Some(p) => crate::parse::reader::extern_head_static(p[j], src),
                None => {
                    let sub = texts.as_ref().expect("the items as written")[j];
                    crate::parse::reader::extern_head(&lex(sub).map_err(at(*n))?, sub)
                }
            }
            .map_err(at(*n))?;
            if e.path.is_none() && crate::parse::lexer::is_operator_name(&e.name) {
                return Err(at(*n)(symbol(&e.name)));
            }
            let (t, h, m) = (tr.as_str(), head.as_str(), e.name.as_str());
            let mut full = String::with_capacity(t.len() + h.len() + m.len() + 4);
            for part in ["(", t, " ", h, ").", m] {
                full.push_str(part);
            }
            let name = Sym::of(&full);
            declared.push(Full::new(module, name));
            if let Some(p) = e.path.take() {
                own.written.insert(name, p);
            }
            read.push(e);
        }
        drop(parts);
        let read = match (whole, ranges) {
            (Some(toks), Some(parts)) => Some(ImplRead { toks, attrs, tr: written_tr, head, parts, externs: read, spaced }),
            _ => None,
        };
        items.impl_read.push(read);
    }
    for ((n, ..), span) in items.foreign.iter().zip(&items.foreign_spans) {
        let f = read_item(text, span.clone(), &items.lexed, foreign_item_static, foreign_item).map_err(at(*n))?;
        let unknown = || at(*n)(format!("{}: unknown carrier {}", f.name, f.carrier));
        let carrier = Carrier::named(&f.carrier).ok_or_else(unknown)?;
        let path = f.path.or_else(|| own.module.filter(|_| is_ident(&f.name)).map(|m| Sym::of_fmt(format_args!("{m}::{}", f.name))));
        if let Some(p) = path {
            own.foreign.insert(f.name, p);
        }
        foreign.push((f.name, carrier, path));
    }
    paths.0.insert(module, own);
    Ok(())
}

/// Checks that the code of the `extern` item declared `sig` fits it: it gives a `Tail` where a
/// parameter is `@tail`, and runs a typed host function as `check_rust` checks.
fn check_code(sig: &Sig, full: Full, imp: &Impl, paths: &Paths) -> Result<(), String> {
    let tails = sig.params.iter().any(|p| p.tail);
    match imp {
        Impl::Native(f) if tails && f.choose().is_none() => {
            let how = "a parameter is @tail, so its code is a typed host function that gives a Tail";
            return Err(format!("{}: {how}", sig.decl_full()));
        }
        Impl::Native(f) if !tails && f.choose().is_some() => {
            let how = "its code gives a Tail, so a function parameter is @tail";
            return Err(format!("{}: {how}", sig.decl_full()));
        }
        _ => {}
    }
    check_rust(sig, full, imp, paths)
}

/// Checks that each trait a constraint of `sig` names declares its Rust trait, and that the
/// typed host function `imp` runs, where it runs one, is the one at the Rust path its item
/// declares (`paths`), takes a dictionary for each constraint (but one on the type of a parameter
/// `x:a...` whose arguments each have a type of their own, which come with theirs) after the
/// context, then the carriers, functions, and Rust types of foreign types that `sig` declares,
/// and gives what it declares.
pub(crate) fn check_rust(sig: &Sig, full: Full, imp: &Impl, paths: &Paths) -> Result<(), String> {
    if let Some((_, t)) = sig.wheres.iter().find(|(_, t)| t.rust.is_none()) {
        return Err(format!("{}: trait {} declares no Rust trait: write (trait @rust PATH ({} a) ...) in its source", sig.decl_full(), t.full(), t.name));
    }
    let Impl::Native(f) = imp else { return Ok(()) };
    let Some(typed) = f.typed() else { return Ok(()) };
    let bad = |what: String| Err(format!("{}: {} ({}) {what}", sig.decl_full(), typed.path, typed.sig));
    if crate::types::sums::postfix().is_none() && typed.params.iter().chain([&typed.result]).any(has_opt) {
        return bad(format!("takes or gives an Option, and {}", crate::types::sums::no_postfix()));
    }
    if let Some(i) = typed.params.iter().position(|s| *s == Shape::Cx) {
        return bad(format!("takes the context as parameter {}: a host function takes it first", i + 1));
    }
    let each = sig.each();
    let dicts = sig.wheres.iter().filter(|(v, _)| Some(*v) != each).count();
    let taken = typed.params.iter().take_while(|s| **s == Shape::Dict).count();
    if taken != dicts || typed.params[taken..].contains(&Shape::Dict) {
        return bad(format!("takes {taken} dictionaries right after the context; it takes one for each constraint of the declaration, {dicts}"));
    }
    let given = &typed.params[taken..];
    let declared: Vec<&crate::types::Param> = sig.params.iter().chain(&sig.last).collect();
    if declared.len() != given.len() {
        return bad(format!("takes {} parameters", given.len()));
    }
    let mut params = given.iter().zip(&declared).enumerate();
    if let Some((i, (s, _))) = params.find(|(_, (s, p))| !fits_param(s, p, each)) {
        return bad(format!("takes {s} as parameter {}", i + 1));
    }
    let gives = match &typed.result {
        Shape::Tail(a) => sig.params.iter().filter(|p| p.tail).all(|p| matches!(&p.ty, Ty::Fn(x, _) if fits(a, x))),
        r => fits(r, &sig.result),
    };
    if !gives {
        return bad(format!("gives {}", typed.result));
    }
    match paths.check(full, typed.path) {
        Ok(()) => Ok(()),
        Err(None) => bad("is registered, and its item declares no Rust path: write (rust MODULE) in its source or @rust PATH on it".into()),
        Err(Some(p)) => bad(format!("is registered, and its item declares the Rust path {p}")),
    }
}

/// Whether a host function's parameter of the shape `s` takes the arguments of `p`: a
/// parameter written `...` takes them as a slice, a `@tail` one as a `TailParam`, one whose
/// arguments each have a type of their own (of the variable `each`) as values with their
/// dictionaries.
fn fits_param(s: &Shape, p: &crate::types::Param, each: Option<u32>) -> bool {
    match (s, p.rep, &p.ty) {
        _ if p.literal => *s == Shape::Str,
        (Shape::TailParam(a), _, Ty::Fn(x, _)) => p.tail && fits(a, x),
        (Shape::TailParam(_), ..) => false,
        _ if p.tail => false,
        (Shape::Many(a), crate::types::Rep::Many, Ty::Var(v)) if Some(*v) == each => matches!(**a, Shape::Apply(_)),
        (Shape::Many(s), crate::types::Rep::Many, t) => fits(s, t),
        (Shape::Many(_), ..) | (_, crate::types::Rep::Many, _) => false,
        (s, _, t) => fits(s, t),
    }
}

/// Whether values of the shape `s` hold an Option.
fn has_opt(s: &Shape) -> bool {
    match s {
        Shape::Opt(_) => true,
        Shape::Seq(a) | Shape::Cond(a) | Shape::Many(a) | Shape::TailParam(a) | Shape::Tail(a) | Shape::Apply(a) => has_opt(a),
        Shape::Step(a, b) => has_opt(a) || has_opt(b),
        Shape::Tuple(ss) => ss.iter().any(has_opt),
        Shape::Any | Shape::Word | Shape::Float | Shape::Str | Shape::Obj(..) | Shape::Cx | Shape::Dict | Shape::Nothing => false,
    }
}

/// Whether Rust values of the shape `s` are the values of the type `t`.
fn fits(s: &Shape, t: &Ty) -> bool {
    let carried = |c: Carrier| matches!(t, Ty::Foreign(e, _) if e.ty().carrier == c);
    match (s, t) {
        (Shape::Any, _) => true,
        (Shape::Nothing, t) => *t == Ty::Nothing,
        (Shape::Opt(s), t) => t.opt_of().is_some_and(|x| fits(s, x)),
        (Shape::Tuple(ss), Ty::Tuple(ts)) => {
            ss.len() == ts.len() && ss.iter().zip(ts.iter()).all(|(s, t)| fits(s, t))
        }
        (Shape::Seq(s), Ty::Foreign(_, args)) => {
            carried(Carrier::Seq) && args.first().is_some_and(|a| fits(s, a))
        }
        (Shape::Word, _) => carried(Carrier::Word),
        (Shape::Float, _) => carried(Carrier::Float),
        (Shape::Str, _) => carried(Carrier::Str),
        (Shape::Obj(id, _), Ty::Foreign(e, _)) => {
            let rust = installed().rust_type(e.name());
            carried(Carrier::Obj) && rust.is_some_and(|r| r.id == *id)
        }
        (Shape::Step(a, b), Ty::Fn(x, y)) => fits(a, x) && fits(b, y),
        (Shape::Cond(a), Ty::Fn(x, y)) => fits(a, x) && y.carrier() == Some(Carrier::Word),
        _ => false,
    }
}

/// What a library's `on_start` is given: the global variables of the program starting, those
/// of code compiled to Rust where it is that program.
pub struct Start(Option<&'static [(Full, Global)]>);

impl Start {
    /// The global variable of full name `full` where the program defines it; of a compiled
    /// program, one whose type holds no function value.
    pub fn global(&self, full: Full) -> Option<Global> {
        match self.0 {
            None => crate::interp::vars::position(full).filter(|i| crate::interp::vars::is_defined(*i)).map(|i| Global(GlobalAt::Var(i))),
            Some(gs) => gs.iter().find(|(n, _)| *n == full).map(|(_, g)| *g),
        }
    }
}

/// A global variable a program defines (`Start::global`, `Compiled::global`): one of the
/// in-process run's table, or of code compiled to Rust.
#[derive(Clone, Copy, Debug)]
pub struct Global(pub(crate) GlobalAt);

#[derive(Clone, Copy)]
pub(crate) enum GlobalAt {
    Var(usize),
    /// The variable of that number of compiled code, a number in the cell.
    Word(usize, &'static std::thread::LocalKey<crate::rt::WordCell>),
    /// The variable of that number of compiled code of another type, read and bound as a value.
    Value(usize, fn() -> crate::interp::eval::Value, fn(crate::interp::eval::Value)),
}

impl std::fmt::Debug for GlobalAt {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            GlobalAt::Var(i) => write!(f, "Var({i})"),
            GlobalAt::Word(i, _) => write!(f, "Word({i})"),
            GlobalAt::Value(i, ..) => write!(f, "Value({i})"),
        }
    }
}

impl Global {
    pub(crate) const fn compiled(i: usize, cell: &'static std::thread::LocalKey<crate::rt::WordCell>) -> Global {
        Global(GlobalAt::Word(i, cell))
    }

    pub(crate) const fn compiled_value(i: usize, read: fn() -> crate::interp::eval::Value, bind: fn(crate::interp::eval::Value)) -> Global {
        Global(GlobalAt::Value(i, read, bind))
    }

    /// The number it holds in the scope under way; `None` where it holds none, as outside any
    /// run.
    #[inline]
    pub fn word(self) -> Option<u64> {
        match self.0 {
            GlobalAt::Var(i) => crate::interp::vars::get(i),
            GlobalAt::Word(_, c) => c.with(crate::rt::WordCell::held),
            GlobalAt::Value(_, read, _) => match read() {
                crate::interp::eval::Value::Word(n) => Some(n),
                _ => None,
            },
        }
    }

    /// The value it holds in the scope under way, a placeholder where it holds none.
    pub fn value(self) -> crate::interp::eval::Value {
        match self.0 {
            GlobalAt::Var(i) => crate::interp::vars::value(i),
            GlobalAt::Word(..) => self.word().map_or(crate::interp::eval::Value::Nothing, crate::interp::eval::Value::Word),
            GlobalAt::Value(_, read, _) => read(),
        }
    }

    /// `f` with the variable holding `v`, as an assignment in a sequence of its own would run
    /// it: the value it held comes back after `f`.
    pub fn with<R>(self, v: crate::interp::eval::Value, f: impl FnOnce() -> R) -> R {
        match self.0 {
            GlobalAt::Var(i) => crate::interp::vars::in_scope(|| {
                crate::interp::vars::bind(i, v);
                f()
            }),
            GlobalAt::Word(i, c) => {
                let _scope = crate::rt::scope::Scope::open();
                crate::rt::scope::set_word(i, c, super::rep::word(&v));
                f()
            }
            GlobalAt::Value(_, _, bind) => {
                let _scope = crate::rt::scope::Scope::open();
                bind(v);
                f()
            }
        }
    }
}

/// Runs the `on_start` of each library, as a program starts.
pub(crate) fn start() {
    for f in &installed().starts {
        f(&Start(None));
    }
}

/// Whether a library installed has an `on_start`.
pub(crate) fn starts() -> bool {
    INSTALLED.get().is_some_and(|r| !r.starts.is_empty())
}

/// Runs the `on_start` of each library installed, as a program compiled to Rust whose global
/// variables hosts read are `globals` starts.
pub(crate) fn start_compiled(globals: &'static [(Full, Global)]) {
    if let Some(r) = INSTALLED.get() {
        for f in &r.starts {
            f(&Start(Some(globals)));
        }
    }
}
