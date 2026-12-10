//! Reads tokens into the syntax tree (`syntax`): `a |> b` separates steps, items written side by
//! side in parentheses are a call, `,` separates the positions of a tuple, `NAME = VALUE`
//! assigns, and expressions bind tighter than the side by side items (`(any mul > 1)`).

use crate::sema::defs::{DefKind, Role};
use super::lexer::{self, NumForm, Spacing, Tok, Token, show_tok, sym_tok};
use crate::sym::{Full, Sym};
use super::syntax::{DefItem, Head, Lhs, Node, OpPart, Pipeline, Stage, Syn, TypeToks};
use crate::types::{Elem, Ty};
use std::sync::Arc;

pub(crate) const NO_ASSIGN: &str = "an assignment is a step; compare with ==";

struct Reader<'t> {
    toks: &'t [Token<'t>],
    /// The text `toks` are lexed from, which gives a type's text as written.
    src: &'t str,
    /// The text a message of a type read writes: the type's, or `src`.
    whole: &'t str,
    at: usize,
    /// Reading a pattern of a `case`, where `NAME:TYPE` binds a function variable.
    pattern: bool,
    /// What is left of the symbol run at `at` where a type took the start of it (`:<` in
    /// `g:<none | some: a>`), and where in `src` it starts.
    rest: Option<(Tok<'t>, usize)>,
    /// The token the item before starts at, where the item read follows one in its step.
    loose: Option<usize>,
    /// `toks` and `src` where they are a registered source's, whose names are interned without a
    /// copy.
    statics: Option<(&'t [Token<'static>], &'static str)>,
}

impl<'t> Reader<'t> {
    fn new(toks: &'t [Token<'t>], src: &'t str) -> Reader<'t> {
        Reader { toks, src, whole: src, at: 0, pattern: false, rest: None, loose: None, statics: None }
    }

    fn of_static(toks: &'t [Token<'static>], src: &'static str) -> Reader<'t> {
        Reader { toks, src, whole: src, at: 0, pattern: false, rest: None, loose: None, statics: Some((toks, src)) }
    }

    fn tok(&self, i: usize) -> Option<&'t Tok<'t>> {
        self.toks.get(i).map(|t| &t.tok)
    }
}

/// What a type's names are read by: the letters of the type variables of the declaration read,
/// and the alias whose body is read with its number of parameters, whose name refers to itself
/// (`recursive` set where it does).
pub(crate) struct TypeCx<'v> {
    pub(crate) vars: Option<&'v mut Vec<char>>,
    pub(crate) this: Option<(&'v str, usize)>,
    pub(crate) recursive: bool,
}

/// What a name in a type names besides a foreign type.
enum Named {
    /// The alias whose body is read, which has that many parameters.
    This(usize),
    Alias(Arc<crate::types::sums::Alias>),
}

/// The type `t` holds, its names read by `cx`, and whether it is a function in parentheses.
pub(crate) fn read_type(t: &TypeToks<'_>, cx: &mut TypeCx<'_>) -> Result<(Ty, bool), String> {
    let mut r = Reader::new(t.toks, t.src);
    r.whole = t.text();
    if let Some(Token { tok: Tok::Sym(s, sp), start, .. }) = t.toks.first()
        && t.start > *start as usize
    {
        r.rest = Some((sym_tok(&s[t.start - *start as usize..], Spacing { before: false, after: sp.after }), t.start));
    }
    let read = r.ty(Some(cx), "a type")?;
    let done = match &r.rest {
        Some((_, at)) => r.at + 1 == t.toks.len() && *at == t.end,
        None => r.at == t.toks.len() && t.toks.last().is_none_or(|l| l.end as usize <= t.end),
    };
    match done {
        true => Ok(read),
        false => Err(r.unknown_whole()),
    }
}

/// The error of the type `w`, which names no type.
fn unknown(w: &str) -> String {
    format!("unknown type {w}; known: {}", crate::types::known_types())
}

/// The type variable the word `w` is where `cx` takes new ones.
fn word(cx: &mut TypeCx<'_>, w: &str) -> Result<Ty, String> {
    let mut cs = w.chars();
    if let (Some(c), None, Some(vars)) = (cs.next(), cs.next(), cx.vars.as_mut())
        && c.is_ascii_lowercase()
    {
        let i = vars.iter().position(|v| *v == c).unwrap_or_else(|| {
            vars.push(c);
            vars.len() - 1
        });
        return Ok(Ty::Var(i as u32));
    }
    Err(unknown(w))
}

/// The pipeline `toks` hold, a top-level statement or the text of a pipeline, lexed from `src`.
pub(crate) fn statement<'t>(toks: &'t [Token<'t>], src: &'t str) -> Result<Pipeline<'t>, String> {
    let mut r = Reader::new(toks, src);
    let p = r.pipeline()?;
    r.end()?;
    Ok(p)
}

/// The right side of an assignment `toks` hold, lexed from `src`.
pub(crate) fn value<'t>(toks: &'t [Token<'t>], src: &'t str) -> Result<Syn<'t>, String> {
    let mut r = Reader::new(toks, src);
    let e = r.rhs()?;
    r.end()?;
    Ok(e)
}

/// The item that starts at the token `at` of `toks` (lexed from `src`) as an error writes it
/// (`Syn::text`).
pub(crate) fn item_text(toks: &[Token<'_>], src: &str, at: usize) -> String {
    let mut r = Reader::new(toks, src);
    r.at = at;
    r.item().map_or_else(|_| show_tok(r.tok(at)), |x| x.text())
}

/// The definition item `toks` hold, `s` its text.
pub(crate) fn definition<'t>(toks: &'t [Token<'t>], s: &'t str) -> Result<DefItem<'t>, String> {
    let mut r = Reader::new(toks, s);
    let head = r.head(s, true)?;
    let body = match r.tok(r.at) {
        Some(Tok::Close) => None,
        _ => Some(r.pipeline()?),
    };
    r.expect(Tok::Close, ")")?;
    r.end()?;
    if let Some(role) = head.role {
        let what = || {
            let written: Vec<_> = std::iter::once(&head.name).chain(&head.params).map(|s| s.as_str()).collect();
            format!("def {} ({})", role.attr(), written.join(" "))
        };
        if head.params.len() != role.arity() {
            return Err(format!("{}: {}", what(), role.shape()));
        }
        if body.is_none() {
            return Err(format!("{}: a {} def has a body, the value it gives", what(), role.attr()));
        }
    }
    Ok(DefItem { head, body })
}

/// The key of the function the operator `name` names written before its operand (`@prefix`).
fn prefixed_sym(name: Sym, what: &str) -> Result<Sym, String> {
    match lexer::is_operator_name(&name) {
        true => Ok(lexer::prefix_sym(name)),
        false => Err(format!("{what} @prefix ({name} ...): only an operator's name is written before its operand")),
    }
}

/// The error of a def written with `@inline` and the attribute of `role`.
fn inline_role(role: Role) -> String {
    let a = role.attr();
    format!("def {a}: a {a} def is @inline already; write {a} alone, without @inline")
}

/// An `extern` declaration as written: its attributes, its name, each parameter's name, type
/// and whether it is written one or more times (`...`), the positions of the parameters written
/// `@tail`, and its result.
pub(crate) struct Extern {
    pub(crate) attrs: Vec<Sym>,
    /// The Rust path written after `@rust`.
    pub(crate) path: Option<Sym>,
    pub(crate) name: Sym,
    /// Each parameter's name, its type as written (empty for `@literal`) and whether it is
    /// written `...`.
    pub(crate) params: Vec<(Sym, Sym, bool)>,
    pub(crate) tails: Vec<usize>,
    /// The parameters written `@literal NAME`, without a type.
    pub(crate) literals: Vec<usize>,
    pub(crate) result: Option<Sym>,
    /// The constraints after `where`: each letter and the trait names it needs.
    pub(crate) wheres: Vec<(Sym, Vec<Sym>)>,
}

/// A method of a `trait` item as written, with the Rust name its `@rust NAME` gives.
pub(crate) struct MethodDecl {
    pub(crate) attrs: Vec<Sym>,
    pub(crate) rust: Option<Sym>,
    pub(crate) name: Sym,
    pub(crate) params: Vec<(Sym, Sym, bool)>,
    pub(crate) result: Option<Sym>,
}

/// A `trait` item as written: its attributes, the Rust path of its `@rust PATH`, its name, its
/// parameters and its methods.
pub(crate) struct TraitDecl {
    pub(crate) attrs: Vec<Sym>,
    pub(crate) rust: Option<Sym>,
    pub(crate) name: Sym,
    pub(crate) params: Vec<Sym>,
    pub(crate) methods: Vec<MethodDecl>,
}

/// The `trait` item `toks` hold, `(trait [@ATTR] (NAME a) METHOD ...)`, lexed from `src`.
pub(crate) fn trait_item(toks: &[Token<'_>], src: &str) -> Result<TraitDecl, String> {
    trait_of(Reader::new(toks, src))
}

/// `trait_item` of a registered source's tokens.
pub(crate) fn trait_item_static(toks: &[Token<'static>], src: &'static str) -> Result<TraitDecl, String> {
    trait_of(Reader::of_static(toks, src))
}

fn trait_of(mut r: Reader<'_>) -> Result<TraitDecl, String> {
    let bad = |r: &Reader| format!("expected (trait [@ATTR] (NAME a) (METHOD PARAM:TYPE ...) RESULT ...), found {}", r.found());
    if !matches!(r.next().as_deref(), Some(Tok::Open)) || !matches!(r.next().as_deref(), Some(Tok::Name(n)) if *n == "trait") {
        return Err(bad(&r));
    }
    let (attrs, rust) = r.attrs()?;
    if !matches!(r.next().as_deref(), Some(Tok::Open)) {
        return Err(bad(&r));
    }
    let name = r.name_sym("a trait name after (trait (")?;
    let mut params = Vec::new();
    while !matches!(r.peek(), Some(Tok::Close)) {
        params.push(r.name_sym(|| format!("a letter or ) in (trait ({name} ...)"))?);
    }
    r.bump();
    let mut methods = Vec::new();
    while !matches!(r.peek(), Some(Tok::Close)) {
        let (mut attrs, method_rust) = r.attrs()?;
        let (mut name, params, param_attrs) = r.signature("(trait")?;
        if let Some(i) = attrs.iter().position(|a| *a == "prefix") {
            attrs.remove(i);
            name = prefixed_sym(name, "method")?;
        }
        if let Some((_, a)) = param_attrs.first() {
            return Err(format!("{name}: @{a}: the parameters of a method take no attributes"));
        }
        let result = match r.peek() {
            Some(Tok::Close | Tok::At) | None => None,
            _ => Some(r.type_sym_text()?),
        };
        methods.push(MethodDecl { attrs, rust: method_rust, name, params, result });
    }
    r.bump();
    r.end()?;
    if methods.is_empty() {
        return Err(format!("trait {name} has no methods: write (trait ({name} a) (METHOD PARAM:TYPE ...) RESULT)"));
    }
    Ok(TraitDecl { attrs, rust, name, params, methods })
}

/// The head of the `impl` item `toks` hold, `(impl @ATTR ... (TRAIT TYPE) ...)`: its attributes,
/// the trait's name and the type as written; `src` the text `toks` are lexed from.
pub(crate) fn impl_head(toks: &[Token<'_>], src: &str) -> Result<(Vec<Sym>, Sym, Sym), String> {
    impl_head_of(Reader::new(toks, src))
}

/// `impl_head` of a registered source's tokens.
pub(crate) fn impl_head_static(toks: &[Token<'static>], src: &'static str) -> Result<(Vec<Sym>, Sym, Sym), String> {
    impl_head_of(Reader::of_static(toks, src))
}

fn impl_head_of(mut r: Reader<'_>) -> Result<(Vec<Sym>, Sym, Sym), String> {
    let bad = |r: &Reader| format!("expected (impl (TRAIT TYPE) (def ...) ...), found {}", r.found());
    if !matches!(r.next().as_deref(), Some(Tok::Open)) || !matches!(r.next().as_deref(), Some(Tok::Name(n)) if *n == "impl") {
        return Err(bad(&r));
    }
    let mut attrs = Vec::new();
    while matches!(r.peek(), Some(Tok::At)) {
        r.bump();
        attrs.push(r.name_sym("an attribute after @")?);
    }
    if !matches!(r.next().as_deref(), Some(Tok::Open)) {
        return Err(bad(&r));
    }
    let name = r.name_sym("a trait name after (impl (")?;
    let start = r.pos();
    let ty = match r.plain_type() {
        Some(t) if matches!(r.peek(), Some(Tok::Close) | None) => t,
        Some(_) => r.type_args(start)?,
        None => {
            r.postfix(None, "a type after the trait")?;
            r.type_args(start)?
        }
    };
    r.expect(Tok::Close, ") after the type of the impl")?;
    Ok((attrs, name, ty))
}

/// The `extern` declaration `toks` hold, lexed from `src`.
pub(crate) fn extern_item(toks: &[Token<'_>], src: &str) -> Result<Extern, String> {
    Reader::new(toks, src).extern_item()
}

/// `extern_item` of a registered source's tokens.
pub(crate) fn extern_item_static(toks: &[Token<'static>], src: &'static str) -> Result<Extern, String> {
    Reader::of_static(toks, src).extern_item()
}

/// What `install` reads of an `extern` method of an implementation in a registered source, its
/// parameters and result read when the method is first asked for.
pub(crate) struct ExternHead {
    pub(crate) name: Sym,
    /// The Rust path written after `@rust`.
    pub(crate) path: Option<Sym>,
    /// The constraints after `where`: each letter and the trait names it needs.
    pub(crate) wheres: Vec<(Sym, Vec<Sym>)>,
}

/// The `extern` item `toks` hold, lexed from `src`, read as far as `ExternHead` needs.
pub(crate) fn extern_head(toks: &[Token<'_>], src: &str) -> Result<ExternHead, String> {
    Reader::new(toks, src).extern_head()
}

/// `extern_head` of a registered source's tokens.
pub(crate) fn extern_head_static(toks: &[Token<'static>], src: &'static str) -> Result<ExternHead, String> {
    Reader::of_static(toks, src).extern_head()
}

/// A `foreign` item as read: its attributes, the Rust path after `@rust`, the type's name, its
/// parameters and its carrier.
pub(crate) struct ForeignItem {
    pub(crate) attrs: Vec<Sym>,
    pub(crate) path: Option<Sym>,
    pub(crate) name: Sym,
    pub(crate) params: Vec<Sym>,
    pub(crate) carrier: Sym,
}

/// The `foreign` item `toks` hold, `(foreign [@ATTR ...] NAME CARRIER)` or
/// `(foreign [@ATTR ...] (NAME PARAM ...) CARRIER)`, lexed from `src`.
pub(crate) fn foreign_item(toks: &[Token<'_>], src: &str) -> Result<ForeignItem, String> {
    foreign_of(Reader::new(toks, src))
}

/// `foreign_item` of a registered source's tokens.
pub(crate) fn foreign_item_static(toks: &[Token<'static>], src: &'static str) -> Result<ForeignItem, String> {
    foreign_of(Reader::of_static(toks, src))
}

fn foreign_of(mut r: Reader<'_>) -> Result<ForeignItem, String> {
    let bad = |r: &Reader| format!("expected (foreign [@ATTR ...] NAME CARRIER) or (foreign [@ATTR ...] (NAME PARAM ...) CARRIER), found {}", r.found());
    if !matches!(r.next().as_deref(), Some(Tok::Open)) || !matches!(r.next().as_deref(), Some(Tok::Name(n)) if *n == "foreign") {
        return Err(bad(&r));
    }
    let (attrs, path) = r.attrs()?;
    let (name, params) = match r.peek() {
        Some(Tok::Open) => {
            r.bump();
            let name = r.name_sym("a type name after (foreign (")?;
            let mut params = Vec::new();
            while !matches!(r.peek(), Some(Tok::Close)) {
                params.push(r.name_sym(|| format!("a type parameter or ) in (foreign ({name} ...)"))?);
            }
            r.bump();
            if params.is_empty() {
                return Err(format!("(foreign ({name}) ...): a type without parameters is written (foreign {name} CARRIER)"));
            }
            (name, params)
        }
        Some(Tok::Name(_)) => (r.name_sym("a type name")?, Vec::new()),
        _ => return Err(bad(&r)),
    };
    let carrier = r.name_sym(|| format!("a carrier after (foreign {name} ...)"))?;
    r.expect(Tok::Close, || format!(") after the carrier of {name}"))?;
    r.end()?;
    Ok(ForeignItem { attrs, path, name, params, carrier })
}

/// The declaration item `toks` hold, `(infix left|right|none N SYM ...)` or
/// `(prefix N SYM ...)`: how its operators group and bind, and their symbols.
pub(crate) fn fixity_item(toks: &[Token<'_>]) -> Result<(super::names::Fixity, Vec<Sym>), String> {
    use super::names::{Assoc, Fixity};
    let mut r = Reader::new(toks, "");
    let shape = "(infix left|right|none N SYM ...) or (prefix N SYM ...), N a digit 0-9";
    let bad = |r: &Reader| format!("expected {shape}, found {}", r.found());
    let prefix = match (r.next().as_deref(), r.next().as_deref()) {
        (Some(Tok::Open), Some(Tok::Name(n))) if *n == "infix" => false,
        (Some(Tok::Open), Some(Tok::Name(n))) if *n == "prefix" => true,
        _ => return Err(bad(&r)),
    };
    let assoc = match prefix {
        true => Assoc::Prefix,
        false => match r.next().as_deref() {
            Some(Tok::Name(a)) if *a == "left" => Assoc::Left,
            Some(Tok::Name(a)) if *a == "right" => Assoc::Right,
            Some(Tok::Name(a)) if *a == "none" => Assoc::None,
            _ => {
                r.at -= 1;
                return Err(bad(&r));
            }
        },
    };
    let level = match r.next().as_deref() {
        Some(Tok::Num(n)) if n.value().is_some_and(|v| v <= 9) => n.value().unwrap_or(0) as u8,
        _ => {
            r.at -= 1;
            return Err(bad(&r));
        }
    };
    let mut syms: Vec<Sym> = Vec::new();
    while let Some(Tok::Sym(s, _)) = r.peek() {
        if super::names::qualified(s).is_some() {
            return Err(format!("{s}: a declaration names the operators of its own module, without one"));
        }
        let sym = r.sym_at(r.at, s);
        if syms.contains(&sym) {
            return Err(format!("{s} is written twice in one declaration"));
        }
        syms.push(sym);
        r.bump();
    }
    if syms.is_empty() || !matches!(r.peek(), Some(Tok::Close)) {
        return Err(bad(&r));
    }
    r.bump();
    r.end()?;
    Ok((Fixity { assoc, level }, syms))
}

/// A `(literal ...)` item: the type of the literals it binds, written as a name, and for a
/// suffix or a string the function that converts them, written `MODULE.FN`; and its text.
pub(crate) struct LiteralItem {
    pub(crate) binds: Literals,
    pub(crate) written: super::source::Written,
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Literals {
    /// `(literal integer TYPE)`, `(literal float TYPE)`.
    Numbers(NumForm, Sym),
    /// `(literal integer SUFFIX MODULE.FN)`, `(literal float SUFFIX MODULE.FN)`.
    Suffix(NumForm, Sym, Full),
    /// `(literal string TYPE MODULE.FN)`.
    Strings(Sym, Full),
}

/// The `(literal ...)` item `toks` hold, lexed from `item`.
pub(crate) fn literal_item(toks: &[Token<'_>], item: &str) -> Result<LiteralItem, String> {
    let shape = "(literal integer TYPE), (literal integer SUFFIX MODULE.FN), (literal float TYPE), (literal float SUFFIX MODULE.FN) or (literal string TYPE MODULE.FN)";
    let names: Option<Vec<&str>> = match toks {
        [first, inner @ .., last] if matches!(first.tok, Tok::Open) && matches!(last.tok, Tok::Close) => inner
            .iter()
            .map(|t| match t.tok {
                Tok::Name(n) => Some(n),
                _ => None,
            })
            .collect(),
        _ => None,
    };
    let full = |f: &str| match super::names::qualified(f) {
        Some(_) => Ok(Full::of_text(f)),
        None => Err(format!("{f}: the function that converts literals is written MODULE.FN")),
    };
    let form = |n: &str| match n {
        "float" => NumForm::Float,
        _ => NumForm::Integer,
    };
    let plain = |w: &str, what: &str| match super::names::is_part(w) {
        true => Ok(Sym::of(w)),
        false => Err(format!("{w}: {what} is a name without a module")),
    };
    let binds = match names.as_deref() {
        Some(["literal", n @ ("integer" | "float"), t]) => Literals::Numbers(form(n), Sym::of(t)),
        Some(["literal", n @ ("integer" | "float"), s, f]) => Literals::Suffix(form(n), plain(s, "a suffix")?, full(f)?),
        Some(["literal", "string", t, f]) => Literals::Strings(Sym::of(t), full(f)?),
        _ => return Err(format!("expected {shape}, found {}", toks.iter().map(|t| show_tok(Some(&t.tok))).collect::<Vec<_>>().join(" ").replace("( ", "(").replace(" )", ")"))),
    };
    Ok(LiteralItem { binds, written: super::source::written(item) })
}

/// The position of the token after the attributes `@ATTR ...` of an item from `at`, a
/// `@rust PATH` with its path.
pub(crate) fn after_attrs(toks: &[Token<'_>], at: usize) -> usize {
    let mut r = Reader::new(toks, "");
    r.at = at;
    while matches!(r.peek(), Some(Tok::At)) {
        r.bump();
        if let Some(Tok::Name(n)) = r.next().as_deref()
            && *n == "rust"
        {
            let _ = r.rust_path_into(None);
        }
    }
    r.at
}

/// The Rust path of the item `(rust PATH)` `toks` hold.
pub(crate) fn rust_item(toks: &[Token<'_>], src: &str) -> Result<Sym, String> {
    rust_of(Reader::new(toks, src))
}

/// `rust_item` of a registered source's tokens.
pub(crate) fn rust_item_static(toks: &[Token<'static>], src: &'static str) -> Result<Sym, String> {
    rust_of(Reader::of_static(toks, src))
}

fn rust_of(mut r: Reader<'_>) -> Result<Sym, String> {
    if !matches!(r.next().as_deref(), Some(Tok::Open)) || !matches!(r.next().as_deref(), Some(Tok::Name(n)) if *n == "rust") {
        return Err(format!("expected (rust PATH), found {}", r.found()));
    }
    let path = r.rust_path()?;
    r.expect(Tok::Close, "the ) of (rust PATH)")?;
    r.end()?;
    Ok(path)
}

/// The item `(crate "NAME" "VERSION")`, `(crate "NAME" @path "DIR" ["VERSION"])` `toks` hold.
pub(crate) fn crate_item(toks: &[Token<'_>], src: &str) -> Result<CrateItem, String> {
    let mut r = Reader::new(toks, src);
    let shape = "(crate \"NAME\" \"VERSION\") or (crate \"NAME\" @path \"DIR\" [\"VERSION\"])";
    if !matches!(r.next().as_deref(), Some(Tok::Open)) || !matches!(r.next().as_deref(), Some(Tok::Name(n)) if *n == "crate") {
        return Err(format!("expected {shape}, found {}", r.found()));
    }
    let text = |r: &mut Reader<'_>| match r.next().as_deref() {
        Some(Tok::Str(s)) => Some(super::lexer::string_text(s).into_owned()),
        _ => None,
    };
    let Some(name) = text(&mut r) else {
        return Err(format!("expected {shape}: the package's name is a string"));
    };
    let path = match r.peek() {
        Some(Tok::At) => {
            r.bump();
            match r.next().as_deref() {
                Some(Tok::Name(a)) if *a == "path" => {}
                Some(Tok::Name(a)) => return Err(format!("unknown attribute @{a} of crate; known: @path")),
                _ => return Err(format!("expected {shape}")),
            }
            match text(&mut r) {
                Some(dir) => Some(dir),
                None => return Err(format!("expected {shape}: the directory after @path is a string")),
            }
        }
        _ => None,
    };
    let version = match r.peek() {
        Some(Tok::Str(_)) => text(&mut r),
        _ => None,
    };
    if version.is_none() && path.is_none() {
        return Err(format!("expected {shape}: (crate \"{name}\") needs a version or @path"));
    }
    if !matches!(r.next().as_deref(), Some(Tok::Close)) {
        return Err(format!("expected {shape}, found {}", r.found()));
    }
    r.end()?;
    if name.is_empty() || !name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'-' || c == b'_') {
        return Err(format!("(crate \"{name}\" ...): a package's name has letters, digits, - and _"));
    }
    Ok(CrateItem { name, version, path })
}

/// A `(crate ...)` item: a Rust package the code of a library's source calls.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct CrateItem {
    pub(crate) name: String,
    pub(crate) version: Option<String>,
    pub(crate) path: Option<String>,
}

/// The head of the definition item `item` lexed as `toks`, and the position of the token after it.
pub(crate) fn head_at(toks: &[Token<'_>], item: &str) -> Option<(Head, usize)> {
    let mut r = Reader::new(toks, item);
    let h = r.head(item, false).ok()?;
    Some((h, r.at))
}

/// The `type` item `toks` hold, `(type NAME STRUCT)` or `(type (NAME PARAM ...) STRUCT)`, lexed
/// from `src`: the alias's name, its parameters and the type it names, as written.
pub(crate) fn type_item<'t>(toks: &'t [Token<'t>], src: &'t str) -> Result<TypeItem<'t>, String> {
    let mut r = Reader::new(toks, src);
    let bad = |r: &Reader| format!("expected (type NAME <...>) or (type (NAME PARAM ...) <...>), found {}", r.found());
    if !matches!(r.next().as_deref(), Some(Tok::Open)) || !matches!(r.next().as_deref(), Some(Tok::Name(n)) if *n == "type") {
        return Err(bad(&r));
    }
    let (mut derives, mut postfix, mut default) = (Vec::new(), false, None);
    while matches!(r.peek(), Some(Tok::At)) {
        r.bump();
        match r.name_sym("an attribute after @")?.as_str() {
            "derive" => derives.push(r.name_sym("a trait after @derive")?),
            "postfix" if postfix => return Err("a type has @postfix once".into()),
            "postfix" => postfix = true,
            "default" if default.is_some() => return Err("a type has @default once".into()),
            "default" => default = Some(r.name_sym("the function after @default")?),
            a => return Err(format!("unknown attribute @{a} of a type; known: @derive @postfix @default")),
        }
    }
    let (name, params) = match r.peek() {
        Some(Tok::Open) => {
            r.bump();
            let name = r.name_sym("a type name after (type (")?;
            let mut params = Vec::new();
            while !matches!(r.peek(), Some(Tok::Close)) {
                params.push(r.name_sym(|| format!("a type parameter or ) in (type ({name} ...)"))?);
            }
            r.bump();
            if params.is_empty() {
                return Err(format!("(type ({name}) ...): a type without parameters is written (type {name} <...>)"));
            }
            (name, params)
        }
        Some(Tok::Name(_)) => (r.name_sym("a type name")?, Vec::new()),
        _ => return Err(bad(&r)),
    };
    let body = r.type_toks("a type after :")?;
    r.expect(Tok::Close, || format!(") after the type {name} names"))?;
    r.end()?;
    Ok(TypeItem { name, params, body, derives, postfix, default })
}

/// An item `(type ...)` as read: its name, parameters, body, the traits of its `@derive`s,
/// whether it has `@postfix`, and the function its `@default` names.
pub(crate) struct TypeItem<'t> {
    pub name: Sym,
    pub params: Vec<Sym>,
    pub body: TypeToks<'t>,
    pub derives: Vec<Sym>,
    pub postfix: bool,
    pub default: Option<Sym>,
}

fn starts_item(t: Option<&Tok<'_>>) -> bool {
    matches!(t, Some(Tok::Num(_) | Tok::Str(_) | Tok::Name(_) | Tok::Sym(..) | Tok::Open))
}

/// The symbols of a reserved token.
fn reserved(t: &Tok<'_>) -> Option<&'static str> {
    Some(match t {
        Tok::Colon => ":",
        Tok::Comma => ",",
        Tok::Arrow => "->",
        Tok::Ellipsis => "...",
        Tok::Assign => "=",
        Tok::Pipe => "|>",
        Tok::At => "@",
        Tok::Dot => ".",
        _ => return None,
    })
}

/// The operand token `t` as an error writes it after an operator: `(...)` for parentheses.
fn written_next(t: Option<&Tok<'_>>) -> String {
    match t {
        Some(Tok::Open) => "(...)".into(),
        t => show_tok(t),
    }
}

/// The pipeline `p` in parentheses opened at token `at`: items side by side before its first
/// `|>` are a call of their own, `(f x |> g)` is `((f x) |> g)`.
fn call_first(mut p: Pipeline<'_>, at: usize) -> Pipeline<'_> {
    if p.stages.len() > 1 && p.stages[0].items.len() > 1 {
        let s = p.stages[0].clone();
        let end = s.end;
        let (start, last) = (s.items[0].start, s.items[s.items.len() - 1].end);
        p.stages[0] = Stage { items: vec![Syn { node: Node::Paren(Pipeline { stages: vec![s] }), at, start, end: last }], end };
    }
    p
}

impl<'t> Reader<'t> {
    fn peek(&self) -> Option<&Tok<'t>> {
        self.rest.as_ref().map(|r| &r.0).or_else(|| self.tok(self.at))
    }

    fn bump(&mut self) {
        self.rest = None;
        self.at += 1;
    }

    /// Takes the symbols `s` a type is written with (`:`, `->`, `<`, `>`, `|`, `?`, `,`, `...`)
    /// from the start of the next token, a symbol run split where it holds more.
    fn type_sym(&mut self, s: &str) -> bool {
        let rest = match self.peek() {
            Some(Tok::Sym(r, sp)) if r.len() > s.len() && r.starts_with(s) => sym_tok(&r[s.len()..], Spacing { before: false, after: sp.after }),
            Some(Tok::Sym(r, _)) if *r == s => {
                self.bump();
                return true;
            }
            Some(t) if reserved(t) == Some(s) => {
                self.bump();
                return true;
            }
            _ => return false,
        };
        self.rest = Some((rest, self.pos() + s.len()));
        true
    }

    /// Whether the next token starts with the symbols `s` (`type_sym`).
    fn at_type_sym(&self, s: &str) -> bool {
        match self.peek() {
            Some(Tok::Sym(r, _)) => r.starts_with(s),
            Some(t) => reserved(t) == Some(s),
            None => false,
        }
    }

    fn found(&self) -> String {
        show_tok(self.peek())
    }

    fn next(&mut self) -> Option<std::borrow::Cow<'t, Tok<'t>>> {
        let t = match self.rest.take() {
            Some((t, _)) => Some(std::borrow::Cow::Owned(t)),
            None => self.tok(self.at).map(std::borrow::Cow::Borrowed),
        };
        self.at += 1;
        t
    }

    fn expect(&mut self, t: Tok<'static>, what: impl Expected) -> Result<(), String> {
        match self.next().as_deref() {
            Some(x) if *x == t => Ok(()),
            x => Err(format!("expected {}, found {}", what.text(), show_tok(x))),
        }
    }

    /// The name the token at `at`, whose text is `n`, writes, interned.
    fn sym_at(&self, at: usize, n: &str) -> Sym {
        match self.statics.and_then(|(t, _)| t.get(at)).map(|t| &t.tok) {
            Some(Tok::Name(s) | Tok::Path(s) | Tok::Sym(s, _)) => Sym::of_static(s),
            _ => Sym::of(n),
        }
    }

    /// The name at the reader, interned.
    fn name_sym(&mut self, what: impl Expected) -> Result<Sym, String> {
        let at = self.rest.is_none().then_some(self.at);
        match self.next().as_deref() {
            Some(Tok::Name(n)) => Ok(match at {
                Some(at) => self.sym_at(at, n),
                None => Sym::of(n),
            }),
            x => Err(format!("expected {}, found {}", what.text(), show_tok(x))),
        }
    }

    /// `defined_name`, interned.
    fn defined_name_sym(&mut self, what: impl Expected) -> Result<Sym, String> {
        let (at, fresh) = (self.at, self.rest.is_none());
        let name = self.defined_name(what)?;
        Ok(match fresh {
            true => self.sym_at(at, name),
            false => Sym::of(name),
        })
    }

    /// The type at the reader where it is a name alone, read.
    fn plain_type(&mut self) -> Option<Sym> {
        if self.rest.is_some() {
            return None;
        }
        let Some(Tok::Name(n)) = self.tok(self.at) else { return None };
        match self.tok(self.at + 1) {
            Some(Tok::Arrow) => return None,
            Some(Tok::Sym(s, _)) if s.starts_with("->") || s.starts_with('?') => return None,
            _ => {}
        }
        let s = self.sym_at(self.at, n);
        self.bump();
        Some(s)
    }

    /// The type at the reader, read past: its text as written, interned.
    fn type_sym_text(&mut self) -> Result<Sym, String> {
        if let Some(s) = self.plain_type() {
            return Ok(s);
        }
        let start = self.pos();
        self.ty(None, "a type after :")?;
        Ok(self.text_sym(start, self.end_pos()))
    }

    /// The text `start..end` of the source, interned.
    fn text_sym(&self, start: usize, end: usize) -> Sym {
        match self.statics {
            Some((_, src)) => Sym::of_static(&src[start..end]),
            None => Sym::of(&self.src[start..end]),
        }
    }

    /// The type of an impl's head, written from `start`, with its type arguments, up to its `)`.
    fn type_args(&mut self, start: usize) -> Result<Sym, String> {
        while !matches!(self.peek(), Some(Tok::Close) | None) {
            self.postfix(None, "a type")?;
        }
        Ok(self.text_sym(start, self.end_pos()))
    }

    /// The type at the reader, read past: its tokens and its text as written.
    fn type_toks(&mut self, what: &str) -> Result<TypeToks<'t>, String> {
        let (first, start) = (self.at, self.pos());
        self.ty(None, what)?;
        let last = if self.rest.is_some() { self.at } else { self.at - 1 };
        Ok(TypeToks { toks: &self.toks[first..=last], src: self.src, start, end: self.end_pos() })
    }

    /// The name a definition or declaration defines: a name, or an operator's symbol, which
    /// white space parts from what follows.
    fn defined_name(&mut self, what: impl Expected) -> Result<&'t str, String> {
        let (name, glued) = match self.next().as_deref() {
            Some(Tok::Name(n)) => (*n, false),
            Some(Tok::Sym(n, sp)) => (*n, !sp.after),
            t => return Err(format!("expected {}, found {}", what.text(), show_tok(t))),
        };
        match self.peek() {
            Some(Tok::Sym(s, sp)) if !sp.before => Err(format!("a name is letters, digits and _, an operator name only symbols: {name}{s}")),
            Some(t @ (Tok::Name(_) | Tok::Num(_))) if glued => Err(format!("a name is letters, digits and _, an operator name only symbols: {name}{}", show_tok(Some(t)))),
            _ => Ok(name),
        }
    }

    fn end(&self) -> Result<(), String> {
        match self.peek() {
            None => Ok(()),
            t => Err(format!("unexpected {} after the pipeline", show_tok(t))),
        }
    }

    fn pipeline(&mut self) -> Result<Pipeline<'t>, String> {
        let mut stages = vec![self.stage()?];
        while matches!(self.peek(), Some(Tok::Pipe)) {
            self.bump();
            stages.push(self.stage()?);
        }
        Ok(Pipeline { stages })
    }

    fn stage(&mut self) -> Result<Stage<'t>, String> {
        if !starts_item(self.peek()) {
            return Err(format!("expected a name or (, found {}", self.found()));
        }
        let mut items: Vec<Syn<'t>> = Vec::new();
        while starts_item(self.peek()) {
            let pattern = match items.first().map(|x| &x.node) {
                Some(Node::Name(n)) if *n == "case" => items.len() % 2 == 1,
                _ => self.pattern,
            };
            let outer = std::mem::replace(&mut self.pattern, pattern);
            self.loose = items.last().map(|x| x.at);
            let x = self.item();
            self.loose = None;
            self.pattern = outer;
            items.push(x?);
        }
        Ok(Stage { items, end: self.at })
    }

    /// Whether the token after a name at `at` writes its type: `:`, or a symbol run that starts
    /// with it right after the name (`g:<none | some: a>`).
    fn typed_at(&self, at: usize) -> bool {
        match self.tok(at) {
            Some(Tok::Colon) => true,
            Some(Tok::Sym(s, sp)) => s.starts_with(':') && !sp.before,
            _ => false,
        }
    }

    fn item(&mut self) -> Result<Syn<'t>, String> {
        let at = self.at;
        let start = self.pos() as u32;
        if let Some(Tok::Name(n)) = self.tok(self.at)
            && self.rest.is_none()
            && self.typed_at(self.at + 1)
        {
            let s = self.sym_at(self.at, n);
            self.bump();
            self.type_sym(":");
            let t = self.type_toks("a type after :")?;
            if self.pattern && matches!(self.peek(), Some(Tok::Close | Tok::Comma)) {
                return Ok(Syn { node: Node::Typed(s, t), at, start, end: self.end_pos() as u32 });
            }
            self.expect(Tok::Assign, || format!("= after {n}:{}", t.text()))?;
            let rhs = self.rhs()?;
            return Ok(Syn { node: Node::Assign(Lhs::Typed(s, t), Box::new(rhs)), at, start, end: self.end_pos() as u32 });
        }
        if let Some(names) = self.typed_names() {
            self.bump();
            let rhs = self.rhs()?;
            return Ok(Syn { node: Node::Assign(Lhs::Names(names), Box::new(rhs)), at, start, end: self.end_pos() as u32 });
        }
        let e = self.ops()?;
        if !matches!(self.peek(), Some(Tok::Assign)) {
            return Ok(e);
        }
        let lhs = match &e.node {
            Node::Name(n) => Lhs::Name(*n),
            Node::Tuple(ps) => Lhs::Names(self.names(ps)?),
            _ => return Err(NO_ASSIGN.into()),
        };
        self.bump();
        let rhs = self.rhs()?;
        Ok(Syn { node: Node::Assign(lhs, Box::new(rhs)), at, start, end: self.end_pos() as u32 })
    }

    /// `(a:TYPE, b, ...)` before `=`, a type written for some name, read up to the `=`;
    /// `None`, nothing read, for anything else.
    fn typed_names(&mut self) -> Option<Vec<(Sym, Option<TypeToks<'t>>)>> {
        let start = self.at;
        let names = self.typed_names_at();
        if names.is_none() {
            self.at = start;
            self.rest = None;
        }
        names
    }

    fn typed_names_at(&mut self) -> Option<Vec<(Sym, Option<TypeToks<'t>>)>> {
        if !matches!(self.peek(), Some(Tok::Open)) {
            return None;
        }
        self.bump();
        let mut names = Vec::new();
        loop {
            let Some(Tok::Name(n)) = self.tok(self.at) else { return None };
            if self.rest.is_some() {
                return None;
            }
            let typed = self.typed_at(self.at + 1);
            let s = self.sym_at(self.at, n);
            self.bump();
            let t = match typed {
                true => {
                    self.type_sym(":");
                    Some(self.type_toks("a type after :").ok()?)
                }
                false => None,
            };
            names.push((s, t));
            match self.peek() {
                Some(Tok::Comma) => self.bump(),
                Some(Tok::Close) => break,
                _ => return None,
            }
        }
        self.bump();
        (names.len() >= 2 && names.iter().any(|(_, t)| t.is_some()) && matches!(self.peek(), Some(Tok::Assign))).then_some(names)
    }

    /// The names of `(a, b, ...) = ...`.
    fn names(&self, ps: &[Pipeline<'t>]) -> Result<Vec<(Sym, Option<TypeToks<'t>>)>, String> {
        let mut names = Vec::new();
        for p in ps {
            match p.single() {
                Some(Syn { node: Node::Name(n), .. }) => names.push((*n, None)),
                _ => {
                    let at = p.stages[0].items[0].at;
                    return Err(format!("expected a name in (a, b, ...) = ..., found {}", show_tok(self.tok(at))));
                }
            }
        }
        Ok(names)
    }

    fn rhs(&mut self) -> Result<Syn<'t>, String> {
        if !starts_item(self.peek()) {
            return Err(format!("expected an expression, found {}", self.found()));
        }
        self.item()
    }

    /// Operands and operators written in a row, read as written: a symbol right before an
    /// operand is written prefix, one between two operands with white space on both sides or
    /// neither infix; one after an operand with white space before it only starts the next item.
    fn ops(&mut self) -> Result<Syn<'t>, String> {
        let at = self.at;
        let start = self.pos() as u32;
        let mut parts = Vec::new();
        let mut loose = self.loose.take();
        loop {
            while let Some(Tok::Sym(sym, sp)) = self.tok(self.at).filter(|_| self.rest.is_none()) {
                if sp.after {
                    return Err(format!("write {sym}{}: a prefix operator stands right before its operand", written_next(self.tok(self.at + 1))));
                }
                parts.push(OpPart::Prefix { sym: self.sym_at(self.at, sym), at: self.at, loose: loose.take() });
                self.bump();
            }
            loose = None;
            let x = self.atom()?;
            let infix = match self.tok(self.at).filter(|_| self.rest.is_none()) {
                Some(Tok::Sym(sym, sp)) if !(sp.before && !sp.after) => Some((sym, sp)),
                _ => None,
            };
            let Some((sym, sp)) = infix else {
                if parts.is_empty() {
                    return Ok(x);
                }
                parts.push(OpPart::Operand(std::rc::Rc::new(x)));
                break;
            };
            parts.push(OpPart::Operand(std::rc::Rc::new(x)));
            if !sp.before && sp.after {
                let before = show_tok(self.tok(self.at - 1));
                return Err(format!("write {before} {sym} {}: an infix operator has space on both sides or neither", written_next(self.tok(self.at + 1))));
            }
            parts.push(OpPart::Infix { sym: self.sym_at(self.at, sym), at: self.at });
            self.bump();
        }
        Ok(Syn { node: Node::Ops(parts), at, start, end: self.end_pos() as u32 })
    }

    fn atom(&mut self) -> Result<Syn<'t>, String> {
        let at = self.at;
        let start = self.pos() as u32;
        let node = match self.tok(self.at) {
            Some(Tok::Num(n)) => Node::Num(*n),
            Some(Tok::Str(s)) => Node::Str(s),
            Some(Tok::Name(n)) if *n == "where" => return Err("a program writes no constraints: the check gives them".into()),
            Some(Tok::Name(n)) => Node::Name(self.sym_at(self.at, n)),
            Some(Tok::Open) => return crate::interp::eval::deep(|| self.paren()),
            _ => return Err(format!("expected an expression, found {}", self.found())),
        };
        self.bump();
        Ok(Syn { node, at, start, end: self.end_pos() as u32 })
    }

    fn paren(&mut self) -> Result<Syn<'t>, String> {
        let at = self.at;
        let start = self.pos() as u32;
        self.bump();
        if matches!(self.peek(), Some(Tok::Name(n)) if *n == "extern") {
            return Err(super::lexer::NO_EXTERN.into());
        }
        let first = self.pipeline()?;
        let node = match self.peek() {
            Some(Tok::Comma) => {
                let mut ps = vec![first];
                while matches!(self.peek(), Some(Tok::Comma)) {
                    self.bump();
                    ps.push(self.pipeline()?);
                }
                if !matches!(self.peek(), Some(Tok::Close)) {
                    return Err(format!("expected , or ) in a tuple, found {}", self.found()));
                }
                Node::Tuple(ps)
            }
            // A name in parentheses is the same call as the name alone: parentheses only write
            // arguments.
            Some(Tok::Close) if matches!(&first.stages[..], [s] if matches!(&s.items[..], [Syn { node: Node::Name(n), .. }] if *n != "case")) => {
                self.bump();
                return Ok(first.stages.into_iter().next().unwrap().items.into_iter().next().unwrap());
            }
            Some(Tok::Close) => Node::Paren(call_first(first, at)),
            t => return Err(format!("expected ), found {}", show_tok(t))),
        };
        self.bump();
        Ok(Syn { node, at, start, end: self.end_pos() as u32 })
    }

    /// Where the reader is in `src`: where the token at it, or what is left of it, starts.
    fn pos(&self) -> usize {
        match &self.rest {
            Some((_, at)) => *at,
            None => self.toks.get(self.at).map_or(self.src.len(), |t| t.start as usize),
        }
    }

    /// Where the last token or part of one read ends in `src`.
    fn end_pos(&self) -> usize {
        match &self.rest {
            Some((_, at)) => *at,
            None => self.at.checked_sub(1).and_then(|i| self.toks.get(i)).map_or(0, |t| t.end as usize),
        }
    }

    /// The text read from `start` on.
    fn text_from(&self, start: usize) -> &'t str {
        self.src.get(start..self.end_pos()).unwrap_or_default().trim()
    }

    /// The error of a type that does not read: what was expected, where the type is only read
    /// past, else the type as written.
    fn bad(&self, read: bool, expected: &str) -> String {
        match read {
            true => self.unknown_whole(),
            false => format!("expected {expected}, found {}", self.found()),
        }
    }

    /// The type read, `whole`, as an unknown type.
    fn unknown_whole(&self) -> String {
        unknown(self.whole)
    }

    /// A type: a name, a list type `[X]`, a sum `<...>`, a tuple type `(A, B, ...)`, a foreign
    /// type or an alias with its arguments `(NAME A ...)`, `X?`, or `A->B`; and whether it is a
    /// function in parentheses, which as a result is a function given whole. Without `cx` it is
    /// only read past, an error naming what was expected (`what` for its first part); with it,
    /// its names are read by `cx` and an error names the type, `src`.
    fn ty(&mut self, mut cx: Option<&mut TypeCx<'_>>, what: &str) -> Result<(Ty, bool), String> {
        let (first, closed) = self.postfix(cx.as_deref_mut(), what)?;
        if !self.type_sym("->") {
            return Ok((first, closed));
        }
        let Some(cx) = cx else {
            crate::interp::eval::deep(|| self.ty(None, "a type after ->"))?;
            return Ok((Ty::Nothing, false));
        };
        let result = match crate::interp::eval::deep(|| self.ty(Some(cx), "a type after ->"))? {
            (f, true) => Ty::Returned(Arc::new(f)),
            (r, false) => r,
        };
        Ok((Ty::func(first, result), false))
    }

    /// An atom and the `?` after it.
    fn postfix(&mut self, mut cx: Option<&mut TypeCx<'_>>, what: &str) -> Result<(Ty, bool), String> {
        let (mut t, mut closed) = crate::interp::eval::deep(|| self.type_atom(cx.as_deref_mut(), what))?;
        while self.type_sym("?") {
            if cx.is_some() {
                t = Ty::opt(t)?;
            }
            closed = false;
        }
        Ok((t, closed))
    }

    fn type_atom(&mut self, mut cx: Option<&mut TypeCx<'_>>, what: &str) -> Result<(Ty, bool), String> {
        let start = self.pos();
        if let Some(&Tok::Name(w)) = self.tok(self.at).filter(|_| self.rest.is_none()) {
            self.bump();
            let Some(cx) = cx else { return Ok((Ty::Nothing, false)) };
            if let Some(e) = Elem::named(w) {
                return Ok((self.foreign(e, Vec::new(), start)?, false));
            }
            return match self.named(cx, w)? {
                Some(n) => Ok((self.applied_alias(cx, n, Vec::new(), start)?, false)),
                None => Ok((word(cx, w)?, false)),
            };
        }
        if matches!(self.peek(), Some(Tok::OpenList)) {
            self.bump();
            let (e, _) = self.ty(cx.as_deref_mut(), "a type after :")?;
            if !matches!(self.peek(), Some(Tok::CloseList)) {
                return Err(self.bad(cx.is_some(), "] after a list type"));
            }
            self.bump();
            return Ok((if cx.is_some() { Ty::list(e)? } else { Ty::Nothing }, false));
        }
        if self.type_sym("<") {
            return Ok((self.sum(cx, start)?, false));
        }
        if matches!(self.peek(), Some(Tok::Open)) {
            self.bump();
            return self.type_paren(cx, start);
        }
        Err(self.bad(cx.is_some(), what))
    }

    /// After a `(` at `start`: a foreign type or an alias with its arguments, or a tuple type, or
    /// a type in parentheses, up to its `)`.
    fn type_paren(&mut self, mut cx: Option<&mut TypeCx<'_>>, start: usize) -> Result<(Ty, bool), String> {
        if let Some(t) = self.applied(cx.as_deref_mut(), start)? {
            return Ok((t, false));
        }
        let mut ts = vec![self.ty(cx.as_deref_mut(), "a type after :")?.0];
        while self.type_sym(",") {
            ts.push(self.ty(cx.as_deref_mut(), "a type after :")?.0);
        }
        if !matches!(self.peek(), Some(Tok::Close)) {
            return Err(self.bad(cx.is_some(), ") after a tuple type"));
        }
        self.bump();
        if cx.is_none() {
            return Ok((Ty::Nothing, false));
        }
        match ts.len() {
            1 => {
                let t = ts.pop().unwrap();
                let closed = matches!(t, Ty::Fn(..));
                Ok((t, closed))
            }
            _ => Ok((Ty::tuple(ts)?, false)),
        }
    }

    /// After a `(` at `start`: a type written with its arguments, `(NAME A ...)`, up to its `)`;
    /// `None`, nothing read, where no name of one follows: a foreign type's or an alias's where
    /// `cx` reads names, any otherwise.
    fn applied(&mut self, mut cx: Option<&mut TypeCx<'_>>, start: usize) -> Result<Option<Ty>, String> {
        let Some(&Tok::Name(w)) = self.tok(self.at).filter(|_| self.rest.is_none()) else { return Ok(None) };
        let follows = match self.tok(self.at + 1) {
            Some(Tok::Close | Tok::Open | Tok::OpenList | Tok::Name(_)) => true,
            Some(Tok::Sym(s, _)) => s.starts_with('<'),
            _ => false,
        };
        if !follows {
            return Ok(None);
        }
        let head = match cx.as_deref_mut() {
            None => None,
            Some(cx) => match Elem::named(w) {
                Some(e) => Some(Err(e)),
                None => match self.named(cx, w)? {
                    Some(n) => Some(Ok(n)),
                    None => return Ok(None),
                },
            },
        };
        self.bump();
        let mut args = Vec::new();
        while !matches!(self.peek(), Some(Tok::Close) | None) {
            args.push(self.postfix(cx.as_deref_mut(), "a type argument")?.0);
        }
        if !matches!(self.peek(), Some(Tok::Close)) {
            return Err(self.bad(cx.is_some(), ") after a tuple type"));
        }
        self.bump();
        match (head, cx) {
            (Some(Err(e)), Some(_)) => self.foreign(e, args, start).map(Some),
            (Some(Ok(n)), Some(cx)) => self.applied_alias(cx, n, args, start).map(Some),
            _ => Ok(Some(Ty::Nothing)),
        }
    }

    /// `<tag: T | tag2 | ...>` after its `<`, written from `start`.
    fn sum(&mut self, mut cx: Option<&mut TypeCx<'_>>, start: usize) -> Result<Ty, String> {
        if self.at_type_sym(">") {
            if cx.is_none() {
                return Err("a sum has one or more tags: <>".into());
            }
            self.type_sym(">");
            return Err(format!("a sum has one or more tags: {}", self.text_from(start)));
        }
        let mut tags: Vec<(Sym, Option<Ty>)> = Vec::new();
        loop {
            let (at, w) = match self.peek() {
                Some(Tok::Name(n)) if self.rest.is_none() => (self.at, *n),
                _ if cx.is_none() => return Err(format!("expected a tag in <...>, found {}", self.found())),
                _ => return Err(self.unknown_whole()),
            };
            if cx.is_some() && !super::names::is_part(w) {
                return Err(self.unknown_whole());
            }
            if cx.is_some() && w == "_" {
                return Err(format!("_ is no tag, it is the branch of case for the tags not written: {}", self.whole));
            }
            self.bump();
            let t = match self.type_sym(":") {
                true => Some(self.ty(cx.as_deref_mut(), "a type after :")?.0),
                false => None,
            };
            if cx.is_some() {
                if tags.iter().any(|(m, _)| *m == w) {
                    return Err(format!("tag {w} appears twice in {}", self.whole));
                }
                tags.push((self.sym_at(at, w), t));
            }
            if self.type_sym("|") {
                continue;
            }
            if self.type_sym(">") {
                break;
            }
            return Err(match cx.is_some() {
                true => self.unknown_whole(),
                false => format!("expected | or > in <...>, found {}", self.found()),
            });
        }
        if cx.is_none() {
            return Ok(Ty::Nothing);
        }
        tags.sort_by_key(|t| t.0);
        Ok(Ty::Sum(Arc::new(crate::types::Sum::new(tags.into(), crate::types::Hint::default()))))
    }

    /// What the name `w` names besides a foreign type: the alias whose body is read, or an
    /// alias seen here; `None` for a word or a type variable.
    fn named(&self, cx: &TypeCx<'_>, w: &str) -> Result<Option<Named>, String> {
        let mut cs = w.chars();
        let letter = match (cs.next(), cs.next()) {
            (Some(c), None) if c.is_ascii_lowercase() => Some(c),
            _ => None,
        };
        let var = letter.is_some_and(|c| cx.vars.as_ref().is_some_and(|v| v.contains(&c) || cx.this.is_none()));
        if w.is_empty() || var {
            return Ok(None);
        }
        if let Some((this, n)) = cx.this
            && (w == this || super::names::split(w).1 == this && super::names::own() == super::names::split(w).0)
        {
            return Ok(Some(Named::This(n)));
        }
        Ok(crate::types::sums::lookup(w)?.map(Named::Alias))
    }

    /// The alias `n` given the arguments `args`, written from `start` on.
    fn applied_alias(&self, cx: &mut TypeCx<'_>, n: Named, args: Vec<Ty>, start: usize) -> Result<Ty, String> {
        let count = match &n {
            Named::This(k) => *k,
            Named::Alias(a) => a.params.len(),
        };
        let texts = |cx: &TypeCx<'_>| {
            let found = self.text_from(start);
            let (name, params) = match &n {
                Named::This(k) => (cx.this.map_or_else(String::new, |t| t.0.to_string()), cx.vars.as_ref().map(|v| v.iter().take(*k).map(char::to_string).collect::<Vec<_>>()).unwrap_or_default()),
                Named::Alias(a) => (super::names::with(|s| s.shown_type(a.full())), a.params.iter().map(char::to_string).collect()),
            };
            let written = if params.is_empty() { name.clone() } else { format!("({name} {})", params.join(" ")) };
            (found, name, written)
        };
        if args.len() != count {
            let (found, name, written) = texts(cx);
            return Err(match count {
                0 => format!("{name} has no type parameters; found {found}"),
                1 => format!("{name} has 1 type parameter, as in {written}; found {found}"),
                k => format!("{name} has {k} type parameters, as in {written}; found {found}"),
            });
        }
        match &n {
            Named::This(_) => {
                if args.iter().enumerate().any(|(i, t)| *t != Ty::Var(i as u32)) {
                    let (found, name, written) = texts(cx);
                    return Err(format!("{name} refers to itself as {found}; a recursive type refers to itself with its parameters as written: {written}"));
                }
                cx.recursive = true;
                Ok(Ty::RecVar(0))
            }
            Named::Alias(a) => Ok(a.instance(&args)),
        }
    }

    /// The foreign type `e` given the arguments `args`, written from `start` on.
    fn foreign(&self, e: Elem, args: Vec<Ty>, start: usize) -> Result<Ty, String> {
        let t = e.ty();
        if args.len() != t.params.len() {
            let found = self.text_from(start);
            return Err(match t.params.len() {
                0 => format!("{} has no type parameters; found {found}", t.name),
                1 => format!("{} has 1 type parameter, as in {}; found {found}", t.name, t.written()),
                n => format!("{} has {n} type parameters, as in {}; found {found}", t.name, t.written()),
            });
        }
        Ok(Ty::Foreign(e, if args.is_empty() { crate::types::no_args() } else { args.into() }))
    }

    /// `( extern @ATTR ... ( NAME PARAM:TYPE[...] ... ) [RESULT] )`, the name an operator's
    /// symbol where it is one.
    fn extern_item(&mut self) -> Result<Extern, String> {
        let bad = |r: &Self| format!("expected (extern [@ATTR ...] (NAME PARAM:TYPE ... LAST:TYPE) RESULT), found {}", r.found());
        if !matches!(self.next().as_deref(), Some(Tok::Open)) || !matches!(self.next().as_deref(), Some(Tok::Name(n)) if *n == "extern") {
            self.at = self.at.saturating_sub(1);
            return Err(bad(self));
        }
        let (mut attrs, path) = self.attrs()?;
        if !matches!(self.peek(), Some(Tok::Open)) {
            return Err(bad(self));
        }
        let (mut name, params, param_attrs) = self.signature("(extern")?;
        if let Some(i) = attrs.iter().position(|a| *a == "prefix") {
            attrs.remove(i);
            name = prefixed_sym(name, "extern")?;
        }
        let (mut tails, mut literals) = (Vec::new(), Vec::new());
        for (i, a) in param_attrs {
            match a.as_str() {
                "tail" => tails.push(i),
                "literal" if !params[i].1.is_empty() => return Err(format!("{name}: @literal {}: a @literal parameter has no type; the host reads the literal's text", params[i].0)),
                "literal" => literals.push(i),
                a => return Err(format!("{name}: unknown attribute @{a} of a parameter; known: @tail @literal")),
            }
        }
        let result = match self.peek() {
            Some(Tok::Close) => None,
            Some(Tok::Name(w)) if *w == "where" => None,
            _ => Some(self.type_sym_text()?),
        };
        let wheres = self.wheres()?;
        self.expect(Tok::Close, || format!(") after the declaration of {name}"))?;
        self.end()?;
        Ok(Extern { attrs, path, name, params, tails, literals, result, wheres })
    }

    /// `extern_item`'s name, Rust path and constraints, its parameters and result read past.
    fn extern_head(&mut self) -> Result<ExternHead, String> {
        let bad = |r: &Self| format!("expected (extern [@ATTR ...] (NAME PARAM:TYPE ... LAST:TYPE) RESULT), found {}", r.found());
        if !matches!(self.next().as_deref(), Some(Tok::Open)) || !matches!(self.next().as_deref(), Some(Tok::Name(n)) if *n == "extern") {
            self.at = self.at.saturating_sub(1);
            return Err(bad(self));
        }
        // The attributes but `@rust` and `@prefix` are read with the method, not interned here.
        let (mut path, mut prefix) = (None, false);
        while matches!(self.peek(), Some(Tok::At)) {
            self.bump();
            match self.peek() {
                Some(Tok::Name("rust")) if path.is_some() => return Err("@rust is written once".into()),
                Some(Tok::Name("rust")) => {
                    self.bump();
                    path = Some(self.rust_path()?);
                }
                Some(Tok::Name(a)) => {
                    prefix |= *a == "prefix";
                    self.bump();
                }
                _ => {
                    self.name_sym("an attribute after @")?;
                }
            }
        }
        if !matches!(self.peek(), Some(Tok::Open)) {
            return Err(bad(self));
        }
        self.bump();
        let mut name = self.defined_name_sym("a name after (extern (")?;
        if prefix {
            name = prefixed_sym(name, "extern")?;
        }
        let mut depth = 1;
        loop {
            match self.peek() {
                None => return Err(bad(self)),
                Some(Tok::Open | Tok::OpenList) => depth += 1,
                Some(Tok::Close | Tok::CloseList) if depth == 0 => break,
                Some(Tok::Close | Tok::CloseList) => depth -= 1,
                Some(Tok::Name("where")) if depth == 0 => break,
                _ => {}
            }
            self.bump();
        }
        let wheres = self.wheres()?;
        self.expect(Tok::Close, || format!(") after the declaration of {name}"))?;
        self.end()?;
        Ok(ExternHead { name, path, wheres })
    }

    /// The constraints after `where`, where the reader is at one: each letter and its traits.
    fn wheres(&mut self) -> Result<Vec<(Sym, Vec<Sym>)>, String> {
        let mut wheres: Vec<(Sym, Vec<Sym>)> = Vec::new();
        if matches!(self.peek(), Some(Tok::Name(w)) if *w == "where") {
            self.bump();
            loop {
                let v = self.name_sym("a letter after where")?;
                if !self.type_sym(":") {
                    return Err(format!("expected : after {v}, found {}", self.found()));
                }
                let mut ts = vec![self.name_sym(|| format!("a trait after {v}:"))?];
                while self.type_sym("+") {
                    ts.push(self.name_sym("a trait after +")?);
                }
                wheres.push((v, ts));
                if !self.type_sym(",") {
                    break;
                }
            }
        }
        Ok(wheres)
    }

    /// The attributes `@ATTR ...` of an `extern`, `foreign` or `trait` item or a method, and the
    /// Rust path of its `@rust PATH`.
    fn attrs(&mut self) -> Result<(Vec<Sym>, Option<Sym>), String> {
        let (mut attrs, mut path) = (Vec::with_capacity(2), None);
        while matches!(self.peek(), Some(Tok::At)) {
            self.bump();
            if matches!(self.peek(), Some(Tok::Name("rust"))) {
                if path.is_some() {
                    return Err("@rust is written once".into());
                }
                self.bump();
                path = Some(self.rust_path()?);
                continue;
            }
            attrs.push(self.name_sym("an attribute after @")?);
        }
        Ok((attrs, path))
    }

    /// A Rust path, `NAME::NAME...` with type arguments in `<...>`, as written without spaces.
    fn rust_path(&mut self) -> Result<Sym, String> {
        let at = self.at;
        if self.rest.is_none()
            && let Some(Tok::Name(n) | Tok::Path(n)) = self.tok(at)
            && !n.contains('.')
            && !matches!(self.tok(at + 1), Some(Tok::Sym(s, _)) if s.starts_with('<'))
        {
            self.bump();
            return Ok(self.sym_at(at, n));
        }
        let mut out = String::new();
        self.rust_path_into(Some(&mut out))?;
        Ok(Sym::of(&out))
    }

    fn rust_path_into(&mut self, mut out: Option<&mut String>) -> Result<(), String> {
        match self.next().as_deref() {
            Some(Tok::Name(n)) if n.contains('.') => return Err(format!("a Rust path is written with ::, not .: {n}")),
            Some(Tok::Name(n) | Tok::Path(n)) => out.iter_mut().for_each(|o| o.push_str(n)),
            x => return Err(format!("expected a Rust path, found {}", show_tok(x))),
        }
        if self.type_sym("<") {
            out.iter_mut().for_each(|o| o.push('<'));
            loop {
                self.rust_path_into(out.as_mut().map(|o| &mut **o))?;
                if self.type_sym(",") {
                    out.iter_mut().for_each(|o| o.push(','));
                    continue;
                }
                if self.type_sym(">") {
                    break;
                }
                return Err(format!("expected , or > in the type arguments of a Rust path, found {}", self.found()));
            }
            out.iter_mut().for_each(|o| o.push('>'));
        }
        Ok(())
    }

    /// `( NAME [@ATTR ...] PARAM:TYPE[...] ... )`, the name an operator's symbol where it is one,
    /// and the attributes written before the parameters, each with its parameter's position.
    #[allow(clippy::type_complexity)]
    fn signature(&mut self, after: &str) -> Result<(Sym, Vec<(Sym, Sym, bool)>, Vec<(usize, Sym)>), String> {
        self.expect(Tok::Open, || format!("( of a signature after {after}"))?;
        let name = self.defined_name_sym(|| format!("a name after {after} ("))?;
        let (mut params, mut attrs) = (Vec::with_capacity(4), Vec::new());
        while !matches!(self.peek(), Some(Tok::Close)) {
            while matches!(self.peek(), Some(Tok::At)) {
                self.bump();
                attrs.push((params.len(), self.name_sym("an attribute after @")?));
            }
            let n = self.name_sym(|| format!("a parameter NAME:TYPE or ) in ({name} ...)"))?;
            if attrs.last().is_some_and(|(i, a)| *i == params.len() && *a == "literal") && !self.at_type_sym(":") {
                params.push((n, Sym::EMPTY, false));
                continue;
            }
            if !self.type_sym(":") {
                return Err(format!("expected : after {n}, found {}", self.found()));
            }
            let t = self.type_sym_text()?;
            let many = self.type_sym("...");
            params.push((n, t, many));
        }
        self.bump();
        Ok((name, params, attrs))
    }

    /// The head of a definition item; the types of its parameters read where `typed`, else only
    /// read past.
    fn head(&mut self, s: &str, typed: bool) -> Result<Head, String> {
        self.expect(Tok::Open, "(def")?;
        match self.next().as_deref() {
            Some(Tok::Name(n)) if *n == "def" => {}
            Some(Tok::Name(_)) => return Err(format!("expected (def (NAME ...) body): {}", super::source::shown(s))),
            x => return Err(format!("expected def, found {}", show_tok(x))),
        }
        let mut params: Vec<Sym> = Vec::new();
        let mut types: Vec<Option<Ty>> = Vec::new();
        let mut role = None;
        let mut kind = DefKind::Run;
        let mut prefix = false;
        while matches!(self.peek(), Some(Tok::At)) {
            self.bump();
            let a: &'t str = match self.next().as_deref() {
                Some(Tok::Name(a)) => a,
                x => return Err(format!("expected an attribute after @, found {}", show_tok(x))),
            };
            let r = match a {
                "prefix" if role.is_some() => return Err("def @prefix: a @junction or @convert def is called by no name".into()),
                "prefix" => {
                    prefix = true;
                    continue;
                }
                "inline" if let Some(r) = role => return Err(inline_role(r)),
                "inline" => {
                    kind = DefKind::Inline;
                    continue;
                }
                "junction" => Role::Junction,
                "convert" => Role::Convert,
                a => {
                    let known = "@inline @prefix @junction @convert";
                    return Err(format!("unknown attribute @{a} of def; known: {known}"));
                }
            };
            match role {
                _ if prefix => return Err("def @prefix: a @junction or @convert def is called by no name".into()),
                Some(o) => {
                    let (o, r) = (o.attr(), r.attr());
                    let e = "a def is @junction or @convert, not both";
                    return Err(format!("def {o} {r}: {e}"));
                }
                None if kind == DefKind::Inline => return Err(inline_role(r)),
                None => role = Some(r),
            }
            kind = DefKind::Inline;
        }
        self.expect(Tok::Open, "(NAME) after def")?;
        let mut name = self.defined_name_sym(|| "a name after (def (".into())?;
        if prefix {
            name = prefixed_sym(name, "def")?;
        }
        while !matches!(self.peek(), Some(Tok::Close)) {
            let n = self.name_sym(|| format!("a parameter name or ) in (def ({} ...)", lexer::written_name(&name)))?;
            let ty = match self.type_sym(":") {
                false => None,
                true if !typed => {
                    self.ty(None, "a type after :")?;
                    None
                }
                true => {
                    let (at, rest) = (self.at, self.rest.clone());
                    if let Ok((ty, _)) = self.ty(Some(&mut TypeCx { vars: None, this: None, recursive: false }), "a type after :")
                        && (!matches!(ty, Ty::Fn(..)) || ty.is_function())
                    {
                        params.push(n);
                        types.push(Some(ty));
                        continue;
                    }
                    (self.at, self.rest) = (at, rest);
                    let t = self.type_toks("a type after :")?;
                    let w = t.text();
                    match Ty::read(&t) {
                        Ok(ty) if matches!(ty, Ty::Fn(..)) && !ty.is_function() => return Err(format!("type {w} of parameter {n}: a function takes numbers, texts, lists, tuples and functions, and gives one of those")),
                        Ok(ty) => Some(ty),
                        Err(e) if w.contains('(') || !e.starts_with("unknown type") => return Err(format!("type {w} of parameter {n}: {e}")),
                        Err(_) => return Err(format!("unknown type {w} of parameter {n}; known: {}", crate::types::known_types())),
                    }
                }
            };
            params.push(n);
            types.push(ty);
        }
        self.bump();
        Ok(Head { kind, role, name, params, types })
    }
}

/// What the reader expects next, as an error writes it; a closure where the text is built.
trait Expected {
    fn text(self) -> String;
}

impl Expected for &str {
    fn text(self) -> String {
        self.to_string()
    }
}

impl<F: FnOnce() -> String> Expected for F {
    fn text(self) -> String {
        self()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sema::ast::{Fun, Head as Applied, Pipe, Slot};
    use crate::parse::lexer::lex;
    use crate::parse::source::{Program, items_of, top_assignment};
    use crate::interp::vars::var;

    /// How a program divides into steps, calls and arguments, without what the items are. A
    /// call takes the step before it as its last argument (`steps`), so a long pipeline is a deep
    /// shape: it compares and drops on a new stack where the stack runs low.
    #[derive(Debug)]
    enum Shape {
        /// A name; `N`, `S` and `E` for a number, a text and an expression.
        Leaf(String),
        /// Items side by side in parentheses: the function and its arguments.
        Call(Vec<Shape>),
        Steps(Vec<Shape>),
        Tuple(Vec<Shape>),
        Assign(String, Box<Shape>),
    }

    impl PartialEq for Shape {
        fn eq(&self, o: &Shape) -> bool {
            if crate::interp::eval::stack_low() {
                return crate::interp::eval::on_new_stack(|| self == o);
            }
            match (self, o) {
                (Shape::Leaf(a), Shape::Leaf(b)) => a == b,
                (Shape::Call(a), Shape::Call(b)) | (Shape::Steps(a), Shape::Steps(b)) | (Shape::Tuple(a), Shape::Tuple(b)) => a == b,
                (Shape::Assign(a, x), Shape::Assign(b, y)) => a == b && x == y,
                _ => false,
            }
        }
    }

    impl Drop for Shape {
        fn drop(&mut self) {
            if !matches!(self, Shape::Leaf(_)) {
                crate::interp::eval::drop_deep(self, || Shape::Leaf(String::new()));
            }
        }
    }

    fn leaf(s: &str) -> Shape {
        Shape::Leaf(s.into())
    }

    fn call(mut xs: Vec<Shape>) -> Shape {
        if xs.len() == 1 { xs.pop().unwrap() } else { Shape::Call(xs) }
    }

    /// The steps `ss` of a pipeline: a call or a name after a step other than an assignment
    /// takes that step as its last argument, since `g |> (f x)` is the call `(f x g)`.
    fn steps(ss: impl IntoIterator<Item = Shape>) -> Shape {
        let mut out: Vec<Shape> = Vec::new();
        for mut s in ss {
            let given = out.last().is_some_and(|l| !matches!(l, Shape::Assign(..)));
            match &mut s {
                Shape::Call(xs) if given => {
                    let mut xs = std::mem::take(xs);
                    xs.push(out.pop().unwrap());
                    out.push(Shape::Call(xs));
                }
                Shape::Leaf(n) if given && !matches!(n.as_str(), "N" | "S" | "E") => {
                    let n = std::mem::take(n);
                    let last = out.pop().unwrap();
                    out.push(Shape::Call(vec![Shape::Leaf(n), last]));
                }
                _ => out.push(s),
            }
        }
        if out.len() == 1 { out.pop().unwrap() } else { Shape::Steps(out) }
    }

    fn written(p: &Pipeline) -> Shape {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| written(p));
        }
        steps(p.stages.iter().map(|s| call(s.items.iter().map(item).collect())))
    }

    fn item(x: &Syn) -> Shape {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| item(x));
        }
        match &x.node {
            Node::Num(_) => leaf("N"),
            Node::Str(_) => leaf("S"),
            Node::Name(n) | Node::Typed(n, _) => leaf(&full_name(n)),
            Node::Ops(_) | Node::Applied { .. } => leaf("E"),
            Node::Paren(_) if x.head_name().is_some_and(|n| n == "case") => leaf("case"),
            Node::Paren(p) => written(p),
            Node::Tuple(ps) => Shape::Tuple(ps.iter().map(written).collect()),
            Node::Assign(lhs, rhs) => {
                let n = match lhs {
                    Lhs::Name(n) | Lhs::Typed(n, _) => full_name(n),
                    Lhs::Names(ns) => ns.iter().map(|(n, _)| n.as_str()).collect::<Vec<_>>().join(","),
                };
                Shape::Assign(n, Box::new(item(rhs)))
            }
        }
    }

    thread_local! {
        /// The parameters of the definition whose body is read.
        static PARAMS: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
    }

    /// The full name a name written stands for in the parse under way; a local name or a
    /// parameter as it is.
    fn full_name(n: &str) -> String {
        if PARAMS.with(|p| p.borrow().iter().any(|q| q == n)) {
            return n.to_string();
        }
        crate::parse::names::with(|s| s.resolve(Sym::of(n))).ok().flatten().map_or_else(|| n.to_string(), |f| f.to_string())
    }

    fn slot(s: &Slot) -> String {
        match s {
            Slot::Global(i) => var(*i).full().to_string(),
            Slot::Local(n, _) | Slot::Param(_, n, _) => n.to_string(),
            Slot::Given(k) => format!("#{k}"),
        }
    }

    /// The division the elaborated `p` holds: what a call, a sequence or a binding is applied
    /// to, as written.
    fn built(p: &Pipe) -> Shape {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| built(p));
        }
        let applied = |f: &str, args: &[Pipe]| call(std::iter::once(leaf(f)).chain(args.iter().map(built)).collect());
        match p {
            Pipe::Lit(l) if l.written().starts_with('"') => leaf("S"),
            Pipe::Lit(_) => leaf("N"),
            Pipe::Name(n) => leaf(&n.to_string()),
            Pipe::Var(s) => leaf(&slot(s)),
            p if crate::sema::ast::is_op(p) => leaf("E"),
            Pipe::App(Fun::Builtin(b), _) if crate::types::sums::cases(b).is_some() => leaf("case"),
            Pipe::App(Fun::Builtin(b), args) => applied(&b.sig.full(), args),
            Pipe::App(Fun::Def(c), args) => applied(&c.def.full().to_string(), args),
            Pipe::Seq(ps) => steps(seq_shapes(&ps[..]).into_iter()),
            Pipe::Bind(s, rhs, _) => Shape::Assign(slot(s), Box::new(built(rhs))),
            Pipe::FnValue(q) => built(q),
            Pipe::Choice(c) => c.shown().map_or_else(|| leaf("?"), built),
            Pipe::Tuple(ps, _) => Shape::Tuple(ps.iter().map(|(q, _)| built(q)).collect()),
            Pipe::Unpack(ss, q) => Shape::Assign(ss.iter().map(slot).collect::<Vec<_>>().join(","), Box::new(built(q))),
            Pipe::Apply(a) => match &a.head {
                Applied::Call { written, .. } => built(written),
                Applied::Value(f, args) => call(std::iter::once(built(f)).chain(args.iter().map(|(q, _)| built(q))).collect()),
            },
        }
    }

    /// The shapes of the steps `ps`, a sequence the text does not write as an item among them
    /// read as its steps: the reading the check puts in place of the `ast::Choice` of the steps
    /// after a call of a function of the group read together.
    fn seq_shapes(ps: &[Pipe]) -> Vec<Shape> {
        if crate::interp::eval::stack_low() {
            return crate::interp::eval::on_new_stack(|| seq_shapes(ps));
        }
        let mut out = Vec::new();
        for p in ps {
            match p {
                Pipe::Seq(qs) if qs.at.get().is_none() => out.extend(seq_shapes(&qs[..])),
                p => out.push(built(p)),
            }
        }
        out
    }

    /// Where `text` reads, the division of its definitions' bodies and of its top-level
    /// statements as the reader gives it, against the one the elaborated program holds;
    /// whether it reads. `std M` is the source of std's module `M`, which the prelude holds.
    fn compare(what: &str, text: &str) -> bool {
        let mut prog = Program::new();
        let std = what.strip_prefix("std ");
        if std.is_none() && prog.read(text.to_string()).is_err() {
            return false;
        }
        let mut globals = prog.passes.globals.clone();
        if let Some(m) = std {
            globals.space.own = Sym::of(m);
        }
        crate::interp::vars::parsing(&mut globals, || compare_read(what, text, &prog));
        true
    }

    fn compare_read(what: &str, text: &str, prog: &Program) {
        let mut last = std::collections::BTreeMap::new();
        let mut tops = Vec::new();
        for (_, it) in items_of(text).unwrap() {
            if ["(extern", "(rust", "(foreign", "(type", "(trait", "(impl", "(infix", "(prefix", "(literal"].iter().any(|h| it.starts_with(h)) {
                continue;
            }
            let toks = lex(it).unwrap();
            if it.starts_with("(def") {
                let d = definition(&toks, it).unwrap();
                PARAMS.with(|p| *p.borrow_mut() = d.head.params.iter().map(|p| p.to_string()).collect());
                let body = d.body.as_ref().map_or_else(|| steps(std::iter::empty()), written);
                last.insert(crate::parse::names::defined(d.head.name).unwrap().to_string(), body);
                PARAMS.with(|p| p.borrow_mut().clear());
            } else if !it.starts_with("(import") {
                let p = statement(&toks, it).unwrap();
                // A whole item `NAME = VALUE` defines `NAME`, and a later one replaces it in place.
                if top_assignment(it).is_none() || p.stages.len() > 1 {
                    tops.extend(p.stages.iter().map(|s| call(s.items.iter().map(item).collect())));
                }
            }
        }
        for (name, want) in &last {
            let name = crate::sym::Full::of_text(name);
            let named = prog.defs().get_full(name).or_else(|| prog.defs().get_role(name)).unwrap();
            let got = match &named.def {
                Some(d) if built(&d.body) != *want => built(&d.pipeline),
                Some(d) => built(&d.body),
                None => built(&named.pipe()),
            };
            assert_eq!(&got, want, "{what}: def {name}");
        }
        let program = &prog.passes.program[prog.passes.defaults..];
        let got = steps(program.iter().filter(|t| !t.defines).map(|t| built(&t.pipe)));
        assert_eq!(got, steps(tops), "{what}: the top-level statements");
    }

    #[test]
    fn elaboration_keeps_the_division_the_reader_gives() {
        crate::tests::install();
        for (m, text) in crate::std::SOURCES {
            assert!(compare(&format!("std {m}"), text), "{m}");
        }
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/lang");
        let mut read = 0;
        for f in std::fs::read_dir(dir).unwrap() {
            let path = f.unwrap().path();
            if path.extension().is_none_or(|e| e != "tn") {
                continue;
            }
            let text = std::fs::read_to_string(&path).unwrap();
            let mut part = String::new();
            let mut n = 1;
            for line in text.lines().chain(["# ---"]) {
                if line.trim_end() == "# ---" {
                    read += usize::from(compare(&format!("{} [{n}]", path.display()), &part));
                    part.clear();
                    n += 1;
                } else {
                    part.push_str(line);
                    part.push('\n');
                }
            }
        }
        assert!(read > 50, "{read} programs read");
    }
}
