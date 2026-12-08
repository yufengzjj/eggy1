//! Reads tokens into the syntax tree (`syntax`): `a |> b` separates steps, items written side by
//! side in parentheses are a call, `,` separates the positions of a tuple, `NAME = VALUE`
//! assigns, and expressions bind tighter than the side by side items (`(any mul > 1)`).

use super::defs::{DefKind, Role};
use super::lexer::{self, NumForm, Spacing, Tok, prefix_key, show_tok, sym_tok};
use super::sym::Sym;
use super::syntax::{DefItem, Head, Lhs, Node, OpPart, Pipeline, Stage, Syn};
use super::types::Ty;

pub(crate) const NO_ASSIGN: &str = "an assignment is a step; compare with ==";

struct Reader<'t> {
    toks: &'t [Tok<'t>],
    at: usize,
    /// Reading a pattern of a `case`, where `NAME:TYPE` binds a function variable.
    pattern: bool,
    /// What is left of the symbol run at `at` where a type took the start of it (`:<` in
    /// `g:<none | some: a>`).
    rest: Option<Tok<'t>>,
    /// Whether the item read follows an operand in its step.
    loose: bool,
    /// `toks` where they are a registered source's, whose names are interned without a copy.
    statics: Option<&'t [Tok<'static>]>,
}

impl<'t> Reader<'t> {
    fn of_static(toks: &'t [Tok<'static>]) -> Reader<'t> {
        Reader { toks, at: 0, pattern: false, rest: None, loose: false, statics: Some(toks) }
    }
}

/// The pipeline `toks` hold, a top-level statement or the text of a pipeline.
pub(crate) fn statement<'t>(toks: &'t [Tok<'t>]) -> Result<Pipeline<'t>, String> {
    let mut r = Reader { toks, at: 0, pattern: false, rest: None, loose: false, statics: None };
    let p = r.pipeline()?;
    r.end()?;
    Ok(p)
}

/// The right side of an assignment `toks` hold.
pub(crate) fn value<'t>(toks: &'t [Tok<'t>]) -> Result<Syn<'t>, String> {
    let mut r = Reader { toks, at: 0, pattern: false, rest: None, loose: false, statics: None };
    let e = r.rhs()?;
    r.end()?;
    Ok(e)
}

/// The definition item `toks` hold, `s` its text.
pub(crate) fn definition<'t>(toks: &'t [Tok<'t>], s: &str) -> Result<DefItem<'t>, String> {
    let mut r = Reader { toks, at: 0, pattern: false, rest: None, loose: false, statics: None };
    let head = r.head(s, true)?;
    let body = match r.toks.get(r.at) {
        Some(Tok::Close) => None,
        _ => Some(r.pipeline()?),
    };
    r.expect(Tok::Close, ")")?;
    r.end()?;
    if let Some(role) = head.role {
        let written: Vec<_> = std::iter::once(&head.name).chain(&head.params).map(|s| s.as_str()).collect();
        let what = format!("def {} ({})", role.attr(), written.join(" "));
        if head.params.len() != role.arity() {
            return Err(format!("{what}: {}", role.shape()));
        }
        if body.is_none() {
            return Err(format!("{what}: a {} def has a body, the value it gives", role.attr()));
        }
    }
    Ok(DefItem { head, body })
}

/// The key of the function the operator `name` names written before its operand (`@prefix`).
fn prefixed(name: &str, what: &str) -> Result<String, String> {
    match lexer::is_operator_name(name) {
        true => Ok(prefix_key(name)),
        false => Err(format!("{what} @prefix ({name} ...): only an operator's name is written before its operand")),
    }
}

/// `prefixed` of an interned name.
fn prefixed_sym(name: Sym, what: &str) -> Result<Sym, String> {
    match lexer::is_operator_name(&name) {
        true => Ok(Sym::of_fmt(format_args!("{name}{}", lexer::PREFIX_MARK))),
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

/// The `trait` item `toks` hold, `(trait [@ATTR] (NAME a) METHOD ...)`.
pub(crate) fn trait_item(toks: &[Tok<'_>]) -> Result<TraitDecl, String> {
    trait_of(Reader { toks, at: 0, pattern: false, rest: None, loose: false, statics: None })
}

/// `trait_item` of a registered source's tokens.
pub(crate) fn trait_item_static(toks: &[Tok<'static>]) -> Result<TraitDecl, String> {
    trait_of(Reader::of_static(toks))
}

fn trait_of(mut r: Reader<'_>) -> Result<TraitDecl, String> {
    let bad = |r: &Reader| format!("expected (trait [@ATTR] (NAME a) (METHOD PARAM:TYPE ...) RESULT ...), found {}", r.found());
    if r.next().as_deref() != Some(&Tok::Open) || !matches!(r.next().as_deref(), Some(Tok::Name(n)) if *n == "trait") {
        return Err(bad(&r));
    }
    let (attrs, rust) = r.attrs()?;
    if r.next().as_deref() != Some(&Tok::Open) {
        return Err(bad(&r));
    }
    let name = r.name_sym("a trait name after (trait (")?;
    let mut params = Vec::new();
    while r.peek() != Some(&Tok::Close) {
        params.push(r.name_sym(|| format!("a letter or ) in (trait ({name} ...)"))?);
    }
    r.bump();
    let mut methods = Vec::new();
    while r.peek() != Some(&Tok::Close) {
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
/// the trait's name and the type as written.
pub(crate) fn impl_head(toks: &[Tok<'_>]) -> Result<(Vec<Sym>, Sym, Sym), String> {
    impl_head_of(Reader { toks, at: 0, pattern: false, rest: None, loose: false, statics: None })
}

/// `impl_head` of a registered source's tokens.
pub(crate) fn impl_head_static(toks: &[Tok<'static>]) -> Result<(Vec<Sym>, Sym, Sym), String> {
    impl_head_of(Reader::of_static(toks))
}

fn impl_head_of(mut r: Reader<'_>) -> Result<(Vec<Sym>, Sym, Sym), String> {
    let bad = |r: &Reader| format!("expected (impl (TRAIT TYPE) (def ...) ...), found {}", r.found());
    if r.next().as_deref() != Some(&Tok::Open) || !matches!(r.next().as_deref(), Some(Tok::Name(n)) if *n == "impl") {
        return Err(bad(&r));
    }
    let mut attrs = Vec::new();
    while r.peek() == Some(&Tok::At) {
        r.bump();
        attrs.push(r.name_sym("an attribute after @")?);
    }
    if r.next().as_deref() != Some(&Tok::Open) {
        return Err(bad(&r));
    }
    let name = r.name_sym("a trait name after (impl (")?;
    let ty = match r.plain_type() {
        Some(t) if matches!(r.peek(), Some(Tok::Close) | None) => t,
        Some(t) => r.type_args(t.to_string())?,
        None => {
            let t = r.type_atom("a type after the trait")?;
            r.type_args(t)?
        }
    };
    r.expect(Tok::Close, ") after the type of the impl")?;
    Ok((attrs, name, ty))
}

/// The `extern` declaration `toks` hold.
pub(crate) fn extern_item(toks: &[Tok<'_>]) -> Result<Extern, String> {
    Reader { toks, at: 0, pattern: false, rest: None, loose: false, statics: None }.extern_item()
}

/// `extern_item` of a registered source's tokens.
pub(crate) fn extern_item_static(toks: &[Tok<'static>]) -> Result<Extern, String> {
    Reader::of_static(toks).extern_item()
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
/// `(foreign [@ATTR ...] (NAME PARAM ...) CARRIER)`.
pub(crate) fn foreign_item(toks: &[Tok<'_>]) -> Result<ForeignItem, String> {
    foreign_of(Reader { toks, at: 0, pattern: false, rest: None, loose: false, statics: None })
}

/// `foreign_item` of a registered source's tokens.
pub(crate) fn foreign_item_static(toks: &[Tok<'static>]) -> Result<ForeignItem, String> {
    foreign_of(Reader::of_static(toks))
}

fn foreign_of(mut r: Reader<'_>) -> Result<ForeignItem, String> {
    let bad = |r: &Reader| format!("expected (foreign [@ATTR ...] NAME CARRIER) or (foreign [@ATTR ...] (NAME PARAM ...) CARRIER), found {}", r.found());
    if r.next().as_deref() != Some(&Tok::Open) || !matches!(r.next().as_deref(), Some(Tok::Name(n)) if *n == "foreign") {
        return Err(bad(&r));
    }
    let (attrs, path) = r.attrs()?;
    let (name, params) = match r.peek() {
        Some(Tok::Open) => {
            r.bump();
            let name = r.name_sym("a type name after (foreign (")?;
            let mut params = Vec::new();
            while r.peek() != Some(&Tok::Close) {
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
pub(crate) fn fixity_item(toks: &[Tok<'_>]) -> Result<(super::names::Fixity, Vec<String>), String> {
    use super::names::{Assoc, Fixity};
    let mut r = Reader { toks, at: 0, pattern: false, rest: None, loose: false, statics: None };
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
    let mut syms = Vec::new();
    while let Some(Tok::Sym(s, _)) = r.peek() {
        if super::names::qualified(s).is_some() {
            return Err(format!("{s}: a declaration names the operators of its own module, without one"));
        }
        if syms.iter().any(|x| x == s) {
            return Err(format!("{s} is written twice in one declaration"));
        }
        syms.push(s.to_string());
        r.bump();
    }
    if syms.is_empty() || r.peek() != Some(&Tok::Close) {
        return Err(bad(&r));
    }
    r.bump();
    r.end()?;
    Ok((Fixity { assoc, level }, syms))
}

/// A `(literal ...)` item as written: the type of the literals it binds, written as a name, and
/// for a suffix or a string the function that converts them, written `MODULE.FN`.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum LiteralItem {
    /// `(literal integer TYPE)`, `(literal float TYPE)`.
    Numbers(NumForm, String),
    /// `(literal integer SUFFIX MODULE.FN)`, `(literal float SUFFIX MODULE.FN)`.
    Suffix(NumForm, String, String),
    /// `(literal string TYPE MODULE.FN)`.
    Strings(String, String),
}

impl LiteralItem {
    /// The item as written.
    pub(crate) fn written(&self) -> String {
        match self {
            LiteralItem::Numbers(n, t) => format!("(literal {} {t})", n.word()),
            LiteralItem::Suffix(n, s, f) => format!("(literal {} {s} {f})", n.word()),
            LiteralItem::Strings(t, f) => format!("(literal string {t} {f})"),
        }
    }
}

/// The `(literal ...)` item `toks` hold.
pub(crate) fn literal_item(toks: &[Tok<'_>]) -> Result<LiteralItem, String> {
    let shape = "(literal integer TYPE), (literal integer SUFFIX MODULE.FN), (literal float TYPE), (literal float SUFFIX MODULE.FN) or (literal string TYPE MODULE.FN)";
    let names: Option<Vec<&str>> = match toks {
        [Tok::Open, inner @ .., Tok::Close] => inner
            .iter()
            .map(|t| match t {
                Tok::Name(n) => Some(*n),
                _ => None,
            })
            .collect(),
        _ => None,
    };
    let full = |f: &str| match super::names::qualified(f) {
        Some(_) => Ok(f.to_string()),
        None => Err(format!("{f}: the function that converts literals is written MODULE.FN")),
    };
    let form = |n: &str| match n {
        "float" => NumForm::Float,
        _ => NumForm::Integer,
    };
    let plain = |w: &str, what: &str| match super::names::is_part(w) {
        true => Ok(w.to_string()),
        false => Err(format!("{w}: {what} is a name without a module")),
    };
    match names.as_deref() {
        Some(["literal", n @ ("integer" | "float"), t]) => Ok(LiteralItem::Numbers(form(n), t.to_string())),
        Some(["literal", n @ ("integer" | "float"), s, f]) => Ok(LiteralItem::Suffix(form(n), plain(s, "a suffix")?, full(f)?)),
        Some(["literal", "string", t, f]) => Ok(LiteralItem::Strings(t.to_string(), full(f)?)),
        _ => Err(format!("expected {shape}, found {}", toks.iter().map(|t| show_tok(Some(t))).collect::<Vec<_>>().join(" ").replace("( ", "(").replace(" )", ")"))),
    }
}

/// The position of the token after the attributes `@ATTR ...` of an item from `at`, a
/// `@rust PATH` with its path.
pub(crate) fn after_attrs(toks: &[Tok<'_>], at: usize) -> usize {
    let mut r = Reader { toks, at, pattern: false, rest: None, loose: false, statics: None };
    while r.peek() == Some(&Tok::At) {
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
pub(crate) fn rust_item(toks: &[Tok<'_>]) -> Result<Sym, String> {
    rust_of(Reader { toks, at: 0, pattern: false, rest: None, loose: false, statics: None })
}

/// `rust_item` of a registered source's tokens.
pub(crate) fn rust_item_static(toks: &[Tok<'static>]) -> Result<Sym, String> {
    rust_of(Reader::of_static(toks))
}

fn rust_of(mut r: Reader<'_>) -> Result<Sym, String> {
    if r.next().as_deref() != Some(&Tok::Open) || !matches!(r.next().as_deref(), Some(Tok::Name(n)) if *n == "rust") {
        return Err(format!("expected (rust PATH), found {}", r.found()));
    }
    let path = r.rust_path()?;
    r.expect(Tok::Close, "the ) of (rust PATH)")?;
    r.end()?;
    Ok(path)
}

/// The head of the definition item `item` lexed as `toks`, and the position of the token after it.
pub(crate) fn head_at(toks: &[Tok<'_>], item: &str) -> Option<(Head, usize)> {
    let mut r = Reader { toks, at: 0, pattern: false, rest: None, loose: false, statics: None };
    let h = r.head(item, false).ok()?;
    Some((h, r.at))
}

/// The `type` item `toks` hold, `(type NAME STRUCT)` or `(type (NAME PARAM ...) STRUCT)`: the
/// alias's name, its parameters and the type it names, as written.
pub(crate) fn type_item(toks: &[Tok<'_>]) -> Result<TypeItem, String> {
    let mut r = Reader { toks, at: 0, pattern: false, rest: None, loose: false, statics: None };
    let bad = |r: &Reader| format!("expected (type NAME <...>) or (type (NAME PARAM ...) <...>), found {}", r.found());
    if r.next().as_deref() != Some(&Tok::Open) || !matches!(r.next().as_deref(), Some(Tok::Name(n)) if *n == "type") {
        return Err(bad(&r));
    }
    let (mut derives, mut postfix, mut default) = (Vec::new(), false, None);
    while r.peek() == Some(&Tok::At) {
        r.bump();
        match r.name("an attribute after @")?.as_str() {
            "derive" => derives.push(r.name("a trait after @derive")?),
            "postfix" if postfix => return Err("a type has @postfix once".into()),
            "postfix" => postfix = true,
            "default" if default.is_some() => return Err("a type has @default once".into()),
            "default" => default = Some(r.name("the function after @default")?),
            a => return Err(format!("unknown attribute @{a} of a type; known: @derive @postfix @default")),
        }
    }
    let (name, params) = match r.peek() {
        Some(Tok::Open) => {
            r.bump();
            let name = r.name("a type name after (type (")?;
            let mut params = Vec::new();
            while r.peek() != Some(&Tok::Close) {
                params.push(r.name(|| format!("a type parameter or ) in (type ({name} ...)"))?);
            }
            r.bump();
            if params.is_empty() {
                return Err(format!("(type ({name}) ...): a type without parameters is written (type {name} <...>)"));
            }
            (name, params)
        }
        Some(Tok::Name(_)) => (r.name("a type name")?, Vec::new()),
        _ => return Err(bad(&r)),
    };
    let body = r.type_text()?;
    r.expect(Tok::Close, || format!(") after the type {name} names"))?;
    r.end()?;
    Ok(TypeItem { name, params, body, derives, postfix, default })
}

/// An item `(type ...)` as read: its name, parameters, body, the traits of its `@derive`s,
/// whether it has `@postfix`, and the function its `@default` names.
pub(crate) struct TypeItem {
    pub name: String,
    pub params: Vec<String>,
    pub body: String,
    pub derives: Vec<String>,
    pub postfix: bool,
    pub default: Option<String>,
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
        p.stages[0] = Stage { items: vec![Syn { node: Node::Paren(Pipeline { stages: vec![s] }), at }], end };
    }
    p
}

impl<'t> Reader<'t> {
    fn peek(&self) -> Option<&Tok<'t>> {
        self.rest.as_ref().or_else(|| self.toks.get(self.at))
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
        self.rest = Some(rest);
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
            Some(t) => Some(std::borrow::Cow::Owned(t)),
            None => self.toks.get(self.at).map(std::borrow::Cow::Borrowed),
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

    fn name(&mut self, what: impl Expected) -> Result<String, String> {
        match self.next().as_deref() {
            Some(Tok::Name(n)) => Ok(n.to_string()),
            x => Err(format!("expected {}, found {}", what.text(), show_tok(x))),
        }
    }

    /// The name the token at `at`, whose text is `n`, writes, interned.
    fn sym_at(&self, at: usize, n: &str) -> Sym {
        match self.statics.and_then(|t| t.get(at)) {
            Some(Tok::Name(s) | Tok::Path(s) | Tok::Sym(s, _)) => Sym::of_static(s),
            _ => Sym::of(n),
        }
    }

    /// `name`, interned.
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
        let at = self.at;
        let fresh = self.rest.is_none();
        let name = self.defined_name(what)?;
        Ok(match self.toks.get(at) {
            Some(Tok::Name(n) | Tok::Sym(n, _)) if fresh && *n == name => self.sym_at(at, n),
            _ => Sym::of(&name),
        })
    }

    /// The type at the reader where it is a name alone, read.
    fn plain_type(&mut self) -> Option<Sym> {
        if self.rest.is_some() {
            return None;
        }
        let Some(Tok::Name(n)) = self.toks.get(self.at) else { return None };
        match self.toks.get(self.at + 1) {
            Some(Tok::Arrow) => return None,
            Some(Tok::Sym(s, _)) if s.starts_with("->") || s.starts_with('?') => return None,
            _ => {}
        }
        let s = self.sym_at(self.at, n);
        self.bump();
        Some(s)
    }

    /// `type_text`, interned.
    fn type_sym_text(&mut self) -> Result<Sym, String> {
        if let Some(s) = self.plain_type() {
            return Ok(s);
        }
        Ok(Sym::of(&self.type_text()?))
    }

    /// The type `ty` of an impl's head followed by its type arguments, up to its `)`.
    fn type_args(&mut self, mut ty: String) -> Result<Sym, String> {
        while !matches!(self.peek(), Some(Tok::Close) | None) {
            ty = format!("{ty} {}", self.type_atom("a type")?);
        }
        Ok(Sym::of(&ty))
    }

    /// The name a definition or declaration defines: a name, or an operator's symbol, which
    /// white space parts from what follows.
    fn defined_name(&mut self, what: impl Expected) -> Result<String, String> {
        let (name, glued) = match self.next().as_deref() {
            Some(Tok::Name(n)) => (n.to_string(), false),
            Some(Tok::Sym(n, sp)) => (n.to_string(), !sp.after),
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
        while self.peek() == Some(&Tok::Pipe) {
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
            self.loose = !items.is_empty();
            let x = self.item();
            self.loose = false;
            self.pattern = outer;
            let mut x = x?;
            if let Node::Ops(parts) = &mut x.node
                && let Some(OpPart::Prefix { loose: Some(before), .. }) = parts.first_mut()
            {
                *before = items.last().map_or_else(String::new, Syn::text);
            }
            items.push(x);
        }
        Ok(Stage { items, end: self.at })
    }

    /// Whether the token after a name at `at` writes its type: `:`, or a symbol run that starts
    /// with it right after the name (`g:<none | some: a>`).
    fn typed_at(&self, at: usize) -> bool {
        match self.toks.get(at) {
            Some(Tok::Colon) => true,
            Some(Tok::Sym(s, sp)) => s.starts_with(':') && !sp.before,
            _ => false,
        }
    }

    fn item(&mut self) -> Result<Syn<'t>, String> {
        let at = self.at;
        let toks = self.toks;
        if let Some(Tok::Name(n)) = toks.get(self.at)
            && self.rest.is_none()
            && self.typed_at(self.at + 1)
        {
            let s = self.sym_at(self.at, n);
            self.bump();
            self.type_sym(":");
            let t = self.type_text()?;
            if self.pattern && matches!(self.peek(), Some(Tok::Close | Tok::Comma)) {
                return Ok(Syn { node: Node::Typed(s, t), at });
            }
            self.expect(Tok::Assign, || format!("= after {n}:{t}"))?;
            let rhs = self.rhs()?;
            return Ok(Syn { node: Node::Assign(Lhs::Typed(s, t), Box::new(rhs)), at });
        }
        if let Some(names) = self.typed_names() {
            self.bump();
            let rhs = self.rhs()?;
            return Ok(Syn { node: Node::Assign(Lhs::Names(names), Box::new(rhs)), at });
        }
        let e = self.ops()?;
        if self.peek() != Some(&Tok::Assign) {
            return Ok(e);
        }
        let lhs = match &e.node {
            Node::Name(n) => Lhs::Name(*n),
            Node::Tuple(ps) => Lhs::Names(self.names(ps)?),
            _ => return Err(NO_ASSIGN.into()),
        };
        self.bump();
        let rhs = self.rhs()?;
        Ok(Syn { node: Node::Assign(lhs, Box::new(rhs)), at })
    }

    /// `(a:TYPE, b, ...)` before `=`, a type written for some name, read up to the `=`;
    /// `None`, nothing read, for anything else.
    fn typed_names(&mut self) -> Option<Vec<(Sym, Option<String>)>> {
        let start = self.at;
        let names = self.typed_names_at();
        if names.is_none() {
            self.at = start;
            self.rest = None;
        }
        names
    }

    fn typed_names_at(&mut self) -> Option<Vec<(Sym, Option<String>)>> {
        if self.peek() != Some(&Tok::Open) {
            return None;
        }
        self.bump();
        let toks = self.toks;
        let mut names = Vec::new();
        loop {
            let Some(Tok::Name(n)) = toks.get(self.at) else { return None };
            if self.rest.is_some() {
                return None;
            }
            let typed = self.typed_at(self.at + 1);
            let s = self.sym_at(self.at, n);
            self.bump();
            let t = match typed {
                true => {
                    self.type_sym(":");
                    Some(self.type_text().ok()?)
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
        (names.len() >= 2 && names.iter().any(|(_, t)| t.is_some()) && self.peek() == Some(&Tok::Assign)).then_some(names)
    }

    /// The names of `(a, b, ...) = ...`.
    fn names(&self, ps: &[Pipeline<'t>]) -> Result<Vec<(Sym, Option<String>)>, String> {
        let mut names = Vec::new();
        for p in ps {
            match p.single() {
                Some(Syn { node: Node::Name(n), .. }) => names.push((*n, None)),
                _ => {
                    let at = p.stages[0].items[0].at;
                    return Err(format!("expected a name in (a, b, ...) = ..., found {}", show_tok(self.toks.get(at))));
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
        let mut parts = Vec::new();
        let mut loose = std::mem::take(&mut self.loose);
        loop {
            while let Some(Tok::Sym(sym, sp)) = self.toks.get(self.at).filter(|_| self.rest.is_none()) {
                if sp.after {
                    return Err(format!("write {sym}{}: a prefix operator stands right before its operand", written_next(self.toks.get(self.at + 1))));
                }
                parts.push(OpPart::Prefix { sym: Sym::of(sym), at: self.at, loose: std::mem::take(&mut loose).then(String::new) });
                self.bump();
            }
            loose = false;
            let x = self.atom()?;
            let infix = match self.toks.get(self.at).filter(|_| self.rest.is_none()) {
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
                let before = show_tok(self.toks.get(self.at - 1));
                return Err(format!("write {before} {sym} {}: an infix operator has space on both sides or neither", written_next(self.toks.get(self.at + 1))));
            }
            parts.push(OpPart::Infix { sym: Sym::of(sym), at: self.at });
            self.bump();
        }
        Ok(Syn { node: Node::Ops(parts), at })
    }

    fn atom(&mut self) -> Result<Syn<'t>, String> {
        let at = self.at;
        let node = match self.toks.get(self.at) {
            Some(Tok::Num(n)) => Node::Num(*n),
            Some(Tok::Str(s)) => Node::Str(s),
            Some(Tok::Name(n)) if *n == "where" => return Err("a program writes no constraints: the check gives them".into()),
            Some(Tok::Name(n)) => Node::Name(self.sym_at(self.at, n)),
            Some(Tok::Open) => return self.paren(),
            _ => return Err(format!("expected an expression, found {}", self.found())),
        };
        self.bump();
        Ok(Syn { node, at })
    }

    fn paren(&mut self) -> Result<Syn<'t>, String> {
        let at = self.at;
        self.bump();
        if matches!(self.peek(), Some(Tok::Name(n)) if *n == "extern") {
            return Err(super::lexer::NO_EXTERN.into());
        }
        let first = self.pipeline()?;
        let node = match self.peek() {
            Some(Tok::Comma) => {
                let mut ps = vec![first];
                while self.peek() == Some(&Tok::Comma) {
                    self.bump();
                    ps.push(self.pipeline()?);
                }
                if self.peek() != Some(&Tok::Close) {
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
        Ok(Syn { node, at })
    }

    /// A type written after `:`: a name, a list type `[X]`, a tuple type `(A, B, ...)`, `X?`,
    /// or `A->B`.
    fn type_text(&mut self) -> Result<String, String> {
        let mut t = self.type_atom("a type after :")?;
        while self.type_sym("->") {
            t = format!("{t}->{}", self.type_atom("a type after ->")?);
        }
        Ok(t)
    }

    fn type_atom(&mut self, what: &str) -> Result<String, String> {
        let list = self.peek() == Some(&Tok::OpenList);
        let open = self.peek() == Some(&Tok::Open);
        let mut t = match () {
            _ if list => {
                self.bump();
                let e = self.type_text()?;
                self.expect(Tok::CloseList, "] after a list type")?;
                format!("[{e}]")
            }
            _ if self.type_sym("<") => {
                if self.at_type_sym(">") {
                    return Err("a sum has one or more tags: <>".into());
                }
                let mut tags = Vec::new();
                loop {
                    let mut tag = self.name("a tag in <...>")?;
                    if self.type_sym(":") {
                        tag = format!("{tag}: {}", self.type_text()?);
                    }
                    tags.push(tag);
                    if self.type_sym("|") {
                        continue;
                    }
                    if self.type_sym(">") {
                        break;
                    }
                    return Err(format!("expected | or > in <...>, found {}", self.found()));
                }
                format!("<{}>", tags.join(" | "))
            }
            _ if open => {
                self.bump();
                let mut ts = vec![self.type_text()?];
                while !matches!(self.peek(), Some(Tok::Comma | Tok::Close) | None) && !self.at_type_sym(",") {
                    let a = self.type_atom("a type argument")?;
                    *ts.last_mut().unwrap() += &format!(" {a}");
                }
                while self.type_sym(",") {
                    ts.push(self.type_text()?);
                }
                self.expect(Tok::Close, ") after a tuple type")?;
                format!("({})", ts.join(", "))
            }
            _ => self.name(what)?,
        };
        while self.type_sym("?") {
            t.push('?');
        }
        Ok(t)
    }

    /// `( extern @ATTR ... ( NAME PARAM:TYPE[...] ... ) [RESULT] )`, the name an operator's
    /// symbol where it is one.
    fn extern_item(&mut self) -> Result<Extern, String> {
        let bad = |r: &Self| format!("expected (extern [@ATTR ...] (NAME PARAM:TYPE ... LAST:TYPE) RESULT), found {}", r.found());
        if self.next().as_deref() != Some(&Tok::Open) || !matches!(self.next().as_deref(), Some(Tok::Name(n)) if *n == "extern") {
            self.at = self.at.saturating_sub(1);
            return Err(bad(self));
        }
        let (mut attrs, path) = self.attrs()?;
        if self.peek() != Some(&Tok::Open) {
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
        self.expect(Tok::Close, || format!(") after the declaration of {name}"))?;
        self.end()?;
        Ok(Extern { attrs, path, name, params, tails, literals, result, wheres })
    }

    /// The attributes `@ATTR ...` of an `extern`, `foreign` or `trait` item or a method, and the
    /// Rust path of its `@rust PATH`.
    fn attrs(&mut self) -> Result<(Vec<Sym>, Option<Sym>), String> {
        let (mut attrs, mut path) = (Vec::new(), None);
        while matches!(self.peek(), Some(Tok::At)) {
            self.bump();
            match self.name_sym("an attribute after @")? {
                a if a == "rust" && path.is_some() => return Err("@rust is written once".into()),
                a if a == "rust" => path = Some(self.rust_path()?),
                a => attrs.push(a),
            }
        }
        Ok((attrs, path))
    }

    /// A Rust path, `NAME::NAME...` with type arguments in `<...>`, as written without spaces.
    fn rust_path(&mut self) -> Result<Sym, String> {
        let at = self.at;
        if self.rest.is_none()
            && let Some(Tok::Name(n) | Tok::Path(n)) = self.toks.get(at)
            && !n.contains('.')
            && !matches!(self.toks.get(at + 1), Some(Tok::Sym(s, _)) if s.starts_with('<'))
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
        let (mut params, mut attrs) = (Vec::new(), Vec::new());
        while self.peek() != Some(&Tok::Close) {
            while self.peek() == Some(&Tok::At) {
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

    fn head(&mut self, s: &str, typed: bool) -> Result<Head, String> {
        self.expect(Tok::Open, "(def")?;
        let head = self.name("def")?;
        let mut params: Vec<Sym> = Vec::new();
        let mut types: Vec<Option<Ty>> = Vec::new();
        let mut role = None;
        let (kind, name) = match head.as_str() {
            "def" => {
                let mut kind = DefKind::Run;
                let mut prefix = false;
                while self.peek() == Some(&Tok::At) {
                    self.bump();
                    let r = match self.name("an attribute after @")?.as_str() {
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
                let mut name = self.defined_name(|| "a name after (def (".into())?;
                if prefix {
                    name = prefixed(&name, "def")?;
                }
                while self.peek() != Some(&Tok::Close) {
                    let n = self.name_sym(|| format!("a parameter name or ) in (def ({} ...)", lexer::written_name(&name)))?;
                    let ty = if self.type_sym(":") {
                        let t = self.type_text()?;
                        if !typed {
                            params.push(n);
                            types.push(None);
                            continue;
                        }
                        match Ty::parse(&t) {
                            Ok(ty) if matches!(ty, Ty::Fn(..)) && !ty.is_function() => return Err(format!("type {t} of parameter {n}: a function takes numbers, texts, lists, tuples and functions, and gives one of those")),
                            Ok(ty) => Some(ty),
                            Err(e) if t.contains('(') || !e.starts_with("unknown type") => return Err(format!("type {t} of parameter {n}: {e}")),
                            Err(_) => return Err(format!("unknown type {t} of parameter {n}; known: {}", super::types::known_types())),
                        }
                    } else {
                        None
                    };
                    params.push(n);
                    types.push(ty);
                }
                self.bump();
                (kind, Sym::of(&name))
            }
            _ => return Err(format!("expected (def (NAME ...) body): {}", super::source::shown(s))),
        };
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
    use crate::ast::{Fun, Head as Applied, Pipe, Slot};
    use crate::lexer::lex;
    use crate::source::{Program, items_of, top_assignment};
    use crate::vars::var;

    /// How a program divides into steps, calls and arguments, without what the items are.
    #[derive(Debug, PartialEq)]
    enum Shape {
        /// A name; `N`, `S` and `E` for a number, a text and an expression.
        Leaf(String),
        /// Items side by side in parentheses: the function and its arguments.
        Call(Vec<Shape>),
        Steps(Vec<Shape>),
        Tuple(Vec<Shape>),
        Assign(String, Box<Shape>),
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
        for s in ss {
            let given = out.last().is_some_and(|l| !matches!(l, Shape::Assign(..)));
            match s {
                Shape::Call(mut xs) if given => {
                    xs.push(out.pop().unwrap());
                    out.push(Shape::Call(xs));
                }
                Shape::Leaf(n) if given && !matches!(n.as_str(), "N" | "S" | "E") => {
                    let last = out.pop().unwrap();
                    out.push(Shape::Call(vec![Shape::Leaf(n), last]));
                }
                s => out.push(s),
            }
        }
        if out.len() == 1 { out.pop().unwrap() } else { Shape::Steps(out) }
    }

    fn written(p: &Pipeline) -> Shape {
        steps(p.stages.iter().map(|s| call(s.items.iter().map(item).collect())))
    }

    fn item(x: &Syn) -> Shape {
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
        crate::names::with(|s| s.resolve(Sym::of(n))).ok().flatten().map_or_else(|| n.to_string(), |f| f.to_string())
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
        let applied = |f: &str, args: &[Pipe]| call(std::iter::once(leaf(f)).chain(args.iter().map(built)).collect());
        match p {
            Pipe::Lit(l) if l.written().starts_with('"') => leaf("S"),
            Pipe::Lit(_) => leaf("N"),
            Pipe::Name(n) => leaf(&n.to_string()),
            Pipe::Var(s) => leaf(&slot(s)),
            p if crate::ast::is_op(p) => leaf("E"),
            Pipe::App(Fun::Builtin(b), _) if crate::sums::cases(b).is_some() => leaf("case"),
            Pipe::App(Fun::Builtin(b), args) => applied(&b.sig.full(), args),
            Pipe::App(Fun::Def(c), args) => applied(&c.def.full().to_string(), args),
            Pipe::Seq(ps) => steps(ps.iter().map(built)),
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

    /// Where `text` reads, the division of its definitions' bodies and of its top-level
    /// statements as the reader gives it, against the one the elaborated program holds;
    /// whether it reads. `std M` is the source of std's module `M`, which the prelude holds.
    fn compare(what: &str, text: &str) -> bool {
        let mut prog = Program::new();
        let std = what.strip_prefix("std ");
        if std.is_none() && prog.read(text).is_err() {
            return false;
        }
        let mut globals = prog.passes.globals.clone();
        if let Some(m) = std {
            globals.space.own = Sym::of(m);
        }
        crate::vars::parsing(&mut globals, || compare_read(what, text, &prog));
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
                last.insert(crate::names::defined(d.head.name).unwrap().to_string(), body);
                PARAMS.with(|p| p.borrow_mut().clear());
            } else if !it.starts_with("(import") {
                let p = statement(&toks).unwrap();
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
