//! Reads tokens into the syntax tree (`syntax`): `a | b` separates steps, items written side by
//! side in parentheses are a call, `,` separates the positions of a tuple, `NAME = VALUE`
//! assigns, and expressions bind tighter than the side by side items (`(any mul > 1)`).

use super::defs::{DefKind, Role};
use super::lexer::{Tok, show_tok};
use super::syntax::{DefItem, Head, Lhs, Node, Pipeline, Stage, Syn};
use super::types::Ty;

pub(crate) const NO_ASSIGN: &str = "an assignment is a step; compare with ==";

struct Reader<'t> {
    toks: &'t [Tok],
    at: usize,
    /// Reading a pattern of a `case`, where `NAME:TYPE` binds a function variable.
    pattern: bool,
}

/// The pipeline `toks` hold, a top-level statement or the text of a pipeline.
pub(crate) fn statement(toks: &[Tok]) -> Result<Pipeline<'_>, String> {
    let mut r = Reader { toks, at: 0, pattern: false };
    let p = r.pipeline()?;
    r.end()?;
    Ok(p)
}

/// The right side of an assignment `toks` hold.
pub(crate) fn value(toks: &[Tok]) -> Result<Syn<'_>, String> {
    let mut r = Reader { toks, at: 0, pattern: false };
    let e = r.rhs()?;
    r.end()?;
    Ok(e)
}

/// The definition item `toks` hold, `s` its text.
pub(crate) fn definition<'t>(toks: &'t [Tok], s: &str) -> Result<DefItem<'t>, String> {
    let mut r = Reader { toks, at: 0, pattern: false };
    let head = r.head(s, true)?;
    let body = match r.toks.get(r.at) {
        Some(Tok::Close) => None,
        _ => Some(r.pipeline()?),
    };
    r.expect(Tok::Close, ")")?;
    r.end()?;
    if let Some(role) = head.role {
        let written: Vec<_> = std::iter::once(&head.name).chain(&head.params).cloned().collect();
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

/// The error of a def written with `@inline` and the attribute of `role`.
fn inline_role(role: Role) -> String {
    let a = role.attr();
    format!("def {a}: a {a} def is @inline already; write {a} alone, without @inline")
}

/// An `extern` declaration as written: its attributes, its name, each parameter's name, type
/// and whether it is written one or more times (`...`), the positions of the parameters written
/// `@tail`, and its result.
pub(crate) struct Extern {
    pub(crate) attrs: Vec<String>,
    /// The Rust path written after `@rust`.
    pub(crate) path: Option<String>,
    pub(crate) name: String,
    pub(crate) params: Vec<(String, String, bool)>,
    pub(crate) tails: Vec<usize>,
    pub(crate) result: Option<String>,
    /// The constraints after `where`: each letter and the trait names it needs.
    pub(crate) wheres: Vec<(String, Vec<String>)>,
}

/// A method of a `trait` item as written, with the Rust name its `@rust NAME` gives.
pub(crate) struct MethodDecl {
    pub(crate) attrs: Vec<String>,
    pub(crate) rust: Option<String>,
    pub(crate) name: String,
    pub(crate) params: Vec<(String, String, bool)>,
    pub(crate) result: Option<String>,
}

/// A `trait` item as written: its attributes, the Rust path of its `@rust PATH`, its name, its
/// parameters and its methods.
pub(crate) struct TraitDecl {
    pub(crate) attrs: Vec<String>,
    pub(crate) rust: Option<String>,
    pub(crate) name: String,
    pub(crate) params: Vec<String>,
    pub(crate) methods: Vec<MethodDecl>,
}

/// The `trait` item `toks` hold, `(trait [@ATTR] (NAME a) METHOD ...)`.
pub(crate) fn trait_item(toks: &[Tok]) -> Result<TraitDecl, String> {
    let mut r = Reader { toks, at: 0, pattern: false };
    let bad = |r: &Reader| format!("expected (trait [@ATTR] (NAME a) (METHOD PARAM:TYPE ...) RESULT ...), found {}", r.found());
    if r.next() != Some(Tok::Open) || !matches!(r.next(), Some(Tok::Name(n)) if n == "trait") {
        return Err(bad(&r));
    }
    let (attrs, rust) = r.attrs()?;
    if r.next() != Some(Tok::Open) {
        return Err(bad(&r));
    }
    let name = r.name("a trait name after (trait (")?;
    let mut params = Vec::new();
    while r.peek() != Some(&Tok::Close) {
        params.push(r.name(|| format!("a letter or ) in (trait ({name} ...)"))?);
    }
    r.at += 1;
    let mut methods = Vec::new();
    while r.peek() != Some(&Tok::Close) {
        let (attrs, method_rust) = r.attrs()?;
        let (name, params, param_attrs) = r.signature("(trait")?;
        if let Some((_, a)) = param_attrs.first() {
            return Err(format!("{name}: @{a}: the parameters of a method take no attributes"));
        }
        let result = match r.peek() {
            Some(Tok::Close | Tok::At) | None => None,
            _ => Some(r.type_text()?),
        };
        methods.push(MethodDecl { attrs, rust: method_rust, name, params, result });
    }
    r.at += 1;
    r.end()?;
    if methods.is_empty() {
        return Err(format!("trait {name} has no methods: write (trait ({name} a) (METHOD PARAM:TYPE ...) RESULT)"));
    }
    Ok(TraitDecl { attrs, rust, name, params, methods })
}

/// The head of the `impl` item `toks` hold, `(impl @ATTR ... (TRAIT TYPE) ...)`: its attributes,
/// the trait's name and the type as written.
pub(crate) fn impl_head(toks: &[Tok]) -> Result<(Vec<String>, String, String), String> {
    let mut r = Reader { toks, at: 0, pattern: false };
    let bad = |r: &Reader| format!("expected (impl (TRAIT TYPE) (def ...) ...), found {}", r.found());
    if r.next() != Some(Tok::Open) || !matches!(r.next(), Some(Tok::Name(n)) if n == "impl") {
        return Err(bad(&r));
    }
    let mut attrs = Vec::new();
    while r.peek() == Some(&Tok::At) {
        r.at += 1;
        attrs.push(r.name("an attribute after @")?);
    }
    if r.next() != Some(Tok::Open) {
        return Err(bad(&r));
    }
    let name = r.name("a trait name after (impl (")?;
    let mut ty = r.type_atom("a type after the trait")?;
    while !matches!(r.peek(), Some(Tok::Close) | None) {
        ty = format!("{ty} {}", r.type_atom("a type")?);
    }
    r.expect(Tok::Close, ") after the type of the impl")?;
    Ok((attrs, name, ty))
}

/// The `extern` declaration `toks` hold.
pub(crate) fn extern_item(toks: &[Tok]) -> Result<Extern, String> {
    Reader { toks, at: 0, pattern: false }.extern_item()
}

/// A `foreign` item as read: its attributes, the Rust path after `@rust`, the type's name, its
/// parameters and its carrier.
pub(crate) struct ForeignItem {
    pub(crate) attrs: Vec<String>,
    pub(crate) path: Option<String>,
    pub(crate) name: String,
    pub(crate) params: Vec<String>,
    pub(crate) carrier: String,
}

/// The `foreign` item `toks` hold, `(foreign [@ATTR ...] NAME CARRIER)` or
/// `(foreign [@ATTR ...] (NAME PARAM ...) CARRIER)`.
pub(crate) fn foreign_item(toks: &[Tok]) -> Result<ForeignItem, String> {
    let mut r = Reader { toks, at: 0, pattern: false };
    let bad = |r: &Reader| format!("expected (foreign [@ATTR ...] NAME CARRIER) or (foreign [@ATTR ...] (NAME PARAM ...) CARRIER), found {}", r.found());
    if r.next() != Some(Tok::Open) || !matches!(r.next(), Some(Tok::Name(n)) if n == "foreign") {
        return Err(bad(&r));
    }
    let (attrs, path) = r.attrs()?;
    let (name, params) = match r.peek() {
        Some(Tok::Open) => {
            r.at += 1;
            let name = r.name("a type name after (foreign (")?;
            let mut params = Vec::new();
            while r.peek() != Some(&Tok::Close) {
                params.push(r.name(|| format!("a type parameter or ) in (foreign ({name} ...)"))?);
            }
            r.at += 1;
            if params.is_empty() {
                return Err(format!("(foreign ({name}) ...): a type without parameters is written (foreign {name} CARRIER)"));
            }
            (name, params)
        }
        Some(Tok::Name(_)) => (r.name("a type name")?, Vec::new()),
        _ => return Err(bad(&r)),
    };
    let carrier = r.name(|| format!("a carrier after (foreign {name} ...)"))?;
    r.expect(Tok::Close, || format!(") after the carrier of {name}"))?;
    r.end()?;
    Ok(ForeignItem { attrs, path, name, params, carrier })
}

/// The position of the token after the attributes `@ATTR ...` of an item from `at`, a
/// `@rust PATH` with its path.
pub(crate) fn after_attrs(toks: &[Tok], at: usize) -> usize {
    let mut r = Reader { toks, at, pattern: false };
    while r.peek() == Some(&Tok::At) {
        r.at += 1;
        if let Some(Tok::Name(n)) = r.next()
            && n == "rust"
        {
            let _ = r.rust_path();
        }
    }
    r.at
}

/// The Rust path of the item `(rust PATH)` `toks` hold.
pub(crate) fn rust_item(toks: &[Tok]) -> Result<String, String> {
    let mut r = Reader { toks, at: 0, pattern: false };
    if r.next() != Some(Tok::Open) || !matches!(r.next(), Some(Tok::Name(n)) if n == "rust") {
        return Err(format!("expected (rust PATH), found {}", r.found()));
    }
    let path = r.rust_path()?;
    r.expect(Tok::Close, "the ) of (rust PATH)")?;
    r.end()?;
    Ok(path)
}

/// The head of the definition item `item` lexed as `toks`, and the position of the token after it.
pub(crate) fn head_at(toks: &[Tok], item: &str) -> Option<(Head, usize)> {
    let mut r = Reader { toks, at: 0, pattern: false };
    let h = r.head(item, false).ok()?;
    Some((h, r.at))
}

/// The `type` item `toks` hold, `(type NAME STRUCT)` or `(type (NAME PARAM ...) STRUCT)`: the
/// alias's name, its parameters and the type it names, as written.
pub(crate) fn type_item(toks: &[Tok]) -> Result<TypeItem, String> {
    let mut r = Reader { toks, at: 0, pattern: false };
    let bad = |r: &Reader| format!("expected (type NAME <...>) or (type (NAME PARAM ...) <...>), found {}", r.found());
    if r.next() != Some(Tok::Open) || !matches!(r.next(), Some(Tok::Name(n)) if n == "type") {
        return Err(bad(&r));
    }
    let (mut derives, mut postfix, mut default) = (Vec::new(), false, None);
    while r.peek() == Some(&Tok::At) {
        r.at += 1;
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
            r.at += 1;
            let name = r.name("a type name after (type (")?;
            let mut params = Vec::new();
            while r.peek() != Some(&Tok::Close) {
                params.push(r.name(|| format!("a type parameter or ) in (type ({name} ...)"))?);
            }
            r.at += 1;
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

fn starts_item(t: Option<&Tok>) -> bool {
    matches!(t, Some(Tok::Num(_) | Tok::Str(_) | Tok::Name(_) | Tok::Not | Tok::Open))
}

/// The pipeline `p` in parentheses opened at token `at`: items side by side before its first
/// `|` are a call of their own, `(f x | g)` is `((f x) | g)`.
fn call_first(mut p: Pipeline<'_>, at: usize) -> Pipeline<'_> {
    if p.stages.len() > 1 && p.stages[0].items.len() > 1 {
        let s = p.stages[0].clone();
        let end = s.end;
        p.stages[0] = Stage { items: vec![Syn { node: Node::Paren(Pipeline { stages: vec![s] }), at }], end };
    }
    p
}

fn arith(c: char) -> &'static str {
    match c {
        '+' => "+",
        '-' => "-",
        '*' => "*",
        _ => "/",
    }
}

impl<'t> Reader<'t> {
    fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.at)
    }

    fn found(&self) -> String {
        show_tok(self.peek())
    }

    fn next(&mut self) -> Option<Tok> {
        let t = self.toks.get(self.at).cloned();
        self.at += 1;
        t
    }

    fn expect(&mut self, t: Tok, what: impl Expected) -> Result<(), String> {
        match self.next() {
            Some(x) if x == t => Ok(()),
            x => Err(format!("expected {}, found {}", what.text(), show_tok(x.as_ref()))),
        }
    }

    fn name(&mut self, what: impl Expected) -> Result<String, String> {
        match self.next() {
            Some(Tok::Name(n)) => Ok(n),
            x => Err(format!("expected {}, found {}", what.text(), show_tok(x.as_ref()))),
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
        while self.peek() == Some(&Tok::Bar) {
            self.at += 1;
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
                Some(Node::Name("case")) => items.len() % 2 == 1,
                _ => self.pattern,
            };
            let outer = std::mem::replace(&mut self.pattern, pattern);
            let x = self.item();
            self.pattern = outer;
            items.push(x?);
        }
        Ok(Stage { items, end: self.at })
    }

    fn item(&mut self) -> Result<Syn<'t>, String> {
        let at = self.at;
        let toks = self.toks;
        if let (Some(Tok::Name(n)), Some(Tok::Colon)) = (toks.get(self.at), toks.get(self.at + 1)) {
            self.at += 2;
            let t = self.type_text()?;
            if self.pattern && matches!(self.peek(), Some(Tok::Close | Tok::Comma)) {
                return Ok(Syn { node: Node::Typed(n, t), at });
            }
            self.expect(Tok::Assign, || format!("= after {n}:{t}"))?;
            let rhs = self.rhs()?;
            return Ok(Syn { node: Node::Assign(Lhs::Typed(n, t), Box::new(rhs)), at });
        }
        if let Some(names) = self.typed_names() {
            self.at += 1;
            let rhs = self.rhs()?;
            return Ok(Syn { node: Node::Assign(Lhs::Names(names), Box::new(rhs)), at });
        }
        let e = self.or()?;
        if self.peek() != Some(&Tok::Assign) {
            return Ok(e);
        }
        let lhs = match &e.node {
            Node::Name(n) => Lhs::Name(n),
            Node::Tuple(ps) => Lhs::Names(self.names(ps)?),
            _ => return Err(NO_ASSIGN.into()),
        };
        self.at += 1;
        let rhs = self.rhs()?;
        Ok(Syn { node: Node::Assign(lhs, Box::new(rhs)), at })
    }

    /// `(a:TYPE, b, ...)` before `=`, a type written for some name, read up to the `=`;
    /// `None`, nothing read, for anything else.
    fn typed_names(&mut self) -> Option<Vec<(&'t str, Option<String>)>> {
        let start = self.at;
        let names = self.typed_names_at();
        if names.is_none() {
            self.at = start;
        }
        names
    }

    fn typed_names_at(&mut self) -> Option<Vec<(&'t str, Option<String>)>> {
        if self.peek() != Some(&Tok::Open) {
            return None;
        }
        self.at += 1;
        let toks = self.toks;
        let mut names = Vec::new();
        loop {
            let Some(Tok::Name(n)) = toks.get(self.at) else { return None };
            self.at += 1;
            let t = match self.peek() {
                Some(Tok::Colon) => {
                    self.at += 1;
                    Some(self.type_text().ok()?)
                }
                _ => None,
            };
            names.push((n.as_str(), t));
            match self.peek() {
                Some(Tok::Comma) => self.at += 1,
                Some(Tok::Close) => break,
                _ => return None,
            }
        }
        self.at += 1;
        (names.len() >= 2 && names.iter().any(|(_, t)| t.is_some()) && self.peek() == Some(&Tok::Assign)).then_some(names)
    }

    /// The names of `(a, b, ...) = ...`.
    fn names(&self, ps: &[Pipeline<'t>]) -> Result<Vec<(&'t str, Option<String>)>, String> {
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

    fn or(&mut self) -> Result<Syn<'t>, String> {
        let at = self.at;
        let mut a = self.and()?;
        while self.peek() == Some(&Tok::Or) {
            self.at += 1;
            let b = self.and()?;
            a = Syn { node: Node::Op("||", Box::new(a), Box::new(b)), at };
        }
        Ok(a)
    }

    fn and(&mut self) -> Result<Syn<'t>, String> {
        let at = self.at;
        let mut a = self.not()?;
        while self.peek() == Some(&Tok::And) {
            self.at += 1;
            let b = self.not()?;
            a = Syn { node: Node::Op("&&", Box::new(a), Box::new(b)), at };
        }
        Ok(a)
    }

    fn not(&mut self) -> Result<Syn<'t>, String> {
        let at = self.at;
        if self.peek() == Some(&Tok::Not) {
            self.at += 1;
            let e = self.not()?;
            return Ok(Syn { node: Node::Not(Box::new(e)), at });
        }
        let a = self.sum()?;
        let Some(&Tok::Cmp(cmp)) = self.peek() else { return Ok(a) };
        self.at += 1;
        let b = self.sum()?;
        Ok(Syn { node: Node::Op(cmp, Box::new(a), Box::new(b)), at })
    }

    fn sum(&mut self) -> Result<Syn<'t>, String> {
        let at = self.at;
        let mut a = self.product()?;
        while let Some(&Tok::Arith(o @ ('+' | '-'))) = self.peek() {
            self.at += 1;
            let b = self.product()?;
            a = Syn { node: Node::Op(arith(o), Box::new(a), Box::new(b)), at };
        }
        Ok(a)
    }

    fn product(&mut self) -> Result<Syn<'t>, String> {
        let at = self.at;
        let mut a = self.atom()?;
        while let Some(&Tok::Arith(o @ ('*' | '/'))) = self.peek() {
            self.at += 1;
            let b = self.atom()?;
            a = Syn { node: Node::Op(arith(o), Box::new(a), Box::new(b)), at };
        }
        Ok(a)
    }

    fn atom(&mut self) -> Result<Syn<'t>, String> {
        let at = self.at;
        let node = match self.toks.get(self.at) {
            Some(Tok::Num(n)) => Node::Num(*n),
            Some(Tok::Str(s)) => Node::Str(s),
            Some(Tok::Name(n)) if n == "where" => return Err("a program writes no constraints: the check gives them".into()),
            Some(Tok::Name(n)) => Node::Name(n),
            Some(Tok::Open) => return self.paren(),
            _ => return Err(format!("expected an expression, found {}", self.found())),
        };
        self.at += 1;
        Ok(Syn { node, at })
    }

    fn paren(&mut self) -> Result<Syn<'t>, String> {
        let at = self.at;
        self.at += 1;
        if matches!(self.peek(), Some(Tok::Name(n)) if n == "extern") {
            return Err(super::lexer::NO_EXTERN.into());
        }
        let first = self.pipeline()?;
        let node = match self.peek() {
            Some(Tok::Comma) => {
                let mut ps = vec![first];
                while self.peek() == Some(&Tok::Comma) {
                    self.at += 1;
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
                self.at += 1;
                return Ok(first.stages.into_iter().next().unwrap().items.into_iter().next().unwrap());
            }
            Some(Tok::Close) => Node::Paren(call_first(first, at)),
            t => return Err(format!("expected ), found {}", show_tok(t))),
        };
        self.at += 1;
        Ok(Syn { node, at })
    }

    /// A type written after `:`: a name, a list type `[X]`, a tuple type `(A, B, ...)`, `X?`,
    /// or `A->B`.
    fn type_text(&mut self) -> Result<String, String> {
        let mut t = self.type_atom("a type after :")?;
        while self.peek() == Some(&Tok::Arrow) {
            self.at += 1;
            t = format!("{t}->{}", self.type_atom("a type after ->")?);
        }
        Ok(t)
    }

    fn type_atom(&mut self, what: &str) -> Result<String, String> {
        let mut t = match self.peek() {
            Some(Tok::OpenList) => {
                self.at += 1;
                let e = self.type_text()?;
                self.expect(Tok::CloseList, "] after a list type")?;
                format!("[{e}]")
            }
            Some(Tok::Cmp("<")) => {
                self.at += 1;
                if self.peek() == Some(&Tok::Cmp(">")) {
                    return Err("a sum has one or more tags: <>".into());
                }
                let mut tags = Vec::new();
                loop {
                    let mut tag = self.name("a tag in <...>")?;
                    if self.peek() == Some(&Tok::Colon) {
                        self.at += 1;
                        tag = format!("{tag}: {}", self.type_text()?);
                    }
                    tags.push(tag);
                    match self.next() {
                        Some(Tok::Bar) => {}
                        Some(Tok::Cmp(">")) => break,
                        Some(Tok::Cmp(">=")) => return Err("write a space between > and =".into()),
                        t => return Err(format!("expected | or > in <...>, found {}", show_tok(t.as_ref()))),
                    }
                }
                format!("<{}>", tags.join(" | "))
            }
            Some(Tok::Open) => {
                self.at += 1;
                let mut ts = vec![self.type_text()?];
                while !matches!(self.peek(), Some(Tok::Comma | Tok::Close) | None) {
                    let a = self.type_atom("a type argument")?;
                    *ts.last_mut().unwrap() += &format!(" {a}");
                }
                while self.peek() == Some(&Tok::Comma) {
                    self.at += 1;
                    ts.push(self.type_text()?);
                }
                self.expect(Tok::Close, ") after a tuple type")?;
                format!("({})", ts.join(", "))
            }
            _ => self.name(what)?,
        };
        while self.peek() == Some(&Tok::Question) {
            self.at += 1;
            t.push('?');
        }
        Ok(t)
    }

    /// `( extern @ATTR ... ( NAME PARAM:TYPE[...] ... ) [RESULT] )`, the name an operator's
    /// symbol where it is one.
    fn extern_item(&mut self) -> Result<Extern, String> {
        let bad = |r: &Self| format!("expected (extern [@ATTR ...] (NAME PARAM:TYPE ... LAST:TYPE) RESULT), found {}", r.found());
        if self.next() != Some(Tok::Open) || !matches!(self.next(), Some(Tok::Name(n)) if n == "extern") {
            self.at = self.at.saturating_sub(1);
            return Err(bad(self));
        }
        let (attrs, path) = self.attrs()?;
        if self.peek() != Some(&Tok::Open) {
            return Err(bad(self));
        }
        let (name, params, param_attrs) = self.signature("(extern")?;
        let mut tails = Vec::new();
        for (i, a) in param_attrs {
            match a.as_str() {
                "tail" => tails.push(i),
                a => return Err(format!("{name}: unknown attribute @{a} of a parameter; known: @tail")),
            }
        }
        let result = match self.peek() {
            Some(Tok::Close) => None,
            Some(Tok::Name(w)) if w == "where" => None,
            _ => Some(self.type_text()?),
        };
        let mut wheres: Vec<(String, Vec<String>)> = Vec::new();
        if matches!(self.peek(), Some(Tok::Name(w)) if w == "where") {
            self.at += 1;
            loop {
                let v = self.name("a letter after where")?;
                self.expect(Tok::Colon, || format!(": after {v}"))?;
                let mut ts = vec![self.name(|| format!("a trait after {v}:"))?];
                while self.peek() == Some(&Tok::Arith('+')) {
                    self.at += 1;
                    ts.push(self.name("a trait after +")?);
                }
                wheres.push((v, ts));
                if self.peek() != Some(&Tok::Comma) {
                    break;
                }
                self.at += 1;
            }
        }
        self.expect(Tok::Close, || format!(") after the declaration of {name}"))?;
        self.end()?;
        Ok(Extern { attrs, path, name, params, tails, result, wheres })
    }

    /// The attributes `@ATTR ...` of an `extern`, `foreign` or `trait` item or a method, and the
    /// Rust path of its `@rust PATH`.
    fn attrs(&mut self) -> Result<(Vec<String>, Option<String>), String> {
        let (mut attrs, mut path) = (Vec::new(), None);
        while matches!(self.peek(), Some(Tok::At)) {
            self.at += 1;
            match self.name("an attribute after @")? {
                a if a == "rust" && path.is_some() => return Err("@rust is written once".into()),
                a if a == "rust" => path = Some(self.rust_path()?),
                a => attrs.push(a),
            }
        }
        Ok((attrs, path))
    }

    /// A Rust path, `NAME::NAME...` with type arguments in `<...>`, as written without spaces.
    fn rust_path(&mut self) -> Result<String, String> {
        let mut out = String::new();
        self.rust_path_into(&mut out)?;
        Ok(out)
    }

    fn rust_path_into(&mut self, out: &mut String) -> Result<(), String> {
        match self.next() {
            Some(Tok::Name(n)) if n.contains('.') => return Err(format!("a Rust path is written with ::, not .: {n}")),
            Some(Tok::Name(n) | Tok::Path(n)) => out.push_str(&n),
            x => return Err(format!("expected a Rust path, found {}", show_tok(x.as_ref()))),
        }
        if matches!(self.peek(), Some(Tok::Cmp("<"))) {
            self.at += 1;
            out.push('<');
            loop {
                self.rust_path_into(out)?;
                match self.next() {
                    Some(Tok::Comma) => out.push(','),
                    Some(Tok::Cmp(">")) => break,
                    x => return Err(format!("expected , or > in the type arguments of a Rust path, found {}", show_tok(x.as_ref()))),
                }
            }
            out.push('>');
        }
        Ok(())
    }

    /// `( NAME [@ATTR ...] PARAM:TYPE[...] ... )`, the name an operator's symbol where it is one,
    /// and the attributes written before the parameters, each with its parameter's position.
    #[allow(clippy::type_complexity)]
    fn signature(&mut self, after: &str) -> Result<(String, Vec<(String, String, bool)>, Vec<(usize, String)>), String> {
        self.expect(Tok::Open, || format!("( of a signature after {after}"))?;
        let name = match self.next() {
            Some(Tok::Name(n)) => n,
            Some(t @ (Tok::Arith(_) | Tok::Cmp(_) | Tok::And | Tok::Or | Tok::Not)) => show_tok(Some(&t)),
            t => return Err(format!("expected a name after {after} (, found {}", show_tok(t.as_ref()))),
        };
        let (mut params, mut attrs) = (Vec::new(), Vec::new());
        while self.peek() != Some(&Tok::Close) {
            while self.peek() == Some(&Tok::At) {
                self.at += 1;
                attrs.push((params.len(), self.name("an attribute after @")?));
            }
            let n = self.name(|| format!("a parameter NAME:TYPE or ) in ({name} ...)"))?;
            self.expect(Tok::Colon, || format!(": after {n}"))?;
            let t = self.type_text()?;
            let many = self.peek() == Some(&Tok::Ellipsis);
            self.at += usize::from(many);
            params.push((n, t, many));
        }
        self.at += 1;
        Ok((name, params, attrs))
    }

    fn head(&mut self, s: &str, typed: bool) -> Result<Head, String> {
        self.expect(Tok::Open, "(def")?;
        let head = self.name("def")?;
        let mut params: Vec<String> = Vec::new();
        let mut types: Vec<Option<Ty>> = Vec::new();
        let mut role = None;
        let (kind, name) = match head.as_str() {
            "def" => {
                let mut kind = DefKind::Run;
                while self.peek() == Some(&Tok::At) {
                    self.at += 1;
                    let r = match self.name("an attribute after @")?.as_str() {
                        "inline" if let Some(r) = role => return Err(inline_role(r)),
                        "inline" => {
                            kind = DefKind::Inline;
                            continue;
                        }
                        "junction" => Role::Junction,
                        "convert" => Role::Convert,
                        a => {
                            let known = "@inline @junction @convert";
                            return Err(format!("unknown attribute @{a} of def; known: {known}"));
                        }
                    };
                    match role {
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
                let name = match self.next() {
                    Some(Tok::Name(n)) => n,
                    Some(t @ (Tok::Arith(_) | Tok::Cmp(_) | Tok::And | Tok::Or | Tok::Not)) => show_tok(Some(&t)),
                    t => return Err(format!("expected a name after (def (, found {}", show_tok(t.as_ref()))),
                };
                while self.peek() != Some(&Tok::Close) {
                    let n = self.name(|| format!("a parameter name or ) in (def ({name} ...)"))?;
                    let ty = if self.peek() == Some(&Tok::Colon) {
                        self.at += 1;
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
                self.at += 1;
                (kind, name)
            }
            _ => return Err(format!("expected (def (NAME ...) body): {s}")),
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
    use crate::ast::{Fun, Head as Applied, Lit, Pipe, Slot};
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
    /// takes that step as its last argument, since `g | (f x)` is the call `(f x g)`.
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
            Node::Name(n) if crate::names::constant(n).is_some() => leaf("N"),
            Node::Str(_) => leaf("S"),
            Node::Name(n) | Node::Typed(n, _) => leaf(&full_name(n)),
            Node::Not(_) | Node::Op(..) => leaf("E"),
            Node::Paren(_) if x.head_name() == Some("case") => leaf("case"),
            Node::Paren(p) => written(p),
            Node::Tuple(ps) => Shape::Tuple(ps.iter().map(written).collect()),
            Node::Assign(lhs, rhs) => {
                let n = match lhs {
                    Lhs::Name(n) | Lhs::Typed(n, _) => full_name(n),
                    Lhs::Names(ns) => ns.iter().map(|(n, _)| *n).collect::<Vec<_>>().join(","),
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
        crate::names::with(|s| s.resolve(n)).ok().flatten().unwrap_or_else(|| n.to_string())
    }

    fn slot(s: &Slot) -> String {
        match s {
            Slot::Global(i) => var(*i).full(),
            Slot::Local(n, _) | Slot::Param(_, n, _) => n.clone(),
            Slot::Given(k) => format!("#{k}"),
        }
    }

    /// The division the elaborated `p` holds: what a call, a sequence or a binding is applied
    /// to, as written.
    fn built(p: &Pipe) -> Shape {
        let applied = |f: &str, args: &[Pipe]| call(std::iter::once(leaf(f)).chain(args.iter().map(built)).collect());
        match p {
            Pipe::Lit(Lit::Word(_)) => leaf("N"),
            Pipe::Lit(Lit::Str(_)) => leaf("S"),
            Pipe::Name(n) => leaf(n),
            Pipe::Var(s) => leaf(&slot(s)),
            p if crate::ast::op_of(p).is_some() => leaf("E"),
            Pipe::App(Fun::Builtin(b), _) if crate::sums::cases(b).is_some() => leaf("case"),
            Pipe::App(Fun::Builtin(b), args) => applied(&b.sig.full(), args),
            Pipe::App(Fun::Def(c), args) => applied(&c.def.full(), args),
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
            globals.space.own = m.into();
        }
        crate::vars::parsing(&mut globals, || compare_read(what, text, &prog));
        true
    }

    fn compare_read(what: &str, text: &str, prog: &Program) {
        let mut last = std::collections::BTreeMap::new();
        let mut tops = Vec::new();
        for (_, it) in items_of(text).unwrap() {
            if it.starts_with("(extern") || it.starts_with("(rust") || it.starts_with("(foreign") || it.starts_with("(type") || it.starts_with("(trait") || it.starts_with("(impl") {
                continue;
            }
            let toks = lex(&it).unwrap();
            if it.starts_with("(def") {
                let d = definition(&toks, &it).unwrap();
                PARAMS.with(|p| *p.borrow_mut() = d.head.params.clone());
                let body = d.body.as_ref().map_or_else(|| steps(std::iter::empty()), written);
                last.insert(crate::names::defined(&d.head.name).unwrap(), body);
                PARAMS.with(|p| p.borrow_mut().clear());
            } else if !it.starts_with("(import") {
                let p = statement(&toks).unwrap();
                // A whole item `NAME = VALUE` defines `NAME`, and a later one replaces it in place.
                if top_assignment(&it).is_none() || p.stages.len() > 1 {
                    tops.extend(p.stages.iter().map(|s| call(s.items.iter().map(item).collect())));
                }
            }
        }
        for (name, want) in &last {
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
