//! The types of the pipeline language and the signatures of functions: `Ty`, `Param`, `Sig`
//! and the calling kinds `Kind`.

use std::fmt;
use std::sync::Arc;

/// A foreign type a library registers for its values (`host::ELEMENTS`), written by its name.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Elem(u8);

impl Elem {
    pub fn name(self) -> &'static str {
        super::host::ELEMENTS[self.0 as usize]
    }

    fn named(w: &str) -> Option<Elem> {
        super::host::ELEMENTS.iter().position(|n| *n == w).map(|i| Elem(i as u8))
    }
}

/// A parameter or result type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ty {
    Num,
    /// A string literal `"..."`.
    Text,
    /// A value only formatted (`print`): any value.
    Any,
    /// A value of a type a library registers (`term`).
    Foreign(Elem),
    /// `[X]`: a list of values of one type.
    List(Arc<Ty>),
    /// `X?`: a value of `X` or none; never itself `Y?`.
    Opt(Arc<Ty>),
    /// A type variable: in a declaration, the letters by first appearance (`a` is 0); while a
    /// pipeline is checked, a variable of the inference (`infer::Infer`).
    Var(u32),
    /// `A->B`; `A->B->C` takes `A` and `B` and gives `C`.
    Fn(Arc<Ty>, Arc<Ty>),
    /// The result of a function type that is itself a function, `B->C` in `A->(B->C)`: the
    /// function takes `A` alone and gives that function value. Only as the result of `Fn`.
    Returned(Arc<Ty>),
    /// `(A, B, ...)`: a tuple of two or more values, each position of its own type.
    Tuple(Arc<[Ty]>),
    /// The result of a function declared without one (`print`, `assert`): a step that gives it
    /// passes its input on.
    Nothing,
}

impl Ty {
    const WORDS: [(&'static str, Ty); 3] = [("num", Ty::Num), ("text", Ty::Text), ("any", Ty::Any)];

    /// The host's element type, `term`.
    pub fn term() -> Ty {
        Ty::Foreign(Elem(0))
    }

    pub fn list(t: Ty) -> Ty {
        Ty::List(Arc::new(t))
    }

    /// `t?`; `t` itself where it is one already.
    pub fn opt(t: Ty) -> Ty {
        match t {
            t @ Ty::Opt(_) => t,
            t => Ty::Opt(Arc::new(t)),
        }
    }

    pub fn func(a: Ty, b: Ty) -> Ty {
        Ty::Fn(Arc::new(a), Arc::new(b))
    }

    /// `[term]->[term]`.
    pub fn pipe() -> Ty {
        Ty::func(Ty::list(Ty::term()), Ty::list(Ty::term()))
    }

    pub fn is_list(&self) -> bool {
        matches!(self, Ty::List(_))
    }

    pub fn is_opt(&self) -> bool {
        matches!(self, Ty::Opt(_))
    }

    /// Whether it is a value one element stands for: a foreign value, `X?`, or a variable.
    pub fn is_element(&self) -> bool {
        matches!(self, Ty::Foreign(_) | Ty::Opt(_) | Ty::Var(_))
    }

    /// The type of the elements of a list type.
    pub fn elem(&self) -> Option<&Ty> {
        match self {
            Ty::List(e) => Some(e),
            _ => None,
        }
    }

    /// `[A]->[B]`: a function of a list that gives a list.
    pub fn is_pipe(&self) -> bool {
        matches!(self, Ty::Fn(a, b) if a.is_list() && b.is_list())
    }

    /// Whether an argument of this type is written as an expression: `num`, evaluated once at
    /// the call, or a function of the input that gives a number (`a->num`, `[term]->num`).
    pub fn is_expr(&self) -> bool {
        match self {
            Ty::Num => true,
            Ty::Fn(a, b) => a.is_value() && **b == Ty::Num,
            _ => false,
        }
    }

    /// Whether an argument of this type is written as a step: a function that gives no number
    /// and no text.
    pub fn is_step(&self) -> bool {
        matches!(self, Ty::Fn(_, b) if !matches!(**b, Ty::Num | Ty::Text))
    }

    /// Whether a value of this type is one a step gives or takes: no function, `any` or
    /// nothing.
    pub(crate) fn is_value(&self) -> bool {
        matches!(self, Ty::List(_) | Ty::Foreign(_) | Ty::Opt(_) | Ty::Var(_))
    }

    /// Whether this is a function value's type: its parameters and its result values, the
    /// result maybe a function value itself.
    pub fn is_function(&self) -> bool {
        let value = |t: &Ty| !matches!(t, Ty::Any | Ty::Nothing | Ty::Returned(_));
        match self {
            Ty::Fn(a, b) => value(a) && (value(b) || matches!(&**b, Ty::Returned(f) if f.is_function())),
            _ => false,
        }
    }

    /// Whether an argument of this function type is written as a step or an expression on the
    /// implicit input: one parameter, of a type a step gives, and a result that is no function.
    pub fn reads_input(&self) -> bool {
        matches!(self, Ty::Fn(a, b) if a.is_value() && !matches!(**b, Ty::Fn(..) | Ty::Returned(_)))
    }

    /// The parameter types of a function type, in order, and its result: `A->B->C` takes `A`
    /// and `B`, `A->(B->C)` takes `A` and gives `B->C`.
    pub fn params_of(&self) -> (Vec<&Ty>, &Ty) {
        let (mut ps, mut t) = (Vec::new(), self);
        while let Ty::Fn(a, b) = t {
            ps.push(&**a);
            t = b;
        }
        match t {
            Ty::Returned(f) => (ps, f),
            t => (ps, t),
        }
    }

    /// The function type that takes `params` in order and gives `result`; `result` itself
    /// without parameters.
    pub fn function(params: &[Ty], result: Ty) -> Ty {
        let result = match result {
            f @ Ty::Fn(..) if !params.is_empty() => Ty::Returned(Arc::new(f)),
            r => r,
        };
        params.iter().rev().fold(result, |r, p| Ty::func(p.clone(), r))
    }

    /// Whether a value of this type can be given where `want` is wanted, converted as a junction
    /// converts (`flow::fits`).
    pub fn fits(&self, want: &Ty) -> bool {
        self == want || super::flow::fits(self, want)
    }

    /// The types of the positions of a tuple type.
    pub fn positions(&self) -> Option<&[Ty]> {
        match self {
            Ty::Tuple(ts) => Some(ts),
            _ => None,
        }
    }

    /// Whether it holds a type variable.
    pub fn has_vars(&self) -> bool {
        match self {
            Ty::Var(_) => true,
            Ty::List(t) | Ty::Opt(t) | Ty::Returned(t) => t.has_vars(),
            Ty::Fn(a, b) => a.has_vars() || b.has_vars(),
            Ty::Tuple(ts) => ts.iter().any(Ty::has_vars),
            _ => false,
        }
    }

    /// The largest variable it holds, plus 1; 0 without any.
    pub fn var_count(&self) -> u32 {
        match self {
            Ty::Var(k) => k.saturating_add(1),
            Ty::List(t) | Ty::Opt(t) | Ty::Returned(t) => t.var_count(),
            Ty::Fn(a, b) => a.var_count().max(b.var_count()),
            Ty::Tuple(ts) => ts.iter().map(Ty::var_count).max().unwrap_or(0),
            _ => 0,
        }
    }

    /// `f` on each variable, bottom up.
    pub fn map_vars(&self, f: &mut dyn FnMut(u32) -> Ty) -> Ty {
        if !self.has_vars() {
            return self.clone();
        }
        match self {
            Ty::Var(k) => f(*k),
            Ty::List(t) => Ty::list(t.map_vars(f)),
            Ty::Opt(t) => Ty::opt(t.map_vars(f)),
            Ty::Returned(t) => Ty::Returned(Arc::new(t.map_vars(f))),
            Ty::Fn(a, b) => Ty::func(a.map_vars(f), b.map_vars(f)),
            Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(|t| t.map_vars(f)).collect()),
            t => t.clone(),
        }
    }

    /// Reads `num`, `[term]->[term]`, `term->[term]->num`, `num->(num->num)`, `(num, [term])`,
    /// `term?`: a type a program writes, without type variables.
    pub fn parse(s: &str) -> Result<Ty, String> {
        Ty::parse_in(s, None)
    }

    /// `parse`, where `vars` is given the letters of the type variables of the declaration
    /// read, which a type may hold.
    pub(crate) fn parse_in(s: &str, vars: Option<&mut Vec<char>>) -> Result<Ty, String> {
        let cs: Vec<u8> = s.bytes().filter(|c| !c.is_ascii_whitespace()).collect();
        let mut r = TypeReader { cs: &cs, at: 0, s, vars };
        let (ty, _) = r.ty()?;
        match r.at == cs.len() {
            true => Ok(ty),
            false => Err(r.unknown(s)),
        }
    }

    /// The tuple type of `ts`.
    pub fn tuple(ts: Vec<Ty>) -> Result<Ty, String> {
        if let Some(t) = ts.iter().find(|t| matches!(t, Ty::Nothing | Ty::Returned(_))) {
            return Err(format!("a tuple holds values, not {t}"));
        }
        Ok(Ty::Tuple(ts.into()))
    }

    /// What an argument of this type is, for messages.
    pub(crate) fn what(&self) -> &'static str {
        match self {
            _ if self.is_expr() => "an expression",
            _ if self.is_pipe() => "a pipeline",
            Ty::Fn(..) => "a function",
            Ty::List(_) => "a list variable",
            Ty::Text => "a text",
            Ty::Any => "a value",
            Ty::Tuple(_) => "a tuple",
            _ => "an element",
        }
    }

    /// The type written with its variables named by `names`, which gives each new one the
    /// next letter.
    pub(crate) fn shown(&self, names: &mut Vec<u32>) -> String {
        let name = |k: u32, names: &mut Vec<u32>| {
            let i = names.iter().position(|n| *n == k).unwrap_or_else(|| {
                names.push(k);
                names.len() - 1
            });
            letter(i)
        };
        match self {
            Ty::Fn(a, b) if matches!(**a, Ty::Fn(..)) => {
                let a = a.shown(names);
                format!("({a})->{}", b.shown(names))
            }
            Ty::Fn(a, b) => {
                let a = a.shown(names);
                format!("{a}->{}", b.shown(names))
            }
            Ty::Returned(r) => format!("({})", r.shown(names)),
            Ty::Tuple(ts) => format!("({})", ts.iter().map(|t| t.shown(names)).collect::<Vec<_>>().join(", ")),
            Ty::Nothing => String::new(),
            Ty::Foreign(e) => e.name().to_string(),
            Ty::List(e) => format!("[{}]", e.shown(names)),
            Ty::Opt(e) if matches!(**e, Ty::Fn(..)) => format!("({})?", e.shown(names)),
            Ty::Opt(e) => format!("{}?", e.shown(names)),
            Ty::Var(k) => name(*k, names),
            t => Ty::WORDS.iter().find(|(_, w)| w == t).unwrap().0.to_string(),
        }
    }
}

/// The letter of the `i`-th type variable of a signature: `a`, `b`, ...
fn letter(i: usize) -> String {
    match u8::try_from(i).ok().filter(|i| *i < 26) {
        Some(i) => char::from(b'a' + i).to_string(),
        None => format!("t{i}"),
    }
}

/// The reader of a type written: names, `[X]`, `X?`, `(A)`, `(A, B, ...)` and `A->B`.
struct TypeReader<'s, 'v> {
    cs: &'s [u8],
    at: usize,
    s: &'s str,
    vars: Option<&'v mut Vec<char>>,
}

impl TypeReader<'_, '_> {
    fn unknown(&self, w: &str) -> String {
        let elems = super::host::ELEMENTS.join(" ");
        format!("unknown type {w}; known: num text any {elems}, [X], X? and A->B")
    }

    fn peek(&self) -> Option<char> {
        self.cs.get(self.at).map(|c| *c as char)
    }

    /// `A` or `A->B`, and whether it is a function in parentheses, which as a result is a
    /// function given whole.
    fn ty(&mut self) -> Result<(Ty, bool), String> {
        let (first, closed) = self.postfix()?;
        if self.cs.get(self.at..self.at + 2) != Some(b"->") {
            return Ok((first, closed));
        }
        self.at += 2;
        let result = match self.ty()? {
            (f, true) => Ty::Returned(Arc::new(f)),
            (r, false) => r,
        };
        Ok((Ty::func(first, result), false))
    }

    /// An atom and the `?` after it.
    fn postfix(&mut self) -> Result<(Ty, bool), String> {
        let (mut t, mut closed) = self.atom()?;
        while self.peek() == Some('?') {
            self.at += 1;
            if matches!(t, Ty::Opt(_)) {
                return Err(format!("{t}? is written {t}, in {}", self.s));
            }
            t = Ty::opt(t);
            closed = false;
        }
        Ok((t, closed))
    }

    fn atom(&mut self) -> Result<(Ty, bool), String> {
        match self.peek() {
            Some('(') => {
                self.at += 1;
                let mut ts = vec![self.ty()?.0];
                while self.peek() == Some(',') {
                    self.at += 1;
                    ts.push(self.ty()?.0);
                }
                if self.peek() != Some(')') {
                    return Err(self.unknown(self.s));
                }
                self.at += 1;
                match ts.len() {
                    1 => {
                        let t = ts.pop().unwrap();
                        let closed = matches!(t, Ty::Fn(..));
                        Ok((t, closed))
                    }
                    _ => Ok((Ty::tuple(ts)?, false)),
                }
            }
            Some('[') => {
                self.at += 1;
                let (e, _) = self.ty()?;
                if self.peek() != Some(']') {
                    return Err(self.unknown(self.s));
                }
                self.at += 1;
                Ok((Ty::list(e), false))
            }
            _ => {
                let cs = self.cs;
                let n = cs[self.at..].iter().take_while(|c| c.is_ascii_alphanumeric() || **c == b'_').count();
                let w = std::str::from_utf8(&cs[self.at..self.at + n]).unwrap_or_default();
                self.at += n;
                Ok((self.word(w)?, false))
            }
        }
    }

    fn word(&mut self, w: &str) -> Result<Ty, String> {
        if let Some((_, t)) = Ty::WORDS.iter().find(|(n, _)| *n == w) {
            return Ok(t.clone());
        }
        if let Some(e) = Elem::named(w) {
            return Ok(Ty::Foreign(e));
        }
        let mut cs = w.chars();
        if let (Some(c), None, Some(vars)) = (cs.next(), cs.next(), self.vars.as_mut())
            && c.is_ascii_lowercase()
        {
            let i = vars.iter().position(|v| *v == c).unwrap_or_else(|| {
                vars.push(c);
                vars.len() - 1
            });
            return Ok(Ty::Var(i as u32));
        }
        Err(self.unknown(if w.is_empty() { self.s } else { w }))
    }
}

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(&self.shown(&mut Vec::new()))
    }
}

/// How often a parameter is written: once, or one or more times (`TYPE...`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rep {
    One,
    Many,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Param {
    pub name: String,
    pub ty: Ty,
    pub rep: Rep,
}

impl Param {
    fn shown(&self, names: &mut Vec<u32>) -> String {
        let suffix = match self.rep {
            Rep::One => "",
            Rep::Many => "...",
        };
        format!("{}:{}{suffix}", self.name, self.ty.shown(names))
    }
}

impl fmt::Display for Param {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(&self.shown(&mut Vec::new()))
    }
}

/// How a function is called, from its input and result types (`docs/lang/pipeline.md`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// `[a] -> [b]`: on the whole list.
    List,
    /// `a -> b`: on an element.
    Each,
    /// `a -> b?`: on an element, none when no form is found.
    Alt,
    /// `a -> [b]`: on an element, a list.
    Join,
    /// `a -> num`: on one element.
    TermNum,
    /// `[a] -> num`: on the whole list.
    ListNum,
    /// `[a] -> a?`: on the whole list, the element picked or none.
    Pick,
    /// `text -> a`: a value read from a text.
    FromText,
    /// `a -> text`: a text of one element.
    TermText,
    /// `[a] -> (A, B, ...)` or `a -> (A, B, ...)`: a tuple.
    Tuple,
    /// An operator: no input, every operand written.
    Op,
    /// No input and no result (`print`, `assert`): run for what it does, the input passing on.
    Effect,
    /// No parameters and no input (`empty`, `clock`): a value.
    Value,
}

impl Kind {
    pub const ALL: [(Kind, &'static str); 13] = [
        (Kind::List, "on the whole list ([a] -> [b])"),
        (Kind::Each, "on an element (a -> b)"),
        (Kind::Alt, "alternatives, on an element, none when no form is found (a -> b?)"),
        (Kind::Join, "on an element, a list (a -> [b])"),
        (Kind::TermNum, "numbers of one element (a -> num)"),
        (Kind::ListNum, "numbers of the whole list ([a] -> num)"),
        (Kind::Pick, "one element of the list, or none ([a] -> a?)"),
        (Kind::FromText, "a value read from a text (text -> a)"),
        (Kind::TermText, "texts of one element (a -> text)"),
        (Kind::Tuple, "tuples ([a] -> (A, B, ...))"),
        (Kind::Op, "operators, written between their operands (! before its one)"),
        (Kind::Effect, "no result: run for what they do, the input passing on"),
        (Kind::Value, "values: no parameters and no input"),
    ];

    pub(crate) fn of(input: &Ty, result: &Ty) -> Option<Kind> {
        let one = |t: &Ty| matches!(t, Ty::Foreign(_) | Ty::Var(_));
        Some(match (input, result) {
            (Ty::List(_), Ty::List(_)) => Kind::List,
            (Ty::Text, r) if one(r) || r.is_list() => Kind::FromText,
            (i, r) if one(i) && one(r) => Kind::Each,
            (i, Ty::Opt(_)) if one(i) => Kind::Alt,
            (i, Ty::List(_)) if one(i) => Kind::Join,
            (i, Ty::Num) if one(i) || i.is_opt() => Kind::TermNum,
            (Ty::List(_), Ty::Num) => Kind::ListNum,
            (Ty::List(_), Ty::Opt(_)) => Kind::Pick,
            (i, Ty::Text) if one(i) || i.is_opt() => Kind::TermText,
            (i, Ty::Tuple(_)) if one(i) || i.is_list() => Kind::Tuple,
            _ => return None,
        })
    }
}

/// The signature of a built-in function.
#[derive(Clone, Debug, PartialEq)]
pub struct Sig {
    pub name: String,
    /// The module that declares or defines it.
    pub module: String,
    /// The parameters written in a call.
    pub params: Vec<Param>,
    /// The last parameter, which a call may leave out to take the step's input; `None` for an
    /// operator and a function without a result.
    pub input: Option<Param>,
    /// `Ty::Nothing` for a function declared without one.
    pub result: Ty,
    /// `@timed`: a call past the time limit is skipped, giving its input.
    pub timed: bool,
    /// `@eq`: each type variable stands for a type whose values compare (no function values).
    pub eq: bool,
    /// The comment line before the declaration.
    pub doc: String,
}

impl Sig {
    /// Whether a call written for `self` fits `o`: the same parameter and input types and
    /// result, the names aside.
    pub fn same_shape(&self, o: &Sig) -> bool {
        let shape = |p: &Param| (p.ty.clone(), p.rep);
        self.params.iter().map(shape).eq(o.params.iter().map(shape)) && self.input.as_ref().map(shape) == o.input.as_ref().map(shape) && self.result == o.result
    }

    /// How many type variables it holds.
    pub fn vars(&self) -> u32 {
        self.params.iter().chain(&self.input).map(|p| p.ty.var_count()).chain([self.result.var_count()]).max().unwrap_or(0)
    }

    pub fn kind(&self) -> Kind {
        match &self.input {
            Some(i) => Kind::of(&i.ty, &self.result).unwrap_or(Kind::Each),
            None if self.result == Ty::Nothing => Kind::Effect,
            None if self.params.is_empty() => Kind::Value,
            None => Kind::Op,
        }
    }

    /// Whether it is an operator, written infix (`a + b`) or prefix (`!a`), not by name.
    pub fn is_op(&self) -> bool {
        self.input.is_none() && self.result != Ty::Nothing && !self.params.is_empty()
    }

    /// Whether it gives no value, so a step of it passes its input on.
    pub fn gives_nothing(&self) -> bool {
        self.result == Ty::Nothing
    }

    /// Whether it gives a number, so belongs in expressions, not steps.
    pub fn is_number(&self) -> bool {
        self.result == Ty::Num
    }

    /// Whether it gives a text, so ends a top-level statement or is the input of `parse`.
    pub fn is_text(&self) -> bool {
        self.result == Ty::Text
    }

    /// Whether its input is a text (`parse`): a call with the text written is a value.
    pub fn from_text(&self) -> bool {
        self.input.as_ref().is_some_and(|i| i.ty == Ty::Text)
    }

    /// The parameter an argument at position `i` of a call is for: the last one for the
    /// arguments of a `TYPE...` parameter.
    pub fn param(&self, i: usize) -> &Param {
        self.params.get(i).unwrap_or_else(|| self.params.last().unwrap())
    }

    /// Whether a call must write an argument.
    pub fn required(&self) -> bool {
        !self.params.is_empty()
    }

    /// How many arguments a call takes, the input among them: `3 arguments; | gives the last`.
    pub fn arity(&self) -> String {
        let input = usize::from(self.input.is_some());
        let least = self.params.len() + input;
        let n = match self.params.iter().any(|p| p.rep == Rep::Many) {
            true => format!("{least} or more arguments"),
            false if least == 1 => "1 argument".into(),
            false => format!("{least} arguments"),
        };
        match &self.input {
            Some(i) if i.ty.is_value() => format!("{n}; | gives the last"),
            _ => n,
        }
    }

    /// `MODULE.NAME`.
    pub fn full(&self) -> String {
        super::names::full(&self.module, &self.name)
    }

    /// The declaration as its source writes it.
    pub fn decl(&self) -> String {
        self.decl_as(&self.name)
    }

    /// The declaration with the full name.
    pub fn decl_full(&self) -> String {
        self.decl_as(&self.full())
    }

    /// `(MODULE.NAME PARAM:TYPE ...) RESULT`.
    pub fn full_written(&self) -> String {
        self.written(&self.full())
    }

    fn decl_as(&self, name: &str) -> String {
        let attrs = [(self.eq, "@eq "), (self.timed, "@timed ")];
        let attrs: String = attrs.iter().filter(|(on, _)| *on).map(|(_, a)| *a).collect();
        format!("(extern {attrs}{})", self.written(name))
    }

    /// `(NAME PARAM:TYPE ... INPUT:TYPE) RESULT` with the name `name`, the type variables
    /// named by first appearance.
    fn written(&self, name: &str) -> String {
        let names = &mut Vec::new();
        let mut s = format!("({name}");
        for p in self.params.iter().chain(&self.input) {
            s += &format!(" {}", p.shown(names));
        }
        match self.result {
            Ty::Nothing => s + ")",
            ref r => format!("{s}) {}", r.shown(names)),
        }
    }
}

/// `(NAME PARAM:TYPE ... INPUT:TYPE) RESULT`, the name as the parse under way writes it.
impl fmt::Display for Sig {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let name = if self.module.is_empty() { self.name.clone() } else { super::names::shown(&self.module, &self.name) };
        f.write_str(&self.written(&name))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn types() {
        for (s, shown) in [
            ("num", "num"),
            ("term?", "term?"),
            ("[term]->[term]", "[term]->[term]"),
            ("term->num", "term->num"),
            ("term->[term]->num", "term->[term]->num"),
            ("([term]->[term])->num", "([term]->[term])->num"),
            ("term->term?", "term->term?"),
            ("[term]->[term]->[term]", "[term]->[term]->[term]"),
            ("(num,[term])", "(num, [term])"),
            ("(num, ([term], text), term->num)", "(num, ([term], text), term->num)"),
            ("(term->num)->num", "(term->num)->num"),
            ("num->(([term]->[term])->[term])", "num->(([term]->[term])->[term])"),
            ("[term]->([term]->[term])", "[term]->([term]->[term])"),
            ("num->(num->num)->num", "num->(num->num)->num"),
            ("[[term]]", "[[term]]"),
            ("[num]", "[num]"),
            ("[(num, text)]", "[(num, text)]"),
            ("(num, term)", "(num, term)"),
            ("term?->num", "term?->num"),
            ("[term?]", "[term?]"),
            ("(term->num)?", "(term->num)?"),
        ] {
            let t = Ty::parse(s).unwrap();
            assert_eq!(t.to_string(), shown, "{s}");
            assert_eq!(Ty::parse(shown).unwrap(), t, "{s}");
        }
        let curried = Ty::parse("term->[term]->num").unwrap();
        assert_eq!(curried, Ty::func(Ty::term(), Ty::func(Ty::list(Ty::term()), Ty::Num)));
        let returned = Ty::parse("num->(num->num)").unwrap();
        assert_ne!(returned, Ty::parse("num->num->num").unwrap());
        assert_eq!(returned.params_of(), (vec![&Ty::Num], &Ty::parse("num->num").unwrap()));
        assert_eq!(Ty::function(&[Ty::Num], Ty::parse("num->num").unwrap()), returned);
        assert!(Ty::parse("[term]->[term]").unwrap().is_pipe() && Ty::parse("pipe").is_err() && Ty::parse("term->num").unwrap().is_expr() && !Ty::parse("term->term").unwrap().is_expr());
        for (bad, msg) in [("int", "unknown type int"), ("group", "unknown type group"), ("a", "unknown type a; known: num text any term, [X], X? and A->B"), ("term->", "unknown type term->"), ("->num", "unknown type ->num"), ("term??", "term?? is written term?"), ("(num, [term]", "unknown type (num, [term]"), ("(num, int)", "unknown type int")] {
            let e = Ty::parse(bad).unwrap_err();
            assert!(e.contains(msg), "{bad}: {e}");
        }
        let mut vars = Vec::new();
        let t = Ty::parse_in("(b->num)->[a]->[b]", Some(&mut vars)).unwrap();
        assert_eq!((t.to_string(), vars), ("(a->num)->[b]->[a]".to_string(), vec!['b', 'a']));
    }
}
