//! The types of the pipeline language and the signatures of functions: `Ty`, `Param`, `Sig`
//! and the calling kinds `Kind`.

use std::fmt;

/// The type of the elements of a group: a foreign type a library registers for them
/// (`host::ELEMENTS`), written by its name.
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
    /// One element.
    Term(Elem),
    /// One element or none, only as a result.
    MaybeTerm(Elem),
    /// A group of elements of one type.
    Group(Elem),
    /// A string literal `"..."`.
    Text,
    /// A value only formatted (`print`): a number, a text, a group, a tuple or a function.
    Any,
    /// `A->B`; `A->B->C` takes `A` and `B` and gives `C`.
    Fn(Box<Ty>, Box<Ty>),
    /// The result of a function type that is itself a function, `B->C` in `A->(B->C)`: the
    /// function takes `A` alone and gives that function value. Only as the result of `Fn`.
    Returned(Box<Ty>),
    /// `(A, B, ...)`: a tuple of two or more values, each position of its own type.
    Tuple(Box<[Ty]>),
    /// The result of a function declared without one (`print`, `assert`): a step that gives it
    /// passes its input on.
    Nothing,
}

impl Ty {
    /// The types of the host's element type, which every element, group and signature has
    /// while no second library registers one.
    pub const TERM: Ty = Ty::Term(Elem(0));
    pub const MAYBE_TERM: Ty = Ty::MaybeTerm(Elem(0));
    pub const GROUP: Ty = Ty::Group(Elem(0));

    const WORDS: [(&'static str, Ty); 3] = [("num", Ty::Num), ("text", Ty::Text), ("any", Ty::Any)];

    /// The type a word names: one of `WORDS`, `group`, an element type, or one with `?` after it.
    fn word(w: &str) -> Option<Ty> {
        if let Some((_, t)) = Ty::WORDS.iter().find(|(n, _)| *n == w) {
            return Some(t.clone());
        }
        if w == "group" {
            return Some(Ty::GROUP);
        }
        match w.strip_suffix('?') {
            Some(e) => Elem::named(e).map(Ty::MaybeTerm),
            None => Elem::named(w).map(Ty::Term),
        }
    }

    pub fn pipe() -> Ty {
        Ty::Fn(Box::new(Ty::GROUP), Box::new(Ty::GROUP))
    }

    pub fn is_pipe(&self) -> bool {
        matches!(self, Ty::Fn(a, b) if matches!((&**a, &**b), (Ty::Group(x), Ty::Group(y)) if x == y))
    }

    /// Whether an argument of this type is written as an expression: `num`, evaluated once at
    /// the call, or `term->num` and `group->num`, evaluated on the input they are given.
    pub fn is_expr(&self) -> bool {
        match self {
            Ty::Num => true,
            Ty::Fn(a, b) => matches!(**a, Ty::Term(_) | Ty::Group(_)) && **b == Ty::Num,
            _ => false,
        }
    }

    /// Whether an argument of this type is written as a step: a function that gives
    /// candidates (`pipe`, `term->term`, `term->group`, ...), not a number or a text.
    pub fn is_step(&self) -> bool {
        matches!(self, Ty::Fn(_, b) if !matches!(**b, Ty::Num | Ty::Text))
    }

    /// Whether this is a function value's type: its parameters numbers, terms, groups, texts,
    /// tuples or functions, its result a number, a term, term?, a group, a text or a tuple.
    pub fn is_function(&self) -> bool {
        let value = |t: &Ty| matches!(t, Ty::Num | Ty::Term(_) | Ty::Group(_) | Ty::Text | Ty::Tuple(_)) || t.is_function();
        match self {
            Ty::Fn(a, b) => value(a) && (matches!(&**b, Ty::MaybeTerm(_)) || value(b) || matches!(&**b, Ty::Returned(f) if f.is_function())),
            _ => false,
        }
    }

    /// Whether an argument of this function type is written as a step or an expression on the
    /// implicit input: one parameter, a term or a group, and a result that is no function.
    pub fn reads_input(&self) -> bool {
        matches!(self, Ty::Fn(a, b) if matches!(**a, Ty::Term(_) | Ty::Group(_)) && !matches!(**b, Ty::Fn(..) | Ty::Returned(_)))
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
            f @ Ty::Fn(..) if !params.is_empty() => Ty::Returned(Box::new(f)),
            r => r,
        };
        params.iter().rev().fold(result, |r, p| Ty::Fn(Box::new(if let Ty::MaybeTerm(e) = p { Ty::Term(*e) } else { p.clone() }), Box::new(r)))
    }

    /// Whether a value of this type can be given where `want` is wanted, converted as a joint
    /// converts: a function over terms giving candidates runs on each candidate of a group, a
    /// `group->num` one on the one candidate it is given, and a function giving a number, where
    /// a number is wanted, on the input of the step.
    pub fn fits(&self, want: &Ty) -> bool {
        if self == want {
            return true;
        }
        match (self, want) {
            (Ty::Fn(a, b), Ty::Fn(c, d)) if [a, b, c, d].iter().filter_map(|t| t.elem()).collect::<Vec<_>>().windows(2).all(|e| e[0] == e[1]) => matches!(
                (&**a, &**b, &**c, &**d),
                (Ty::Term(_), Ty::Term(_) | Ty::MaybeTerm(_) | Ty::Group(_), Ty::Group(_), Ty::Group(_)) | (Ty::Group(_), Ty::Num, Ty::Term(_), Ty::Num) | (Ty::Term(_), Ty::Term(_), Ty::Term(_), Ty::MaybeTerm(_))
            ),
            (Ty::Fn(_, b), Ty::Num) => **b == Ty::Num,
            _ => false,
        }
    }

    /// The element type of an element, an element or none, or a group.
    pub fn elem(&self) -> Option<Elem> {
        match self {
            Ty::Term(e) | Ty::MaybeTerm(e) | Ty::Group(e) => Some(*e),
            _ => None,
        }
    }

    /// The types of the positions of a tuple type.
    pub fn positions(&self) -> Option<&[Ty]> {
        match self {
            Ty::Tuple(ts) => Some(ts),
            _ => None,
        }
    }

    /// Reads `num`, `pipe`, `term->num`, `term->group->num`, `num->(num->num)`, `(num, group)`, ...
    pub fn parse(s: &str) -> Result<Ty, String> {
        if s.contains('(') {
            let cs: Vec<char> = s.chars().filter(|c| !c.is_whitespace()).collect();
            let mut at = 0;
            let (ty, _) = Ty::parse_at(&cs, &mut at, s)?;
            return match at == cs.len() {
                true => Ok(ty),
                false => Err(format!("unknown type {s}")),
            };
        }
        let elems: Vec<String> = super::host::ELEMENTS.iter().map(|e| format!("{e} {e}?")).collect();
        let unknown = |w: &str| format!("unknown type {w}; known: num {} group text any, and A->B", elems.join(" "));
        let mut parts: Vec<&str> = s.split("->").collect();
        let atom = Ty::word;
        let mut ty = atom(parts.pop().unwrap()).ok_or_else(|| unknown(s))?;
        while let Some(w) = parts.pop() {
            let a = atom(w).ok_or_else(|| unknown(if w.is_empty() { s } else { w }))?;
            if let Ty::MaybeTerm(e) = a {
                return Err(format!("{}? is only a result, in {s}", e.name()));
            }
            ty = Ty::Fn(Box::new(a), Box::new(ty));
        }
        Ok(ty)
    }

    /// The type at `at` of `cs` (`s` without spaces): `A`, `A->B`, `(A)` or `(A, B, ...)`, and
    /// whether it is a function in parentheses, which as a result is a function given whole.
    fn parse_at(cs: &[char], at: &mut usize, s: &str) -> Result<(Ty, bool), String> {
        let mut closed = false;
        let first = match cs.get(*at) {
            Some('(') => {
                *at += 1;
                let mut ts = vec![Ty::parse_at(cs, at, s)?.0];
                while cs.get(*at) == Some(&',') {
                    *at += 1;
                    ts.push(Ty::parse_at(cs, at, s)?.0);
                }
                if cs.get(*at) != Some(&')') {
                    return Err(format!("unknown type {s}"));
                }
                *at += 1;
                match ts.len() {
                    1 => {
                        let t = ts.pop().unwrap();
                        closed = matches!(t, Ty::Fn(..));
                        t
                    }
                    _ => Ty::tuple(ts)?,
                }
            }
            _ => {
                let w: String = cs[*at..].iter().take_while(|c| c.is_ascii_alphanumeric() || **c == '_' || **c == '?').collect();
                *at += w.len();
                Ty::parse(&w)?
            }
        };
        if cs.get(*at..*at + 2) != Some(&['-', '>']) {
            return Ok((first, closed));
        }
        *at += 2;
        if let Ty::MaybeTerm(e) = first {
            return Err(format!("{}? is only a result, in {s}", e.name()));
        }
        let result = match Ty::parse_at(cs, at, s)? {
            (f, true) => Ty::Returned(Box::new(f)),
            (r, false) => r,
        };
        Ok((Ty::Fn(Box::new(first), Box::new(result)), false))
    }

    /// The tuple type of `ts`: positions hold numbers, groups, texts, functions or tuples.
    pub fn tuple(ts: Vec<Ty>) -> Result<Ty, String> {
        if let Some(t) = ts.iter().find(|t| !(matches!(t, Ty::Num | Ty::Group(_) | Ty::Text | Ty::Tuple(_)) || t.is_function())) {
            return Err(format!("a tuple holds numbers, groups, texts, functions and tuples, not {t}"));
        }
        Ok(Ty::Tuple(ts.into()))
    }

    /// What an argument of this type is, for messages.
    pub(crate) fn what(&self) -> &'static str {
        match self {
            _ if self.is_expr() => "an expression",
            _ if self.is_pipe() => "a pipeline",
            Ty::Fn(..) => "a function",
            Ty::Group(_) => "a group variable",
            Ty::Text => "a text",
            Ty::Any => "a value",
            Ty::Tuple(_) => "a tuple",
            _ => "a term",
        }
    }
}

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Ty::Fn(a, b) if matches!(**a, Ty::Fn(..)) => write!(f, "({a})->{b}"),
            Ty::Fn(a, b) => write!(f, "{a}->{b}"),
            Ty::Returned(r) => write!(f, "({r})"),
            Ty::Tuple(ts) => write!(f, "({})", ts.iter().map(Ty::to_string).collect::<Vec<_>>().join(", ")),
            Ty::Nothing => Ok(()),
            Ty::Term(e) => f.write_str(e.name()),
            Ty::Group(_) => f.write_str("group"),
            Ty::MaybeTerm(e) => write!(f, "{}?", e.name()),
            t => write!(f, "{}", Ty::WORDS.iter().find(|(_, w)| w == t).unwrap().0),
        }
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

impl fmt::Display for Param {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let suffix = match self.rep {
            Rep::One => "",
            Rep::Many => "...",
        };
        write!(f, "{}:{}{suffix}", self.name, self.ty)
    }
}

/// How a function is called, from its input and result types (`docs/lang/pipeline.md`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// `group -> group`: on the whole list.
    Group,
    /// `term -> term`: on each candidate, an unchanged result keeping it.
    Each,
    /// `term -> term?`: on each candidate, no result dropping it.
    Alt,
    /// `term -> group`: on each candidate, the results joined.
    Join,
    /// `term -> num`: on one candidate, 0 for none.
    TermNum,
    /// `group -> num`: on the whole list, 0 without candidates.
    GroupNum,
    /// `group -> term?`: on the whole list, the candidate picked or none replacing it.
    Pick,
    /// `text -> group`: the candidates read from a text.
    FromText,
    /// `term -> text`: a text of one candidate.
    TermText,
    /// `group -> (A, B, ...)` or `term -> (A, B, ...)`: a tuple.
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
        (Kind::Group, "on the whole group (group -> group)"),
        (Kind::Each, "on each element (term -> term)"),
        (Kind::Alt, "alternatives, on each element, none when no form is found (term -> term?)"),
        (Kind::Join, "on each element, the result groups joined (term -> group)"),
        (Kind::TermNum, "numbers of one term (term -> num)"),
        (Kind::GroupNum, "numbers of the whole group (group -> num)"),
        (Kind::Pick, "one element of the group, or none (group -> term?)"),
        (Kind::FromText, "a group read from a text (text -> group)"),
        (Kind::TermText, "texts of one term (term -> text)"),
        (Kind::Tuple, "tuples (group -> (A, B, ...))"),
        (Kind::Op, "operators, written between their operands (! before its one)"),
        (Kind::Effect, "no result: run for what they do, the input passing on"),
        (Kind::Value, "values: no parameters and no input"),
    ];

    pub(crate) fn of(input: &Ty, result: &Ty) -> Option<Kind> {
        if input.elem().zip(result.elem()).is_some_and(|(a, b)| a != b) {
            return None;
        }
        Some(match (input, result) {
            (Ty::Group(_), Ty::Group(_)) => Kind::Group,
            (Ty::Term(_), Ty::Term(_)) => Kind::Each,
            (Ty::Term(_), Ty::MaybeTerm(_)) => Kind::Alt,
            (Ty::Term(_), Ty::Group(_)) => Kind::Join,
            (Ty::Term(_) | Ty::MaybeTerm(_), Ty::Num) => Kind::TermNum,
            (Ty::Group(_), Ty::Num) => Kind::GroupNum,
            (Ty::Group(_), Ty::MaybeTerm(_)) => Kind::Pick,
            (Ty::Text, Ty::Group(_)) => Kind::FromText,
            (Ty::Term(_) | Ty::MaybeTerm(_), Ty::Text) => Kind::TermText,
            (Ty::Term(_) | Ty::Group(_), Ty::Tuple(_)) => Kind::Tuple,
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
    /// `Ty::Nothing` for a function declared without a result.
    pub result: Ty,
    /// `@timed`: a call past the time limit is skipped, giving its input.
    pub timed: bool,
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

    pub fn kind(&self) -> Kind {
        match &self.input {
            Some(i) => Kind::of(&i.ty, &self.result).unwrap(),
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
            Some(i) if matches!(i.ty, Ty::Term(_) | Ty::MaybeTerm(_) | Ty::Group(_)) => format!("{n}; | gives the last"),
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
        let attrs = if self.timed { "@timed " } else { "" };
        format!("(extern {attrs}{})", self.written(name))
    }

    /// `(NAME PARAM:TYPE ... INPUT:TYPE) RESULT` with the name `name`.
    fn written(&self, name: &str) -> String {
        let mut s = format!("({name}");
        for p in self.params.iter().chain(&self.input) {
            s += &format!(" {p}");
        }
        match self.result {
            Ty::Nothing => s + ")",
            ref r => format!("{s}) {r}"),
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
            ("group->group", "group->group"),
            ("term->num", "term->num"),
            ("term->group->num", "term->group->num"),
            ("(group->group)->num", "(group->group)->num"),
            ("term->term?", "term->term?"),
            ("group->group->group", "group->group->group"),
            ("(num,group)", "(num, group)"),
            ("(num, (group, text), term->num)", "(num, (group, text), term->num)"),
            ("(term->num)->num", "(term->num)->num"),
            ("num->((group->group)->group)", "num->((group->group)->group)"),
            ("group->(group->group)", "group->(group->group)"),
            ("num->(num->num)->num", "num->(num->num)->num"),
        ] {
            let t = Ty::parse(s).unwrap();
            assert_eq!(t.to_string(), shown, "{s}");
            assert_eq!(Ty::parse(shown).unwrap(), t, "{s}");
        }
        let curried = Ty::parse("term->group->num").unwrap();
        assert_eq!(curried, Ty::Fn(Box::new(Ty::TERM), Box::new(Ty::Fn(Box::new(Ty::GROUP), Box::new(Ty::Num)))));
        assert_eq!(Ty::Fn(Box::new(Ty::parse("term->num").unwrap()), Box::new(Ty::Num)).to_string(), "(term->num)->num");
        let returned = Ty::parse("num->(num->num)").unwrap();
        assert_ne!(returned, Ty::parse("num->num->num").unwrap());
        assert_eq!(returned.params_of(), (vec![&Ty::Num], &Ty::parse("num->num").unwrap()));
        assert_eq!(Ty::function(&[Ty::Num], Ty::parse("num->num").unwrap()), returned);
        assert!(Ty::parse("group->group").unwrap().is_pipe() && Ty::parse("pipe").is_err() && Ty::parse("term->num").unwrap().is_expr() && !Ty::parse("term->term").unwrap().is_expr());
        for (bad, msg) in [("int", "unknown type int"), ("term->", "unknown type term->"), ("->num", "unknown type ->num"), ("term?->num", "term? is only a result"), ("(num, term)", "a tuple holds"), ("(num, group", "unknown type (num, group"), ("(num, int)", "unknown type int")] {
            let e = Ty::parse(bad).unwrap_err();
            assert!(e.contains(msg), "{bad}: {e}");
        }
    }
}
