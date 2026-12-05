//! The tokens of Tenon and the helpers that read source text by them: string
//! literals, comments and parentheses.

use super::vars::INF;

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Tok {
    Open,
    Close,
    /// `[` and `]`, only in a list type `[X]`.
    OpenList,
    CloseList,
    Bar,
    Or,
    And,
    Not,
    Cmp(&'static str),
    Arith(char),
    Num(u64),
    Name(String),
    /// Names joined by `::`, a Rust path, which only a registered source writes.
    Path(String),
    /// A string literal, its escapes read.
    Str(String),
    Assign,
    At,
    Colon,
    Arrow,
    Comma,
    /// `?` after a type, `X?`.
    Question,
    /// `...` after the type of a parameter written one or more times.
    Ellipsis,
}

/// The symbols a call is written with infix (`a + b`) or, `!`, before its one operand, each with
/// its precedence: a call of a lower one is in parentheses where it is an operand of a higher.
const OPERATORS: [(&str, u8); 13] = [("||", 1), ("&&", 2), ("!", 3), ("<", 4), ("<=", 4), (">", 4), (">=", 4), ("==", 4), ("!=", 4), ("+", 5), ("-", 5), ("*", 6), ("/", 6)];

/// Whether `name` is one of the symbols a call is written with infix or prefix, not by name.
pub fn is_operator(name: &str) -> bool {
    OPERATORS.iter().any(|(o, _)| *o == name)
}

/// The precedence of the operator `name`; a call of it is written in parentheses where a higher
/// one takes it as an operand.
pub(crate) fn precedence(name: &str) -> Option<u8> {
    OPERATORS.iter().find(|(o, _)| *o == name).map(|(_, p)| *p)
}

pub(crate) fn name_start(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_'
}

pub(crate) fn name_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

pub(crate) fn lex(s: &str) -> Result<Vec<Tok>, String> {
    let cs = s.as_bytes();
    let mut out = Vec::with_capacity(cs.len() / 4 + 4);
    let mut i = 0;
    while i < cs.len() {
        let c = cs[i];
        let next = cs.get(i + 1).copied();
        let two = |a: u8| next == Some(a);
        let (tok, len) = match c {
            b'#' => {
                while i < cs.len() && cs[i] != b'\n' {
                    i += 1;
                }
                continue;
            }
            c if c.is_ascii_whitespace() => {
                i += 1;
                continue;
            }
            c if c >= 0x80 && s[i..].chars().next().is_some_and(char::is_whitespace) => {
                i += s[i..].chars().next().unwrap().len_utf8();
                continue;
            }
            b'"' => {
                let (text, len) = string_at(&s[i..])?;
                (Tok::Str(text), len)
            }
            b'(' => (Tok::Open, 1),
            b')' => (Tok::Close, 1),
            b'[' => (Tok::OpenList, 1),
            b']' => (Tok::CloseList, 1),
            b'|' if two(b'|') => (Tok::Or, 2),
            b'|' => (Tok::Bar, 1),
            b'&' if two(b'&') => (Tok::And, 2),
            b'!' if two(b'=') => (Tok::Cmp("!="), 2),
            b'!' => (Tok::Not, 1),
            b'<' if two(b'=') => (Tok::Cmp("<="), 2),
            b'<' => (Tok::Cmp("<"), 1),
            b'>' if two(b'=') => (Tok::Cmp(">="), 2),
            b'>' => (Tok::Cmp(">"), 1),
            b'=' if two(b'=') => (Tok::Cmp("=="), 2),
            b'=' => (Tok::Assign, 1),
            b'@' => (Tok::At, 1),
            b':' => (Tok::Colon, 1),
            b',' => (Tok::Comma, 1),
            b'?' => (Tok::Question, 1),
            b'.' if two(b'.') && cs.get(i + 2) == Some(&b'.') => (Tok::Ellipsis, 3),
            b'-' if two(b'>') => (Tok::Arrow, 2),
            b'+' | b'-' | b'*' | b'/' => (Tok::Arith(c as char), 1),
            c if c.is_ascii_digit() => {
                let len = cs[i..].iter().take_while(|c| c.is_ascii_digit()).count();
                let n = &s[i..i + len];
                let v = n.parse().ok().filter(|v| *v != INF).ok_or_else(|| format!("number too large: {n}"))?;
                (Tok::Num(v), len)
            }
            c if name_start(c as char) => {
                let len = name_len(&s[i..])?;
                match path_len(&s[i..], len) {
                    p if p > len => (Tok::Path(s[i..i + p].to_string()), p),
                    _ => (Tok::Name(s[i..i + len].to_string()), len),
                }
            }
            _ if s.contains("(extern") => return Err(NO_EXTERN.into()),
            _ => return Err(format!("unexpected character {:?} in pipeline", s[i..].chars().next().unwrap())),
        };
        out.push(tok);
        i += len;
    }
    Ok(out)
}

/// The length of the Rust path at the start of `s`, a name of length `name` followed by
/// `::NAME ...`; `name` where none follows.
fn path_len(s: &str, name: usize) -> usize {
    let cs = s.as_bytes();
    let mut at = name;
    if cs[..name].contains(&b'.') {
        return name;
    }
    while cs[at..].starts_with(b"::") && cs.get(at + 2).is_some_and(|c| name_start(*c as char)) {
        at += 2 + cs[at + 2..].iter().take_while(|c| name_char(**c as char)).count();
    }
    at
}

/// The length of the name at the start of `s`: a part, or `MODULE.NAME`, two parts joined by
/// a `.`.
fn name_len(s: &str) -> Result<usize, String> {
    let cs = s.as_bytes();
    let part = |at: usize| cs[at..].iter().take_while(|c| name_char(**c as char)).count();
    let first = part(0);
    if cs.get(first) != Some(&b'.') || !cs.get(first + 1).is_some_and(|c| name_char(*c as char)) {
        return Ok(first);
    }
    let len = first + 1 + part(first + 1);
    if !name_start(cs[first + 1] as char) {
        return Err(format!("a name part starts with a letter or _: {}", &s[..len]));
    }
    if cs.get(len) == Some(&b'.') && cs.get(len + 1).is_some_and(|c| name_char(*c as char)) {
        return Err("a name has one '.' at most: MODULE.NAME".into());
    }
    Ok(len)
}

/// The string literal at the start of `s`, a `"`, and the bytes it takes: `\"` and `\\` are
/// the only escapes, and it ends on its line.
fn string_at(s: &str) -> Result<(String, usize), String> {
    let mut text = String::new();
    let mut cs = s.char_indices().skip(1);
    loop {
        match cs.next() {
            None | Some((_, '\n')) => return Err(format!("unclosed string: {}", s.lines().next().unwrap_or(s))),
            Some((k, '"')) => return Ok((text, k + 1)),
            Some((_, '\\')) => match cs.next() {
                Some((_, c @ ('"' | '\\'))) => text.push(c),
                c => return Err(format!("unknown escape \\{} in a string: only \\\" and \\\\ are read", c.map_or(String::new(), |(_, c)| c.to_string()))),
            },
            Some((_, c)) => text.push(c),
        }
    }
}

/// `s` written as a string literal that `string_at` reads back.
pub fn quoted(s: &str) -> String {
    format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\""))
}

/// `s` up to a `#` that starts a comment, outside string literals.
pub fn code_part(s: &str) -> &str {
    let (mut in_str, mut esc) = (false, false);
    for (i, c) in s.bytes().enumerate() {
        match c {
            _ if esc => esc = false,
            b'\\' if in_str => esc = true,
            b'"' => in_str = !in_str,
            b'#' if !in_str => return &s[..i],
            _ => {}
        }
    }
    s
}

/// The parentheses opened less those closed in `s`, outside string literals.
pub fn depth_of(s: &str) -> i32 {
    let (mut d, mut in_str, mut esc) = (0, false, false);
    for c in s.bytes() {
        match c {
            _ if esc => esc = false,
            b'\\' if in_str => esc = true,
            b'"' => in_str = !in_str,
            b'(' if !in_str => d += 1,
            b')' if !in_str => d -= 1,
            _ => {}
        }
    }
    d
}

pub(crate) const NO_EXTERN: &str = "extern declarations are only read from the sources the language and the host register";

pub(crate) const NO_FOREIGN: &str = "foreign types are only declared by the sources the language and the host register";

pub(crate) const NO_RUST: &str = "Rust paths are only declared by the sources the language and the host register";

pub(crate) fn show_tok(t: Option<&Tok>) -> String {
    match t {
        None => "the end".into(),
        Some(t) => match t {
            Tok::Open => "(".into(),
            Tok::Close => ")".into(),
            Tok::OpenList => "[".into(),
            Tok::CloseList => "]".into(),
            Tok::Bar => "|".into(),
            Tok::Or => "||".into(),
            Tok::And => "&&".into(),
            Tok::Not => "!".into(),
            Tok::Cmp(c) => c.to_string(),
            Tok::Arith(c) => c.to_string(),
            Tok::Num(n) => n.to_string(),
            Tok::Name(n) | Tok::Path(n) => n.clone(),
            Tok::Str(t) => quoted(t),
            Tok::Assign => "=".into(),
            Tok::At => "@".into(),
            Tok::Colon => ":".into(),
            Tok::Arrow => "->".into(),
            Tok::Comma => ",".into(),
            Tok::Question => "?".into(),
            Tok::Ellipsis => "...".into(),
        },
    }
}
