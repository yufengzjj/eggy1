//! The tokens of Tenon and the helpers that read source text by them: string
//! literals, comments and parentheses.

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum Tok<'s> {
    Open,
    Close,
    /// `[` and `]`, only in a list type `[X]`.
    OpenList,
    CloseList,
    /// `|>`, which separates the steps of a pipeline.
    Pipe,
    Num(Number<'s>),
    Name(&'s str),
    /// Names joined by `::`, a Rust path, which only a registered source writes.
    Path(&'s str),
    /// A string literal as written, its quotes included (`string_text` reads its escapes).
    Str(&'s str),
    /// A run of symbol characters that is none of the reserved ones: an operator's name, with
    /// its module where written `M.SYM`.
    Sym(&'s str, Spacing),
    Assign,
    At,
    Colon,
    Arrow,
    Comma,
    Dot,
    /// `...` after the type of a parameter written one or more times.
    Ellipsis,
}

/// A number as written: decimal digits, or hex ones after `0x`, an integer, or decimal digits,
/// `.`, decimal digits and maybe an exponent `e`/`E`, a sign and decimal digits, a float; then
/// maybe a suffix, a name that `_` may set apart; its value where it is an integer without a
/// suffix.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Number<'s> {
    pub(crate) written: &'s str,
}

/// Whether a number is written as an integer or as a float.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum NumForm {
    Integer,
    Float,
}

impl NumForm {
    /// The word a `(literal ...)` item writes for it.
    pub(crate) fn word(self) -> &'static str {
        match self {
            NumForm::Integer => "integer",
            NumForm::Float => "float",
        }
    }
}

impl<'s> Number<'s> {
    /// The digits, `0x` included, as the function that converts a literal with a suffix reads them.
    pub(crate) fn digits(&self) -> &'s str {
        &self.written[..digits_len(self.written)]
    }

    /// The suffix, without the `_` that may set it apart.
    pub(crate) fn suffix(&self) -> Option<&'s str> {
        let rest = &self.written[digits_len(self.written)..];
        (!rest.is_empty()).then(|| rest.strip_prefix('_').unwrap_or(rest))
    }

    pub(crate) fn form(&self) -> NumForm {
        digits_form(self.written).1
    }

    /// The value of an integer without a suffix, which the lexer checked fits.
    pub(crate) fn value(&self) -> Option<u64> {
        match (self.form(), self.suffix()) {
            (NumForm::Integer, None) => match self.written.strip_prefix("0x") {
                Some(h) => u64::from_str_radix(h, 16).ok(),
                None => self.written.parse().ok(),
            },
            _ => None,
        }
    }

    /// The value of a float without a suffix, Rust's correctly rounded reading of its digits.
    pub(crate) fn float(&self) -> Option<f64> {
        match (self.form(), self.suffix()) {
            (NumForm::Float, None) => self.written.parse().ok(),
            _ => None,
        }
    }
}

/// The length of the digits `s` starts with, `0x` included, and whether they are a float's.
fn digits_form(s: &str) -> (usize, NumForm) {
    if let Some(h) = s.strip_prefix("0x") {
        return (2 + h.bytes().take_while(u8::is_ascii_hexdigit).count(), NumForm::Integer);
    }
    let cs = s.as_bytes();
    let run = |at: usize| cs[at..].iter().take_while(|c| c.is_ascii_digit()).count();
    let int = run(0);
    if cs.get(int) != Some(&b'.') || !cs.get(int + 1).is_some_and(u8::is_ascii_digit) {
        return (int, NumForm::Integer);
    }
    let point = int + 1 + run(int + 1);
    let sign = usize::from(matches!(cs.get(point + 1), Some(b'+' | b'-')));
    match matches!(cs.get(point), Some(b'e' | b'E')) && cs.get(point + 1 + sign).is_some_and(u8::is_ascii_digit) {
        true => (point + 1 + sign + run(point + 1 + sign), NumForm::Float),
        false => (point, NumForm::Float),
    }
}

/// The length of the digits `s` starts with, `0x` included.
fn digits_len(s: &str) -> usize {
    digits_form(s).0
}

/// The number at the start of `s` and the bytes it takes.
fn number_at(s: &str) -> Result<(Number<'_>, usize), String> {
    let (digits, form) = digits_form(s);
    let len = digits + s[digits..].bytes().take_while(|c| name_char(*c as char)).count();
    let n = Number { written: &s[..len] };
    let written = n.written;
    if digits == 2 && s.starts_with("0x") {
        return Err(format!("{written}: 0x is followed by hex digits"));
    }
    let rest = &s[digits..len];
    if rest.is_empty() && form == NumForm::Float {
        return match n.float().is_some_and(f64::is_finite) {
            true => Ok((n, len)),
            false => Err(format!("number too large: {written}; a float without a suffix is at most 1.7976931348623157e308")),
        };
    }
    if rest.is_empty() {
        return match n.value() {
            Some(_) => Ok((n, len)),
            None => Err(format!("number too large: {written}; a number past 18446744073709551615 has the suffix of a wider type")),
        };
    }
    let suffix = rest.strip_prefix('_').unwrap_or(rest);
    if !rest.starts_with('_') && rest.starts_with(|c: char| c.is_ascii_hexdigit()) {
        return Err(format!("write {}_{rest}: a suffix that starts with a-f is separated by _", &s[..digits]));
    }
    if !super::names::is_part(suffix) {
        return Err(format!("{written}: a suffix is a name after the digits, and _ does not group digits"));
    }
    Ok((n, len))
}

/// Whether white space (or the start or end of the text) stands right before and right after a
/// symbol run, which decides whether it is written infix or prefix.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Spacing {
    pub(crate) before: bool,
    pub(crate) after: bool,
}

const NAME: u8 = 1;
const NAME_START: u8 = 2;
const SYMBOL: u8 = 4;

/// The classes of the ASCII characters by byte: a lookup is a few instructions, where the
/// comparisons of `char::is_ascii_alphanumeric` are a dozen per character of a name.
static CLASS: [u8; 128] = {
    let mut t = [0u8; 128];
    let mut c = 0;
    while c < 128 {
        let b = c as u8;
        if b.is_ascii_alphanumeric() || b == b'_' {
            t[c] |= NAME;
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            t[c] |= NAME_START;
        }
        if matches!(b, b'!' | b'$' | b'%' | b'&' | b'*' | b'+' | b',' | b'-' | b'.' | b'/' | b':' | b'<' | b'=' | b'>' | b'?' | b'@' | b'^' | b'|' | b'~') {
            t[c] |= SYMBOL;
        }
        c += 1;
    }
    t
};

#[inline]
fn class(c: char) -> u8 {
    CLASS.get(c as usize).copied().unwrap_or(0)
}

/// The characters a symbol run is made of.
#[inline]
pub(crate) fn symbol_char(c: char) -> bool {
    class(c) & SYMBOL != 0
}

/// The token of the symbol run `s`: a reserved one, else an operator's name.
pub(crate) fn sym_tok(s: &str, spacing: Spacing) -> Tok<'_> {
    match s {
        "|>" => Tok::Pipe,
        "=" => Tok::Assign,
        ":" => Tok::Colon,
        "," => Tok::Comma,
        "." => Tok::Dot,
        "@" => Tok::At,
        "->" => Tok::Arrow,
        "..." => Tok::Ellipsis,
        _ => Tok::Sym(s, spacing),
    }
}

/// What a prefix operator's function is keyed by beside the infix one of the same symbol.
pub(crate) const PREFIX_MARK: char = '\'';

/// The name of the function the symbol `s` (`M.SYM` too) names written before its operand,
/// interned.
pub(crate) fn prefix_sym(s: crate::sym::Sym) -> crate::sym::Sym {
    thread_local! {
        static KEYS: std::cell::RefCell<crate::hash::FastMap<crate::sym::Sym, crate::sym::Sym>> = Default::default();
    }
    if let Some(k) = KEYS.with_borrow(|t| t.get(&s).copied()) {
        return k;
    }
    let k = crate::sym::Sym::of_fmt(format_args!("{s}{PREFIX_MARK}"));
    KEYS.with_borrow_mut(|t| t.insert(s, k));
    k
}

/// Whether `name` is an operator's name: a run of symbol characters, or the key of a prefix
/// one; `M.SYM` too.
pub(crate) fn is_operator_name(name: &str) -> bool {
    let n = super::names::split(name).1;
    n.starts_with(|c: char| symbol_char(c))
}

/// Whether `name` is the key of a function written before its operand (`prefix_sym`).
pub(crate) fn is_prefix(name: &str) -> bool {
    name.ends_with(PREFIX_MARK)
}

/// The name as written: a prefix operator's symbol without its key's mark.
pub(crate) fn written_name(name: &str) -> &str {
    name.strip_suffix(PREFIX_MARK).unwrap_or(name)
}

/// The full name `f` as a host writes it: `@prefix M.SYM` for a prefix operator's key.
pub(crate) fn host_name(f: &str) -> String {
    match is_prefix(f) {
        true => format!("@prefix {}", written_name(f)),
        false => f.to_string(),
    }
}

#[inline]
pub(crate) fn name_start(c: char) -> bool {
    class(c) & NAME_START != 0
}

#[inline]
pub(crate) fn name_char(c: char) -> bool {
    class(c) & NAME != 0
}

/// A token and the bytes `start..end` of the text it is lexed from that it is written with.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Token<'s> {
    pub(crate) tok: Tok<'s>,
    pub(crate) start: u32,
    pub(crate) end: u32,
}

/// The token of the text `s`, a name alone.
pub(crate) fn name_token(s: &str) -> Token<'_> {
    Token { tok: Tok::Name(s), start: 0, end: s.len() as u32 }
}

pub(crate) fn lex(s: &str) -> Result<Vec<Token<'_>>, String> {
    let mut out = Vec::with_capacity(s.len() / 4 + 4);
    lex_into(s, &mut out)?;
    Ok(out)
}

/// The tokens of `s` added to `out`.
pub(crate) fn lex_into<'s>(s: &'s str, out: &mut Vec<Token<'s>>) -> Result<(), String> {
    let cs = s.as_bytes();
    let mut i = 0;
    let space_at = |k: usize| k >= cs.len() || cs[k].is_ascii_whitespace() || cs[k] == b'#' || cs[k] >= 0x80 && s[k..].chars().next().is_some_and(char::is_whitespace);
    let space_before = |k: usize| k == 0 || cs[k - 1].is_ascii_whitespace() || cs[k - 1] >= 0x80 && s[..k].chars().next_back().is_some_and(char::is_whitespace);
    while i < cs.len() {
        let c = cs[i];
        let (tok, len) = match c {
            b'#' => {
                i = line_end(cs, i);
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
                let len = string_len(&s[i..])?;
                (Tok::Str(&s[i..i + len]), len)
            }
            b'(' => (Tok::Open, 1),
            b')' => (Tok::Close, 1),
            b'[' => (Tok::OpenList, 1),
            b']' => (Tok::CloseList, 1),
            c if symbol_char(c as char) => {
                let len = symbol_len(&s[i..]);
                let spacing = Spacing { before: space_before(i), after: space_at(i + len) };
                (sym_tok(&s[i..i + len], spacing), len)
            }
            c if c.is_ascii_digit() => {
                let (n, len) = number_at(&s[i..])?;
                (Tok::Num(n), len)
            }
            c if name_start(c as char) => {
                let mut e = i + 1;
                while e < cs.len() && CLASS.get(cs[e] as usize).is_some_and(|k| k & NAME != 0) {
                    e += 1;
                }
                if cs.get(e) != Some(&b'.') && !cs[e..].starts_with(b"::") {
                    out.push(Token { tok: Tok::Name(&s[i..e]), start: i as u32, end: e as u32 });
                    i = e;
                    continue;
                }
                let len = name_len(&s[i..])?;
                match &s[i + len..] {
                    r if r.starts_with('.') && r[1..].starts_with(|c: char| symbol_char(c) && c != '.') => {
                        let sym = 1 + symbol_len(&r[1..]);
                        let spacing = Spacing { before: space_before(i), after: space_at(i + len + sym) };
                        (Tok::Sym(&s[i..i + len + sym], spacing), len + sym)
                    }
                    r if r.starts_with("::") => match path_len(&s[i..], len) {
                        p if p > len => (Tok::Path(&s[i..i + p]), p),
                        _ => (Tok::Name(&s[i..i + len]), len),
                    },
                    _ => (Tok::Name(&s[i..i + len]), len),
                }
            }
            _ if s.split('\n').any(|l| code_part(l).contains("(extern")) => return Err(NO_EXTERN.into()),
            _ => return Err(format!("unexpected character {:?} in pipeline", s[i..].chars().next().unwrap())),
        };
        out.push(Token { tok, start: i as u32, end: (i + len) as u32 });
        i += len;
    }
    Ok(())
}

/// The length of the run of symbol characters `s` starts with.
fn symbol_len(s: &str) -> usize {
    s.bytes().take_while(|c| symbol_char(*c as char)).count()
}

/// The length of the Rust path at the start of `s`, a name of length `name` followed by
/// `::NAME` and `::<ARGS>` parts; `name` where none follows.
fn path_len(s: &str, name: usize) -> usize {
    let cs = s.as_bytes();
    let mut at = name;
    if cs[..name].contains(&b'.') {
        return name;
    }
    while cs[at..].starts_with(b"::") {
        match cs.get(at + 2) {
            Some(c) if name_start(*c as char) => at += 2 + cs[at + 2..].iter().take_while(|c| name_char(**c as char)).count(),
            Some(b'<') => match generic_len(&cs[at + 2..]) {
                Some(n) => at += 2 + n,
                None => break,
            },
            _ => break,
        }
    }
    at
}

/// The length of the generic arguments `<...>` at the start of `cs`, a path's turbofish: its
/// angle brackets balanced, no white space or parenthesis inside; `None` where they are not.
fn generic_len(cs: &[u8]) -> Option<usize> {
    let mut depth = 0usize;
    for (k, c) in cs.iter().enumerate() {
        match c {
            b'<' => depth += 1,
            b'>' => {
                depth -= 1;
                if depth == 0 {
                    return Some(k + 1);
                }
            }
            b'(' | b')' | b'"' => return None,
            c if c.is_ascii_whitespace() => return None,
            _ => {}
        }
    }
    None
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

/// The bytes the string literal at the start of `s`, a `"`, takes: `\"` and `\\` are the only
/// escapes, and it ends on its line.
fn string_len(s: &str) -> Result<usize, String> {
    let mut cs = s.char_indices().skip(1);
    loop {
        match cs.next() {
            None | Some((_, '\n')) => return Err(format!("unclosed string: {}", s.lines().next().unwrap_or(s).trim_end())),
            Some((k, '"')) => return Ok(k + 1),
            Some((_, '\\')) => match cs.next() {
                Some((_, '"' | '\\')) => {}
                c => return Err(format!("unknown escape \\{} in a string: only \\\" and \\\\ are read", c.map_or(String::new(), |(_, c)| c.to_string()))),
            },
            Some(_) => {}
        }
    }
}

/// The text of the string literal `written` (`Tok::Str`), its escapes read.
pub(crate) fn string_text(written: &str) -> std::borrow::Cow<'_, str> {
    let inner = &written[1..written.len() - 1];
    match inner.contains('\\') {
        false => std::borrow::Cow::Borrowed(inner),
        true => {
            let mut text = String::with_capacity(inner.len());
            let mut cs = inner.chars();
            while let Some(c) = cs.next() {
                text.push(if c == '\\' { cs.next().unwrap_or(c) } else { c });
            }
            std::borrow::Cow::Owned(text)
        }
    }
}

/// `s` written as a string literal that `string_text` reads back.
pub fn quoted(s: &str) -> String {
    format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\""))
}

/// `s` up to a `#` that starts a comment, outside string literals.
pub fn code_part(s: &str) -> &str {
    match s.bytes().position(|c| c == b'#' || c == b'"') {
        None => return s,
        Some(i) if s.as_bytes()[i] == b'#' => return &s[..i],
        Some(_) => {}
    }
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

/// The position of the first `\n` of `b` from `from` on, or its length: eight bytes at a time,
/// since most of a source's text is comments.
pub(crate) fn line_end(b: &[u8], mut from: usize) -> usize {
    const ONES: u64 = 0x0101_0101_0101_0101;
    while from + 8 <= b.len() {
        let w = u64::from_le_bytes(b[from..from + 8].try_into().expect("eight bytes")) ^ (ONES * b'\n' as u64);
        let zero = w.wrapping_sub(ONES) & !w & (ONES << 7);
        if zero != 0 {
            return from + (zero.trailing_zeros() / 8) as usize;
        }
        from += 8;
    }
    b[from..].iter().position(|&c| c == b'\n').map_or(b.len(), |k| from + k)
}

/// The number of `\n` in `b`, eight bytes at a time.
pub(crate) fn newlines(b: &[u8]) -> usize {
    const ONES: u64 = 0x0101_0101_0101_0101;
    const LOW7: u64 = ONES * 0x7f;
    let (words, rest) = b.as_chunks::<8>();
    let mut n = 0;
    for w in words {
        let y = u64::from_le_bytes(*w) ^ (ONES * b'\n' as u64);
        // The high bit of each zero byte of `y`, exactly.
        let zero = !(((y & LOW7) + LOW7) | y) & !LOW7;
        n += ((zero >> 7).wrapping_mul(ONES) >> 56) as usize;
    }
    n + rest.iter().filter(|c| **c == b'\n').count()
}

/// `text.lines().map(code_depth)` in one pass over the bytes: each line's code and the
/// parentheses it opens less those it closes.
pub(crate) fn line_codes(text: &str) -> Vec<(&str, i32)> {
    let b = text.as_bytes();
    let mut out = Vec::with_capacity(b.len() / 32 + 1);
    let mut i = 0;
    while i < b.len() {
        let start = i;
        let (mut d, mut code_end, mut string) = (0, None, false);
        while i < b.len() && b[i] != b'\n' {
            match b[i] {
                b'#' => {
                    code_end = Some(i);
                    i = line_end(b, i);
                    break;
                }
                b'(' => d += 1,
                b')' => d -= 1,
                b'"' => string = true,
                _ => {}
            }
            i += 1;
        }
        let mut line = &text[start..i];
        if i < b.len()
            && let Some(l) = line.strip_suffix('\r')
        {
            line = l;
        }
        out.push(match (string, code_end) {
            (true, _) => code_depth(line),
            (false, Some(e)) => (&text[start..e], d),
            (false, None) => (line, d),
        });
        i += 1;
    }
    out
}

/// `code_part(s)` and its `depth_of`, read in one pass where `s` has no string literal before a comment.
pub fn code_depth(s: &str) -> (&str, i32) {
    let mut d = 0;
    for (i, c) in s.bytes().enumerate() {
        match c {
            b'(' => d += 1,
            b')' => d -= 1,
            b'#' => return (&s[..i], d),
            b'"' => {
                let code = code_part(s);
                return (code, depth_of(code));
            }
            _ => {}
        }
    }
    (s, d)
}

/// The parentheses opened less those closed in `s`, outside string literals.
pub fn depth_of(s: &str) -> i32 {
    if !s.as_bytes().contains(&b'"') {
        return s.bytes().fold(0, |d, c| d + (c == b'(') as i32 - (c == b')') as i32);
    }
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

/// The error of a `(crate ...)` item outside a library's source.
pub(crate) const NO_CRATE: &str = "Rust packages are only declared by the sources the language and the host register";

pub(crate) fn show_tok(t: Option<&Tok>) -> String {
    match t {
        None => "the end".into(),
        Some(t) => match t {
            Tok::Open => "(".into(),
            Tok::Close => ")".into(),
            Tok::OpenList => "[".into(),
            Tok::CloseList => "]".into(),
            Tok::Pipe => "|>".into(),
            Tok::Num(n) => n.written.to_string(),
            Tok::Name(n) | Tok::Path(n) | Tok::Sym(n, _) | Tok::Str(n) => n.to_string(),
            Tok::Assign => "=".into(),
            Tok::At => "@".into(),
            Tok::Colon => ":".into(),
            Tok::Arrow => "->".into(),
            Tok::Comma => ",".into(),
            Tok::Dot => ".".into(),
            Tok::Ellipsis => "...".into(),
        },
    }
}
