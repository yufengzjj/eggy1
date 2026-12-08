//! Names interned for the whole process: a `Sym` is a number, the same for equal texts, compared
//! and hashed as that number; its text is read back only to write it.

use super::hash::FastMap;
use std::sync::{Mutex, OnceLock};

/// A name the language interns: equal texts have the same number, so it is copied, compared
/// and hashed as a number; it orders by its text.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Sym(pub(crate) u32);

const FIRST: u32 = 8;

/// The texts by number, each set once and never moved (chunk `c` holds `2^(c + FIRST)`), and the
/// number of each text.
struct Table {
    texts: [OnceLock<Box<[OnceLock<&'static str>]>>; 24],
    numbers: Mutex<Option<FastMap<&'static str, u32>>>,
}

/// The names every table starts with, so their numbers are constants (`Sym::EMPTY`, ...).
const CONSTS: [&str; 14] = ["", "x", "g", "_", "case", "main", "v", "rust", "#value", "#input", "#x", "#y", "#whole", "#handed"];

static TABLE: Table = Table { texts: [const { OnceLock::new() }; 24], numbers: Mutex::new(None) };

#[inline]
fn place(i: u32) -> (usize, usize) {
    let j = u64::from(i) + (1 << FIRST);
    let c = 63 - j.leading_zeros() - FIRST;
    (c as usize, (j - (1 << (c + FIRST))) as usize)
}

/// The table of numbers as it starts: the constants.
fn first_numbers() -> FastMap<&'static str, u32> {
    let mut m = FastMap::with_capacity_and_hasher(4096, Default::default());
    let chunk = TABLE.texts[0].get_or_init(|| (0..1usize << FIRST).map(|_| OnceLock::new()).collect());
    for (n, c) in CONSTS.iter().enumerate() {
        chunk[n].set(*c).unwrap_or_else(|_| unreachable!("the constants are set once, under the lock"));
        m.insert(*c, n as u32);
    }
    m
}

/// The number of `s`, given a new one where it has none (`keep` gives the text to hold then).
fn number(s: &str, keep: impl FnOnce() -> &'static str) -> Sym {
    let mut numbers = TABLE.numbers.lock().unwrap_or_else(|e| e.into_inner());
    let numbers = numbers.get_or_insert_with(first_numbers);
    if let Some(&n) = numbers.get(s) {
        return Sym(n);
    }
    let text = keep();
    let n = u32::try_from(numbers.len()).expect("fewer than 2^32 names");
    let (c, k) = place(n);
    let chunk = TABLE.texts[c].get_or_init(|| (0..1usize << (c as u32 + FIRST)).map(|_| OnceLock::new()).collect());
    chunk[k].set(text).unwrap_or_else(|_| unreachable!("a number is given once, under the lock"));
    numbers.insert(text, n);
    Sym(n)
}

impl Sym {
    /// The empty name, of no module.
    pub const EMPTY: Sym = Sym(0);
    pub(crate) const X: Sym = Sym(1);
    pub(crate) const G: Sym = Sym(2);
    pub(crate) const UNDERSCORE: Sym = Sym(3);
    pub(crate) const CASE: Sym = Sym(4);
    pub(crate) const MAIN: Sym = Sym(5);
    pub(crate) const V: Sym = Sym(6);
    pub(crate) const RUST: Sym = Sym(7);
    pub(crate) const VALUE_LOCAL: Sym = Sym(8);
    pub(crate) const INPUT_LOCAL: Sym = Sym(9);
    pub(crate) const X_LOCAL: Sym = Sym(10);
    pub(crate) const Y_LOCAL: Sym = Sym(11);
    pub(crate) const WHOLE_LOCAL: Sym = Sym(12);
    pub(crate) const HANDED_LOCAL: Sym = Sym(13);

    /// The name `s`, a text that lives for the process, which is held without a copy.
    pub fn of_static(s: &'static str) -> Sym {
        number(s, || s)
    }

    /// The name `s`, copied once where no equal name is interned yet.
    pub fn of(s: &str) -> Sym {
        number(s, || Box::leak(Box::from(s)))
    }

    /// The name of the text `args` writes, made without a copy where it is interned already.
    pub(crate) fn of_fmt(args: std::fmt::Arguments) -> Sym {
        written(args, Sym::of)
    }

    /// `of_fmt` where the text is interned.
    pub(crate) fn find_fmt(args: std::fmt::Arguments) -> Option<Sym> {
        written(args, Sym::find)
    }

    /// The name `s` where it is interned.
    pub fn find(s: &str) -> Option<Sym> {
        let mut numbers = TABLE.numbers.lock().unwrap_or_else(|e| e.into_inner());
        numbers.get_or_insert_with(first_numbers).get(s).map(|&n| Sym(n))
    }

    /// Its text.
    #[inline]
    pub fn as_str(self) -> &'static str {
        if let Some(c) = CONSTS.get(self.0 as usize) {
            return c;
        }
        let (c, k) = place(self.0);
        TABLE.texts[c].get().and_then(|t| t[k].get()).expect("a name interned")
    }
}

/// `f` on the text `args` writes, written into a buffer kept for the thread.
fn written<R>(args: std::fmt::Arguments, f: impl FnOnce(&str) -> R) -> R {
    thread_local! {
        static BUF: std::cell::RefCell<String> = const { std::cell::RefCell::new(String::new()) };
    }
    BUF.with_borrow_mut(|b| {
        b.clear();
        std::fmt::Write::write_fmt(b, args).expect("a String takes any text");
        f(b)
    })
}

impl std::ops::Deref for Sym {
    type Target = str;

    fn deref(&self) -> &str {
        self.as_str()
    }
}

impl Default for Sym {
    fn default() -> Sym {
        Sym::EMPTY
    }
}

impl AsRef<str> for Sym {
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}

impl From<&'static str> for Sym {
    fn from(s: &'static str) -> Sym {
        Sym::of_static(s)
    }
}

impl Ord for Sym {
    fn cmp(&self, o: &Sym) -> std::cmp::Ordering {
        match self.0 == o.0 {
            true => std::cmp::Ordering::Equal,
            false => self.as_str().cmp(o.as_str()),
        }
    }
}

impl PartialOrd for Sym {
    fn partial_cmp(&self, o: &Sym) -> Option<std::cmp::Ordering> {
        Some(self.cmp(o))
    }
}

impl PartialEq<str> for Sym {
    fn eq(&self, o: &str) -> bool {
        self.as_str() == o
    }
}

impl PartialEq<&str> for Sym {
    fn eq(&self, o: &&str) -> bool {
        self.as_str() == *o
    }
}

impl std::fmt::Display for Sym {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

impl std::fmt::Debug for Sym {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "{:?}", self.as_str())
    }
}

/// The name of a local variable: the name written, and for one a rename makes, its kind and
/// number, written after `#`; the number counts up, so only the name written is interned.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Name {
    pub(crate) base: Sym,
    pub(crate) fresh: Fresh,
}

/// How a rename makes a local's name, written after its base: `#` for the one an `@inline` call
/// reading its argument once binds, `#N` for its value arguments, `#cN` for a branch of a `case`,
/// `#iN` for a copy of an `@inline` body; a parameter of the call numbered `N` written with an
/// operator (`ast::Operands`) is written as its operand.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Fresh {
    Written,
    Once,
    Call(u32),
    Case(u32),
    Copy(u32),
    Operand(u32),
}

impl Name {
    pub(crate) fn new(base: Sym, fresh: Fresh) -> Name {
        Name { base, fresh }
    }

    /// The name as the program writes it: its base up to a `#` (`#given`, a name the language
    /// makes, is written empty), or the operand it names.
    pub(crate) fn written(self) -> std::borrow::Cow<'static, str> {
        if let Some((_, o)) = crate::sema::ast::operand(self) {
            return crate::sema::ast::show_expr(&o, crate::sema::ast::ATOM).into();
        }
        let b = self.base.as_str();
        b.split('#').next().unwrap_or(b).into()
    }

    /// `written` interned.
    pub(crate) fn written_sym(self) -> Sym {
        match self.base.split_once('#') {
            Some(("", _)) => Sym::EMPTY,
            Some((w, _)) => Sym::of(w),
            None => self.base,
        }
    }

    /// Whether a rename made it.
    pub(crate) fn is_fresh(self) -> bool {
        self.fresh != Fresh::Written
    }
}

impl From<Sym> for Name {
    fn from(base: Sym) -> Name {
        Name { base, fresh: Fresh::Written }
    }
}

impl PartialEq<Sym> for Name {
    fn eq(&self, o: &Sym) -> bool {
        self.fresh == Fresh::Written && self.base == *o
    }
}

impl PartialEq<str> for Name {
    fn eq(&self, o: &str) -> bool {
        self.fresh == Fresh::Written && self.base == *o
    }
}

impl std::fmt::Display for Name {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self.fresh {
            Fresh::Written => f.write_str(&self.base),
            Fresh::Once => write!(f, "{}#", self.base),
            Fresh::Call(n) => write!(f, "{}#{n}", self.base),
            Fresh::Case(n) => write!(f, "{}#c{n}", self.base),
            Fresh::Copy(n) => write!(f, "{}#i{n}", self.base),
            Fresh::Operand(_) => f.write_str(&self.written()),
        }
    }
}

impl std::fmt::Debug for Name {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "{:?}", self.to_string())
    }
}

/// A full name: a module and a name in it, written `M.n` (`n` for a name in no module).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Full {
    pub(crate) module: Sym,
    pub(crate) name: Sym,
}

impl Full {
    pub fn new(module: Sym, name: Sym) -> Full {
        Full { module, name }
    }

    pub fn module(self) -> Sym {
        self.module
    }

    pub fn name(self) -> Sym {
        self.name
    }

    /// The full name written `f`, `M.n`, its module the text before the first `.`; a text
    /// without one is a name in no module.
    pub fn of_text(f: &str) -> Full {
        match f.split_once('.') {
            Some((m, n)) => Full::new(Sym::of(m), Sym::of(n)),
            None => Full::new(Sym::EMPTY, Sym::of(f)),
        }
    }

    /// The order of `M.n` and `o`'s, written so with the module always, by text.
    pub(crate) fn cmp_dotted(self, o: Full) -> std::cmp::Ordering {
        let text = |f: Full| f.module.as_str().bytes().chain(*b".").chain(f.name.as_str().bytes());
        match self == o {
            true => std::cmp::Ordering::Equal,
            false => text(self).cmp(text(o)),
        }
    }

    /// `of_text` where both its parts are interned.
    pub fn find(f: &str) -> Option<Full> {
        match f.split_once('.') {
            Some((m, n)) => Some(Full::new(Sym::find(m)?, Sym::find(n)?)),
            None => Some(Full::new(Sym::find("")?, Sym::find(f)?)),
        }
    }
}

impl std::fmt::Display for Full {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self.module.is_empty() {
            true => f.write_str(&self.name),
            false => write!(f, "{}.{}", self.module, self.name),
        }
    }
}

impl std::fmt::Debug for Full {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "{self}")
    }
}
