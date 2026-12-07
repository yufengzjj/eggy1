//! Names interned for the whole process: a `Sym` is a number, the same for equal texts, compared
//! and hashed as that number; its text is read back only to write it.

use super::hash::FastMap;
use std::sync::{Mutex, OnceLock};

/// An interned name.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct Sym(u32);

const FIRST: u32 = 8;

/// The texts by number, each set once and never moved (chunk `c` holds `2^(c + FIRST)`), and the
/// number of each text.
struct Table {
    texts: [OnceLock<Box<[OnceLock<&'static str>]>>; 24],
    numbers: Mutex<Option<FastMap<&'static str, u32>>>,
}

static TABLE: Table = Table { texts: [const { OnceLock::new() }; 24], numbers: Mutex::new(None) };

#[inline]
fn place(i: u32) -> (usize, usize) {
    let j = u64::from(i) + (1 << FIRST);
    let c = 63 - j.leading_zeros() - FIRST;
    (c as usize, (j - (1 << (c + FIRST))) as usize)
}

/// The number of `s`, given a new one where it has none (`keep` gives the text to hold then).
fn number(s: &str, keep: impl FnOnce() -> &'static str) -> Sym {
    let mut numbers = TABLE.numbers.lock().unwrap_or_else(|e| e.into_inner());
    let numbers = numbers.get_or_insert_with(|| FastMap::with_capacity_and_hasher(4096, Default::default()));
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
    /// The name `s`, a text that lives for the process, which is held without a copy.
    pub(crate) fn of_static(s: &'static str) -> Sym {
        number(s, || s)
    }

    /// The name `s`, copied once where no equal name is interned yet.
    pub(crate) fn of(s: &str) -> Sym {
        number(s, || Box::leak(Box::from(s)))
    }

    /// The name of the text `args` writes, made without a copy where it is interned already.
    pub(crate) fn of_fmt(args: std::fmt::Arguments) -> Sym {
        thread_local! {
            static BUF: std::cell::RefCell<String> = const { std::cell::RefCell::new(String::new()) };
        }
        BUF.with_borrow_mut(|b| {
            b.clear();
            std::fmt::Write::write_fmt(b, args).expect("a String takes any text");
            Sym::of(b)
        })
    }

    /// The name `s` where it is interned.
    pub(crate) fn find(s: &str) -> Option<Sym> {
        let numbers = TABLE.numbers.lock().unwrap_or_else(|e| e.into_inner());
        numbers.as_ref()?.get(s).map(|&n| Sym(n))
    }

    /// Its text.
    #[inline]
    pub(crate) fn as_str(self) -> &'static str {
        let (c, k) = place(self.0);
        TABLE.texts[c].get().and_then(|t| t[k].get()).expect("a name interned")
    }
}

impl std::ops::Deref for Sym {
    type Target = str;

    fn deref(&self) -> &str {
        self.as_str()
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

/// A full name: a module and a name in it, written `M.n`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct Full {
    pub(crate) module: Sym,
    pub(crate) name: Sym,
}

impl Full {
    pub(crate) fn new(module: Sym, name: Sym) -> Full {
        Full { module, name }
    }

    /// The full name written `f`, `M.n`, its module the text before the first `.`; a text
    /// without one is a name in no module.
    pub(crate) fn of_text(f: &str) -> Full {
        match f.split_once('.') {
            Some((m, n)) => Full::new(Sym::of(m), Sym::of(n)),
            None => Full::new(Sym::of_static(""), Sym::of(f)),
        }
    }

    /// `of_text` where both its parts are interned.
    pub(crate) fn find(f: &str) -> Option<Full> {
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
