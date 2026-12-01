//! The terms the pipelines run on, the element type of the language's lists.

use crate::eval::{Term, parse, show, size};
use crate::lang::Value;
use crate::lang::value::{Foreign, Obj};
use std::cell::OnceCell;
use std::rc::Rc;

/// A term and the pass it came from, for `stats` (`final/ORIGIN`). The egglog text, the tree
/// and the size are each made once, when first needed: large inputs spend more time printing
/// and parsing than in the passes. The forms are shared by the copies that only change the
/// origin.
#[derive(Clone, Debug)]
pub struct Cand {
    forms: Rc<Forms>,
    pub origin: &'static str,
    pub ty: TermType,
}

/// The arithmetic a term is read in: its width in bits, and whether `>>`, `/`, `%` and mulhi
/// are signed (`None` in a run narrowed to fewer bits, where a result holds for both).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TermType {
    pub bits: u8,
    pub signed: Option<bool>,
}

impl TermType {
    /// The numeric types, as `parse` and `-n` name them.
    pub const NAMES: [&'static str; 8] = ["i64", "u64", "i32", "u32", "i16", "u16", "i8", "u8"];

    pub fn new(bits: u32, signed: Option<bool>) -> TermType {
        TermType { bits: bits as u8, signed }
    }

    /// The type named `name` (`NAMES`).
    pub fn named(name: &str) -> Option<TermType> {
        crate::eval::NumType::from_name(name).map(|t| TermType::new(t.bits, Some(t.signed)))
    }

    /// Its name, where it is one of `NAMES`.
    pub fn name(self) -> Option<&'static str> {
        TermType::NAMES.into_iter().find(|n| TermType::named(n) == Some(self))
    }

    pub fn num_type(self) -> Option<crate::eval::NumType> {
        self.signed.map(|signed| crate::eval::NumType { bits: self.bits as u32, signed })
    }

    pub fn mask(self) -> u64 {
        if self.bits >= 64 { u64::MAX } else { (1u64 << self.bits) - 1 }
    }

    /// The constant `n` as the type prints it: its low bits, sign-extended where signed;
    /// 64-bit constants as they are.
    pub fn norm(self, n: i64) -> i64 {
        match self.bits {
            64.. => n,
            b if self.signed == Some(true) => (n << (64 - b)) >> (64 - b),
            _ => n & self.mask() as i64,
        }
    }
}

#[derive(Debug, Default)]
struct Forms {
    text: OnceCell<String>,
    tree: OnceCell<Term>,
    size: OnceCell<usize>,
}

impl Foreign for Cand {
    const NAME: &'static str = "term";

    fn same(&self, o: &Cand) -> bool {
        if self.ty != o.ty {
            return false;
        }
        if Rc::ptr_eq(&self.forms, &o.forms) {
            return true;
        }
        if let (Some(a), Some(b)) = (self.forms.text.get(), o.forms.text.get())
            && a == b
        {
            return true;
        }
        self.size() == o.size() && self.tree() == o.tree()
    }

    /// In infix, its constants as its type prints them.
    fn show(&self) -> String {
        crate::egglog_to_infix(self.term(), &|n| self.ty.norm(n))
    }
}

impl Cand {
    pub fn new(text: &str, origin: &'static str, ty: TermType) -> Value {
        element(Cand { forms: Rc::new(Forms { text: OnceCell::from(text.to_string()), ..Default::default() }), origin, ty })
    }

    pub(crate) fn named(tree: Term, origin: &'static str, ty: TermType) -> Value {
        element(Cand { forms: Rc::new(Forms { tree: OnceCell::from(tree), ..Default::default() }), origin, ty })
    }

    /// `tree` made from `from` by a pass.
    pub(crate) fn of(tree: Term, from: &Value) -> Value {
        let from = of(from);
        Cand::named(tree, from.origin, from.ty)
    }

    /// The same term with the origin `origin`.
    pub(crate) fn with_origin(&self, origin: &'static str) -> Value {
        element(Cand { forms: self.forms.clone(), origin, ty: self.ty })
    }

    /// The egglog text.
    pub fn term(&self) -> &str {
        self.forms.text.get_or_init(|| show(self.tree()))
    }

    pub(crate) fn tree(&self) -> &Term {
        self.forms.tree.get_or_init(|| parse(self.forms.text.get().unwrap()))
    }

    pub(crate) fn size(&self) -> usize {
        *self.forms.size.get_or_init(|| size(self.tree()))
    }

    fn into_tree(self) -> Term {
        match Rc::try_unwrap(self.forms) {
            Ok(f) => f.tree.into_inner().unwrap_or_else(|| parse(f.text.get().unwrap())),
            Err(f) => f.tree.get_or_init(|| parse(f.text.get().unwrap())).clone(),
        }
    }
}

fn element(c: Cand) -> Value {
    Value::Foreign(Obj::new(c))
}

/// The term an element is.
#[inline]
pub fn of(v: &Value) -> &Cand {
    match v {
        Value::Foreign(o) => o.get::<Cand>(),
        _ => None,
    }
    .expect("a list holds terms")
}

/// The tree of the element `v`, taken without a copy where nothing else holds it.
pub(crate) fn into_tree(v: Value) -> Term {
    let c = of(&v).clone();
    drop(v);
    c.into_tree()
}

/// `s` for as long as the process runs: origins are pass names and the texts of `tag` and
/// `origin`, few of them.
pub(crate) fn intern(s: &str) -> &'static str {
    static NAMES: std::sync::LazyLock<std::sync::Mutex<std::collections::HashSet<&'static str>>> = std::sync::LazyLock::new(Default::default);
    let mut names = NAMES.lock().unwrap();
    if let Some(n) = names.get(s) {
        return n;
    }
    let n: &'static str = Box::leak(s.to_string().into_boxed_str());
    names.insert(n);
    n
}

/// `out` without repeats, the first of each kept.
pub(crate) fn distinct(out: Vec<Value>) -> Vec<Value> {
    let mut r: Vec<Value> = Vec::with_capacity(out.len());
    for c in out {
        if !r.iter().any(|o| o.same(&c)) {
            r.push(c);
        }
    }
    r
}

/// `out` without repeats, an element equal to one of `set` given as that one, so it keeps
/// that one's origin.
pub(crate) fn kept(out: Vec<Value>, set: &[Value]) -> Vec<Value> {
    distinct(out).into_iter().map(|c| set.iter().find(|s| s.same(&c)).cloned().unwrap_or(c)).collect()
}
