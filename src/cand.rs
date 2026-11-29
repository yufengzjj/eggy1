//! The terms the pipelines run on, the element type of the language's groups.

use crate::eval::{Term, parse, show, size};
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
}

#[derive(Debug, Default)]
struct Forms {
    text: OnceCell<String>,
    tree: OnceCell<Term>,
    size: OnceCell<usize>,
}

impl Foreign for Cand {
    fn same(&self, o: &Cand) -> bool {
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

    /// In infix, its constants as `show` prints them for the type `num_type`.
    fn show(&self) -> String {
        crate::egglog_to_infix(self.term(), &|n| crate::norm_const(n, crate::rust_vars::num_type()))
    }
}

impl Cand {
    pub fn new(text: &str, origin: &'static str) -> Obj {
        Obj::new(Cand { forms: Rc::new(Forms { text: OnceCell::from(text.to_string()), ..Default::default() }), origin })
    }

    pub(crate) fn named(tree: Term, origin: &'static str) -> Obj {
        Obj::new(Cand { forms: Rc::new(Forms { tree: OnceCell::from(tree), ..Default::default() }), origin })
    }

    /// `tree` made from `from` by a pass.
    pub(crate) fn of(tree: Term, from: &Obj) -> Obj {
        Cand::named(tree, of(from).origin)
    }

    /// The same term with the origin `origin`.
    pub(crate) fn with_origin(&self, origin: &'static str) -> Obj {
        Obj::new(Cand { forms: self.forms.clone(), origin })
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

/// The term an element of a group is.
#[inline]
pub fn of(o: &Obj) -> &Cand {
    o.get::<Cand>().expect("a group holds terms")
}

/// The tree of the element `o`, taken without a copy where nothing else holds it.
pub(crate) fn into_tree(o: Obj) -> Term {
    let c = of(&o).clone();
    drop(o);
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
pub(crate) fn distinct(out: Vec<Obj>) -> Vec<Obj> {
    let mut r: Vec<Obj> = Vec::with_capacity(out.len());
    for c in out {
        if !r.iter().any(|o| o.same(&c)) {
            r.push(c);
        }
    }
    r
}

/// `out` without repeats, an element equal to one of `set` given as that one, so it keeps
/// that one's origin.
pub(crate) fn kept(out: Vec<Obj>, set: &[Obj]) -> Vec<Obj> {
    distinct(out).into_iter().map(|c| set.iter().find(|s| s.same(&c)).cloned().unwrap_or(c)).collect()
}
