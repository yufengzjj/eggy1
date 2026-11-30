//! Counters, the budgets of the passes (`mba.rewrites`, `mba.bit_split_budget`): a foreign type
//! of the library, made by `new_counter` and `counter`, read by `left`, and taken from by the
//! passes given one.

use crate::lang::Value;
use crate::lang::value::{Foreign, Obj};
use std::cell::{Cell, RefCell};
use std::rc::Rc;

struct Node {
    left: Cell<u64>,
    from: Option<Rc<Node>>,
}

/// What is left of a budget; one taken from it is also taken from the counter it was made from.
pub struct Counter(Rc<Node>);

impl Counter {
    /// A counter of `n`; `inf` is `u64::MAX`, and taking from it leaves one less.
    pub fn new(n: u64) -> Counter {
        Counter(Rc::new(Node { left: Cell::new(n), from: None }))
    }

    /// A counter of at most what `from` has left.
    pub fn within(n: u64, from: &Counter) -> Counter {
        Counter(Rc::new(Node { left: Cell::new(n.min(from.left())), from: Some(from.0.clone()) }))
    }

    pub fn left(&self) -> u64 {
        self.0.left.get()
    }

    /// Takes one, here and from the counters it was made from; false when none is left.
    pub fn take(&self) -> bool {
        if self.0.left.get() == 0 {
            return false;
        }
        let mut at = Some(&self.0);
        while let Some(n) = at {
            UNDO.with(|u| {
                if let Some(top) = u.borrow_mut().last_mut() {
                    top.push((n.clone(), n.left.get()));
                }
            });
            n.left.set(n.left.get().saturating_sub(1));
            at = n.from.as_ref();
        }
        true
    }
}

impl Foreign for Counter {
    const NAME: &'static str = "counter";

    fn same(&self, o: &Counter) -> bool {
        Rc::ptr_eq(&self.0, &o.0)
    }

    fn show(&self) -> String {
        match self.left() {
            crate::lang::vars::INF => "counter(inf)".into(),
            n => format!("counter({n})"),
        }
    }
}

thread_local! {
    /// The counters taken from inside each `undone` under way, and what they had left before.
    static UNDO: RefCell<Vec<Vec<(Rc<Node>, u64)>>> = const { RefCell::new(Vec::new()) };
}

/// `f()` with what it takes from counters given back after.
pub fn undone<R>(f: impl FnOnce() -> R) -> R {
    UNDO.with(|u| u.borrow_mut().push(Vec::new()));
    let r = f();
    let taken = UNDO.with(|u| u.borrow_mut().pop()).unwrap_or_default();
    taken.into_iter().rev().for_each(|(n, left)| n.left.set(left));
    r
}

/// The counter a value of type `counter` holds.
pub fn of(v: &Value) -> &Counter {
    match v {
        Value::Foreign(o) => o.get::<Counter>().expect("a counter"),
        _ => unreachable!("a value of type counter"),
    }
}

/// `c` as a value of the language.
pub fn value(c: Counter) -> Value {
    Value::Foreign(Obj::new(c))
}
