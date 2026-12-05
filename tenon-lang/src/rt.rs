//! The Rust functions the items of the language's modules declare by `(rust ...)` and `@rust`,
//! generic where the item is: the code the language registers for them calls them at `Value`,
//! and code compiled to Rust calls them at its own types.

/// The module `num`.
pub mod num {
    use super::super::error::Error;

    const INF: u64 = u64::MAX;

    #[inline]
    pub fn inf() -> u64 {
        INF
    }

    #[inline]
    pub fn eq_num(x: u64, y: u64) -> bool {
        x == y
    }

    #[inline]
    pub fn less_num(x: u64, y: u64) -> bool {
        x < y
    }

    /// `inf` on overflow or an `inf` operand.
    #[inline]
    pub fn add(a: u64, b: u64) -> u64 {
        match a != INF && b != INF {
            true => a.checked_add(b).unwrap_or(INF),
            false => INF,
        }
    }

    /// Stops at 0: `n - inf` is 0.
    #[inline]
    pub fn sub(a: u64, b: u64) -> u64 {
        match (a, b) {
            (_, INF) => 0,
            (INF, _) => INF,
            _ => a.saturating_sub(b),
        }
    }

    /// `inf` on overflow or an `inf` operand.
    #[inline]
    pub fn mul(a: u64, b: u64) -> u64 {
        match a != INF && b != INF {
            true => a.checked_mul(b).unwrap_or(INF),
            false => INF,
        }
    }

    /// `inf` for a 0 divisor and 0 for an `inf` one.
    #[inline]
    pub fn div(a: u64, b: u64) -> u64 {
        match (a, b) {
            (_, 0) => INF,
            (_, INF) => 0,
            (INF, _) => INF,
            _ => a / b,
        }
    }

    #[inline]
    pub fn not(a: u64) -> bool {
        a == 0
    }

    /// `a && b ...`: each `b` called only while all before are not 0.
    pub fn and(a: u64, bs: &[&dyn Fn() -> Result<u64, Error>]) -> Result<bool, Error> {
        if a == 0 {
            return Ok(false);
        }
        for b in bs {
            if b()? == 0 {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `a || b ...`: each `b` called only while all before are 0.
    pub fn or(a: u64, bs: &[&dyn Fn() -> Result<u64, Error>]) -> Result<bool, Error> {
        if a != 0 {
            return Ok(true);
        }
        for b in bs {
            if b()? != 0 {
                return Ok(true);
            }
        }
        Ok(false)
    }

    pub fn eq_text(x: &str, y: &str) -> bool {
        x == y
    }

    pub fn less_text(x: &str, y: &str) -> bool {
        x.as_bytes() < y.as_bytes()
    }

    pub fn eq_list<T>(eq: impl Fn(&T, &T) -> Result<bool, Error>, x: &[T], y: &[T]) -> Result<bool, Error> {
        if x.len() != y.len() {
            return Ok(false);
        }
        for (a, b) in x.iter().zip(y) {
            if !eq(a, b)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub fn eq_opt<T>(eq: impl Fn(&T, &T) -> Result<bool, Error>, x: Option<&T>, y: Option<&T>) -> Result<bool, Error> {
        match (x, y) {
            (None, None) => Ok(true),
            (Some(x), Some(y)) => eq(x, y),
            _ => Ok(false),
        }
    }
}

/// The module `io`.
pub mod io {
    use super::super::error::Error;
    use std::sync::Arc;

    const INF: u64 = u64::MAX;

    pub fn show_num(x: u64) -> Arc<str> {
        match x {
            INF => "inf".into(),
            n => n.to_string().into(),
        }
    }

    pub fn show_text(x: Arc<str>) -> Arc<str> {
        x
    }

    pub fn show_list<T>(show: impl Fn(&T) -> Result<String, Error>, x: &[T]) -> Result<String, Error> {
        let shown = x.iter().map(show).collect::<Result<Vec<_>, _>>()?;
        Ok(format!("[{}]", shown.join(", ")))
    }

    pub fn show_opt<T>(show: impl Fn(&T) -> Result<String, Error>, x: Option<&T>) -> Result<String, Error> {
        x.map_or_else(|| Ok("none".into()), show)
    }

    /// Writes the line `line` and a newline where the run's `print` goes.
    pub fn print(line: &str) {
        #[cfg(test)]
        super::super::builtins::PRINTED.with(|p| p.borrow_mut().push(line.to_string()));
        super::super::eval::printed(&format!("{line}\n"));
    }

    /// Nothing when `c` holds; else the error `msg`.
    pub fn assert(c: bool, msg: &str) -> Result<(), Error> {
        match c {
            true => Ok(()),
            false => Err(Error::new(msg)),
        }
    }
}

/// The module `pipe`.
pub mod pipe {
    use super::super::error::Error;
    use super::super::eval::Cx;
    use super::super::step::{Cond, Tail, TailParam};
    use super::num::eq_list;

    pub fn id<T>(x: T) -> T {
        x
    }

    pub fn union<T: Clone, U>(ps: &[impl Fn(Vec<T>) -> Result<Vec<U>, Error>], l: Vec<T>) -> Result<Vec<U>, Error> {
        let mut out = Vec::new();
        for p in ps {
            out.extend(p(l.clone())?);
        }
        Ok(out)
    }

    /// The first result of `ps` on `l` that is not empty and differs from `l`, else `l`; without
    /// `ps`, the empty list.
    pub fn first<T: Clone>(eq: impl Fn(&T, &T) -> Result<bool, Error>, ps: &[impl Fn(Vec<T>) -> Result<Vec<T>, Error>], l: Vec<T>) -> Result<Vec<T>, Error> {
        if ps.is_empty() {
            return Ok(Vec::new());
        }
        for p in ps {
            let out = p(l.clone())?;
            if !out.is_empty() && !eq_list(&eq, &out, &l)? {
                return Ok(out);
            }
        }
        Ok(l)
    }

    /// `p` on `x` where `c` holds for it, else `q`.
    #[inline]
    pub fn if_then<A>(cx: &Cx, c: &dyn Cond<A>, p: TailParam<A>, q: TailParam<A>, x: A) -> Result<Tail<A>, Error> {
        // A local of its own: `&x` escapes into the condition's code, which keeps the whole
        // argument list in memory where `x` is part of it.
        let x = x;
        match c.holds(cx, &x)? {
            true => Ok(p.on(x)),
            false => Ok(q.on(x)),
        }
    }

    pub fn same<T>(eq: impl Fn(&T, &T) -> Result<bool, Error>, r: Option<&T>, x: Option<&T>) -> Result<bool, Error> {
        match (r, x) {
            (Some(r), Some(x)) => eq(r, x),
            _ => Ok(false),
        }
    }
}

/// The module `list`.
pub mod list {
    use super::super::error::Error;

    const INF: u64 = u64::MAX;

    pub fn filter<T>(c: impl Fn(&T) -> Result<bool, Error>, mut l: Vec<T>) -> Result<Vec<T>, Error> {
        let mut failed = None;
        l.retain(|x| failed.is_none() && c(x).unwrap_or_else(|e| {
            failed = Some(e);
            false
        }));
        failed.map_or(Ok(l), Err)
    }

    pub fn any<T>(c: impl Fn(&T) -> Result<bool, Error>, l: &[T]) -> Result<bool, Error> {
        for x in l {
            if c(x)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    pub fn all<T>(c: impl Fn(&T) -> Result<bool, Error>, l: &[T]) -> Result<bool, Error> {
        if l.is_empty() {
            return Ok(false);
        }
        for x in l {
            if !c(x)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub fn empty<T>() -> Vec<T> {
        Vec::new()
    }

    pub fn index<T: Clone>(i: u64, l: &[T]) -> Option<T> {
        usize::try_from(i).ok().filter(|_| i != INF).and_then(|i| l.get(i).cloned())
    }

    pub fn distinct<T>(eq: impl Fn(&T, &T) -> Result<bool, Error>, l: Vec<T>) -> Result<Vec<T>, Error> {
        let mut out: Vec<T> = Vec::new();
        for c in l {
            let mut seen = false;
            for o in &out {
                if eq(o, &c)? {
                    seen = true;
                    break;
                }
            }
            if !seen {
                out.push(c);
            }
        }
        Ok(out)
    }

    pub fn map<T, U>(f: impl Fn(T) -> Result<U, Error>, l: Vec<T>) -> Result<Vec<U>, Error> {
        l.into_iter().map(f).collect()
    }

    pub fn flat_map<T, U>(f: impl Fn(T) -> Result<Vec<U>, Error>, l: Vec<T>) -> Result<Vec<U>, Error> {
        let mut out = Vec::new();
        for x in l {
            out.extend(f(x)?);
        }
        Ok(out)
    }

    pub fn filter_map<T, U>(f: impl Fn(T) -> Result<Option<U>, Error>, l: Vec<T>) -> Result<Vec<U>, Error> {
        let mut out = Vec::new();
        for x in l {
            out.extend(f(x)?);
        }
        Ok(out)
    }

    pub fn one<T>(x: T) -> Vec<T> {
        vec![x]
    }

    pub fn concat<T: Clone>(x: &[T], y: Vec<T>) -> Vec<T> {
        let mut out = x.to_vec();
        out.extend(y);
        out
    }
}

/// The module `time`.
pub mod time {
    pub fn clock() -> u64 {
        super::super::vars::epoch_ns() / 1_000_000
    }
}

/// What code compiled to Rust needs beside the modules: the run, the nesting of calls, texts,
/// words, `@tail` results, function arguments and values, and the scopes of global variables.
pub use compiled::*;

mod compiled {
    use super::super::error::Error;
    use super::super::eval::Cx;
    use super::super::run::Options;
    use super::super::step::{Cond, Step, Tail, TailParam};
    use std::rc::Rc;
    use std::sync::Arc;

    /// `f` as a program's run: `print` writing where `options` say, the calls no deeper than
    /// its `max_depth`.
    pub fn run<R>(options: &Options, f: impl FnOnce(&Cx) -> Result<R, Error>) -> Result<R, Error> {
        super::super::eval::with_print(options.print.clone(), || {
            super::super::eval::clear_failed();
            f(&Cx::new(options.max_depth))
        })
    }

    /// `f` one call of `name` deeper; past the run's limit the error that ends it.
    #[inline]
    pub fn deeper<R>(cx: &Cx, name: &str, f: impl FnOnce() -> Result<R, Error>) -> Result<R, Error> {
        cx.shared.deeper(|| name.to_string(), f)
    }

    #[inline]
    pub fn text(s: &str) -> Arc<str> {
        Arc::from(s)
    }

    /// The `@tail` parameter at position `i` of a call.
    #[inline]
    pub fn tail_param<A>(i: usize) -> TailParam<A> {
        TailParam::new(i)
    }

    /// The position of the `@tail` parameter a host function chose and the value to call it on.
    #[inline]
    pub fn tail_parts<A>(t: Tail<A>) -> (usize, A) {
        (t.param, t.x)
    }

    /// A Rust type a number is passed as.
    pub trait Word: Sized {
        fn from_word(n: u64) -> Self;
        fn word(self) -> u64;
    }

    impl Word for u64 {
        #[inline]
        fn from_word(n: u64) -> u64 {
            n
        }
        #[inline]
        fn word(self) -> u64 {
            self
        }
    }

    impl Word for usize {
        #[inline]
        fn from_word(n: u64) -> usize {
            usize::try_from(n).unwrap_or(usize::MAX)
        }
        #[inline]
        fn word(self) -> u64 {
            self as u64
        }
    }

    impl Word for u32 {
        #[inline]
        fn from_word(n: u64) -> u32 {
            u32::try_from(n).unwrap_or(u32::MAX)
        }
        #[inline]
        fn word(self) -> u64 {
            self as u64
        }
    }

    impl Word for bool {
        #[inline]
        fn from_word(n: u64) -> bool {
            n != 0
        }
        #[inline]
        fn word(self) -> u64 {
            self as u64
        }
    }

    /// A function a compiled `def` takes or a function value is: called on `x` in the run of
    /// `cx`; `freeze` gives the function value of it, copying what it reads now; `name` is its
    /// term as written, which the error past the depth's limit names.
    pub trait Func<A, B> {
        fn call(&self, cx: &Cx, x: A) -> Result<B, Error>;
        fn freeze(&self) -> FnVal<A, B>;
        fn name(&self) -> &'static str;
    }

    /// A function value: a function of the run's context and its parameters (a tuple where it
    /// takes several), and its name.
    pub struct FnVal<A, B>(Rc<dyn Fn(&Cx, A) -> Result<B, Error>>, &'static str);

    impl<A, B> FnVal<A, B> {
        #[inline]
        pub fn new(name: &'static str, f: impl Fn(&Cx, A) -> Result<B, Error> + 'static) -> FnVal<A, B> {
            FnVal(Rc::new(f), name)
        }
    }

    impl<A, B> Clone for FnVal<A, B> {
        #[inline]
        fn clone(&self) -> Self {
            FnVal(self.0.clone(), self.1)
        }
    }

    impl<A, B> PartialEq for FnVal<A, B> {
        fn eq(&self, o: &Self) -> bool {
            Rc::ptr_eq(&self.0, &o.0)
        }
    }

    impl<A, B> Func<A, B> for FnVal<A, B> {
        #[inline]
        fn call(&self, cx: &Cx, x: A) -> Result<B, Error> {
            (self.0)(cx, x)
        }
        #[inline]
        fn freeze(&self) -> FnVal<A, B> {
            self.clone()
        }
        #[inline]
        fn name(&self) -> &'static str {
            self.1
        }
    }

    /// A function argument run in the run it is written in: its name, its code (`call`) and the
    /// maker of its function value (`freeze`).
    pub struct Frozen<F, G>(pub &'static str, pub F, pub G);

    impl<A, B, F: Fn(&Cx, A) -> Result<B, Error>, G: Fn() -> FnVal<A, B>> Func<A, B> for Frozen<F, G> {
        #[inline]
        fn call(&self, cx: &Cx, x: A) -> Result<B, Error> {
            (self.1)(cx, x)
        }
        #[inline]
        fn freeze(&self) -> FnVal<A, B> {
            (self.2)()
        }
        #[inline]
        fn name(&self) -> &'static str {
            self.0
        }
    }

    /// A function of the run's context as a `Step`.
    pub struct StepFn<F>(pub F);

    impl<A, B, F: Fn(&Cx, A) -> Result<B, Error>> Step<A, B> for StepFn<F> {
        #[inline]
        fn call(&self, cx: &Cx, x: A) -> Result<B, Error> {
            (self.0)(cx, x)
        }
        fn id(&self) -> Option<u64> {
            None
        }
        fn name(&self) -> String {
            "step".into()
        }
    }

    /// A condition of the run's context as a `Cond`.
    pub struct CondFn<F>(pub F);

    impl<A, F: Fn(&Cx, &A) -> Result<bool, Error>> Cond<A> for CondFn<F> {
        #[inline]
        fn holds(&self, cx: &Cx, x: &A) -> Result<bool, Error> {
            (self.0)(cx, x)
        }
        fn id(&self) -> Option<u64> {
            None
        }
        fn name(&self) -> String {
            "condition".into()
        }
    }

    /// The scopes of the global variables of compiled code: a binding keeps the value it hides
    /// for the innermost scope (`keeps`, `keep`), which puts it back when it ends.
    pub mod scope {
        use std::cell::{Cell, RefCell};

        type Saved = (u32, usize, Box<dyn FnOnce()>);

        thread_local! {
            static DEPTH: Cell<u32> = const { Cell::new(0) };
            static SAVED: RefCell<Vec<Saved>> = const { RefCell::new(Vec::new()) };
        }

        /// A scope under way, which ends when it is dropped.
        pub struct Scope(u32);

        impl Scope {
            #[inline]
            pub fn open() -> Scope {
                Scope(DEPTH.with(|d| {
                    d.set(d.get() + 1);
                    d.get()
                }))
            }
        }

        impl Drop for Scope {
            fn drop(&mut self) {
                DEPTH.with(|d| d.set(self.0 - 1));
                while let Some((_, _, back)) = SAVED.with(|s| s.borrow_mut().pop_if(|e| e.0 >= self.0)) {
                    back();
                }
            }
        }

        impl Scope {
            /// Ends the scope for a call in tail position, which runs in its place: what it kept
            /// goes to the scope around it, which keeps the oldest value of each variable.
            pub fn hand_over(self) {
                let d = self.0;
                std::mem::forget(self);
                DEPTH.with(|x| x.set(d - 1));
                SAVED.with(|s| {
                    let mut s = s.borrow_mut();
                    let start = s.iter().rposition(|e| e.0 < d).map_or(0, |k| k + 1);
                    let outer = s[..start].iter().rposition(|e| e.0 < d - 1).map_or(0, |k| k + 1);
                    let inner: Vec<Saved> = s.drain(start..).collect();
                    for (_, g, back) in inner {
                        if !s[outer..].iter().any(|e| e.1 == g) {
                            s.push((d - 1, g, back));
                        }
                    }
                });
            }
        }

        /// Whether a binding of the variable `g` now has to keep the value it hides: inside a
        /// scope that has not kept one of it.
        #[inline]
        pub fn keeps(g: usize) -> bool {
            let d = DEPTH.with(Cell::get);
            d > 0 && !SAVED.with(|s| s.borrow().iter().rev().take_while(|e| e.0 == d).any(|e| e.1 == g))
        }

        /// Keeps `back`, which puts back the value of the variable `g`, for the innermost scope.
        pub fn keep(g: usize, back: Box<dyn FnOnce()>) {
            let d = DEPTH.with(Cell::get);
            SAVED.with(|s| s.borrow_mut().push((d, g, back)));
        }
    }
}
