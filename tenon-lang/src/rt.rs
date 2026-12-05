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
    use super::super::rep::Data;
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

    pub fn first<T: Clone>(eq: impl Fn(&T, &T) -> Result<bool, Error>, ps: &[impl Fn(Vec<T>) -> Result<Vec<T>, Error>], l: Vec<T>) -> Result<Vec<T>, Error> {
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
    pub fn if_then<A: Data>(cx: &Cx, c: &dyn Cond<A>, p: TailParam<A>, q: TailParam<A>, x: A) -> Result<Tail<A>, Error> {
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
