//! The Rust of the module `list`.

use crate::{Cond, Cx, Error, Step};
use super::num::{Eq, INF};

#[inline]
pub fn filter<A, C: Cond<A>>(cx: &Cx, c: &C, mut l: Vec<A>) -> Result<Vec<A>, Error> {
    let mut failed = None;
    l.retain(|x| failed.is_none() && c.holds(cx, x).unwrap_or_else(|e| {
        failed = Some(e);
        false
    }));
    failed.map_or(Ok(l), Err)
}

#[inline]
pub fn any<A, C: Cond<A>>(cx: &Cx, c: &C, l: &[A]) -> Result<bool, Error> {
    for x in l {
        if c.holds(cx, x)? {
            return Ok(true);
        }
    }
    Ok(false)
}

#[inline]
pub fn all<A, C: Cond<A>>(cx: &Cx, c: &C, l: &[A]) -> Result<bool, Error> {
    if l.is_empty() {
        return Ok(false);
    }
    for x in l {
        if !c.holds(cx, x)? {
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

#[inline]
pub fn distinct<A, E: Eq<A>>(cx: &Cx, eq: &E, l: Vec<A>) -> Result<Vec<A>, Error> {
    let mut out: Vec<A> = Vec::new();
    for c in l {
        let mut seen = false;
        for o in &out {
            if eq.eq(cx, o, &c)? != 0 {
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

#[inline]
pub fn map<A, B, S: Step<A, B>>(cx: &Cx, f: &S, l: Vec<A>) -> Result<Vec<B>, Error> {
    l.into_iter().map(|x| f.call(cx, x)).collect()
}

#[inline]
pub fn flat_map<A, B, S: Step<A, Vec<B>>>(cx: &Cx, f: &S, l: Vec<A>) -> Result<Vec<B>, Error> {
    let mut out = Vec::new();
    for x in l {
        out.extend(f.call(cx, x)?);
    }
    Ok(out)
}

#[inline]
pub fn filter_map<A, B, S: Step<A, Option<B>>>(cx: &Cx, f: &S, l: Vec<A>) -> Result<Vec<B>, Error> {
    let mut out = Vec::new();
    for x in l {
        out.extend(f.call(cx, x)?);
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
