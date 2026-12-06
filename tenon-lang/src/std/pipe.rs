//! The Rust of the module `pipe`.

use crate::{Cond, Cx, Error, Step, Tail, TailParam};
use super::num::{Eq, eq_list};

pub fn id<T>(x: T) -> T {
    x
}

#[inline]
pub fn union<A: Clone, B, S: Step<Vec<A>, Vec<B>>>(cx: &Cx, ps: &[S], l: Vec<A>) -> Result<Vec<B>, Error> {
    let mut out = Vec::new();
    for p in ps {
        out.extend(p.call(cx, l.clone())?);
    }
    Ok(out)
}

/// The first result of `ps` on `l` that is not empty and differs from `l`, else `l`; without
/// `ps`, the empty list.
#[inline]
pub fn first<A: Clone, E: Eq<A>, S: Step<Vec<A>, Vec<A>>>(cx: &Cx, eq: &E, ps: &[S], l: Vec<A>) -> Result<Vec<A>, Error> {
    if ps.is_empty() {
        return Ok(Vec::new());
    }
    for p in ps {
        let out = p.call(cx, l.clone())?;
        if !out.is_empty() && eq_list(cx, eq, &out, &l)? == 0 {
            return Ok(out);
        }
    }
    Ok(l)
}

/// `p` on `x` where `c` holds for it, else `q`.
#[inline]
pub fn if_then<A, C: Cond<A>>(cx: &Cx, c: &C, p: TailParam<A>, q: TailParam<A>, x: A) -> Result<Tail<A>, Error> {
    // A local of its own: `&x` escapes into the condition's code, which keeps the whole
    // argument list in memory where `x` is part of it.
    let x = x;
    match c.holds(cx, &x)? {
        true => Ok(p.on(x)),
        false => Ok(q.on(x)),
    }
}

#[inline]
pub fn same<A, E: Eq<A>>(cx: &Cx, eq: &E, r: Option<&A>, x: Option<&A>) -> Result<u64, Error> {
    match (r, x) {
        (Some(r), Some(x)) => eq.eq(cx, r, x),
        _ => Ok(0),
    }
}
