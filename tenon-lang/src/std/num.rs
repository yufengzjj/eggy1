//! The Rust of the module `num`.

use crate::{Cx, Error};

/// The Rust trait of `eq` (`num.tn`): `eq` is `==`.
pub trait Eq<A> {
    fn eq(&self, cx: &Cx, x: &A, y: &A) -> Result<u64, Error>;
}

/// The Rust trait of `ord`: `lt` is `<`.
pub trait Ord<A> {
    fn lt(&self, cx: &Cx, x: &A, y: &A) -> Result<u64, Error>;
}

/// The Rust trait of `arith`: `+ - * /`.
pub trait Arith<A> {
    fn add(&self, cx: &Cx, x: &A, y: &A) -> Result<A, Error>;
    fn sub(&self, cx: &Cx, x: &A, y: &A) -> Result<A, Error>;
    fn mul(&self, cx: &Cx, x: &A, y: &A) -> Result<A, Error>;
    fn div(&self, cx: &Cx, x: &A, y: &A) -> Result<A, Error>;
}

/// The value of `inf`, the number greater than every other, which arithmetic takes as
/// +infinity.
pub const INF: u64 = u64::MAX;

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

pub fn eq_text(x: &str, y: &str) -> bool {
    x == y
}

pub fn less_text(x: &str, y: &str) -> bool {
    x.as_bytes() < y.as_bytes()
}

#[inline]
pub fn eq_list<A, E: Eq<A>>(cx: &Cx, eq: &E, x: &[A], y: &[A]) -> Result<u64, Error> {
    if x.len() != y.len() {
        return Ok(0);
    }
    for (a, b) in x.iter().zip(y) {
        if eq.eq(cx, a, b)? == 0 {
            return Ok(0);
        }
    }
    Ok(1)
}

#[inline]
pub fn eq_opt<A, E: Eq<A>>(cx: &Cx, eq: &E, x: Option<&A>, y: Option<&A>) -> Result<u64, Error> {
    match (x, y) {
        (None, None) => Ok(1),
        (Some(x), Some(y)) => eq.eq(cx, x, y),
        _ => Ok(0),
    }
}
