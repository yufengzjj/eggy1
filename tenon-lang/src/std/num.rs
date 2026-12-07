//! The Rust of the module `num`.

use crate::{Cx, Error};

/// The Rust trait of `eq` (`num.tn`): `eq` is `==`.
pub trait Eq<A> {
    fn eq(&self, cx: &Cx, x: &A, y: &A) -> Result<u64, Error>;
}

/// The Rust trait of `ord`: `lt` is `<`, `le` is `<=`.
pub trait Ord<A> {
    fn lt(&self, cx: &Cx, x: &A, y: &A) -> Result<u64, Error>;
    fn le(&self, cx: &Cx, x: &A, y: &A) -> Result<u64, Error>;
}

/// The Rust trait of `arith`: `+ - * /` and the prefix `-`.
pub trait Arith<A> {
    fn add(&self, cx: &Cx, x: &A, y: &A) -> Result<A, Error>;
    fn sub(&self, cx: &Cx, x: &A, y: &A) -> Result<A, Error>;
    fn mul(&self, cx: &Cx, x: &A, y: &A) -> Result<A, Error>;
    fn div(&self, cx: &Cx, x: &A, y: &A) -> Result<A, Error>;
    fn neg(&self, cx: &Cx, x: &A) -> Result<A, Error>;
}

#[inline]
pub fn eq_num(x: u64, y: u64) -> bool {
    x == y
}

#[inline]
pub fn less_num(x: u64, y: u64) -> bool {
    x < y
}

#[inline]
pub fn le_num(x: u64, y: u64) -> bool {
    x <= y
}

#[inline]
pub fn add(a: u64, b: u64) -> u64 {
    a.wrapping_add(b)
}

#[inline]
pub fn sub(a: u64, b: u64) -> u64 {
    a.wrapping_sub(b)
}

#[inline]
pub fn mul(a: u64, b: u64) -> u64 {
    a.wrapping_mul(b)
}

/// The largest number for a 0 divisor.
#[inline]
pub fn div(a: u64, b: u64) -> u64 {
    a.checked_div(b).unwrap_or(u64::MAX)
}

#[inline]
pub fn neg(a: u64) -> u64 {
    a.wrapping_neg()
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

pub fn le_text(x: &str, y: &str) -> bool {
    x.as_bytes() <= y.as_bytes()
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
