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

/// The Rust trait of `number`: `bits`, `value` (`float_value`) and `kind`.
pub trait Number<A> {
    fn bits(&self, cx: &Cx, x: &A) -> Result<u64, Error>;
    fn value(&self, cx: &Cx, x: &A) -> Result<f64, Error>;
    fn kind(&self, cx: &Cx, x: &A) -> Result<u64, Error>;
}

/// The `kind` of a type without a sign.
pub const UNSIGNED: u64 = 0;
/// The `kind` of a type with a sign.
pub const SIGNED: u64 = 1;
/// The `kind` of a float type.
pub const FLOAT: u64 = 2;

/// A number as the Rust type a conversion casts from, by its kind.
pub enum Wide {
    Unsigned(u64),
    Signed(i64),
    Float(f64),
}

#[inline]
pub fn wide<A, N: Number<A>>(cx: &Cx, n: &N, x: &A) -> Result<Wide, Error> {
    Ok(match n.kind(cx, x)? {
        UNSIGNED => Wide::Unsigned(n.bits(cx, x)?),
        SIGNED => Wide::Signed(n.bits(cx, x)? as i64),
        _ => Wide::Float(n.value(cx, x)?),
    })
}

#[inline]
pub fn bits_num(x: u64) -> u64 {
    x
}

#[inline]
pub fn value_num(x: u64) -> f64 {
    x as f64
}

#[inline]
pub fn kind_num(_: u64) -> u64 {
    UNSIGNED
}

/// Rust's `as` from the `u64`, `i64` or `f64` that `x` is.
#[inline]
pub fn to_num<A, N: Number<A>>(cx: &Cx, n: &N, x: A) -> Result<u64, Error> {
    Ok(match wide(cx, n, &x)? {
        Wide::Unsigned(v) => v,
        Wide::Signed(v) => v as u64,
        Wide::Float(v) => v as u64,
    })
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
