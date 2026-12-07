//! The Rust of std's `f64`: the operators of `num.tn`'s implementations, `show` of `io.tn`'s, and
//! the module `f64`.

use std::sync::Arc;

/// As IEEE 754 compares: `NaN` equal to nothing, `0.0` to `-0.0`.
#[inline]
pub fn eq(x: f64, y: f64) -> bool {
    x == y
}

/// As IEEE 754 compares: 0 where either is `NaN`.
#[inline]
pub fn less(x: f64, y: f64) -> bool {
    x < y
}

/// As IEEE 754 compares: 0 where either is `NaN`.
#[inline]
pub fn le(x: f64, y: f64) -> bool {
    x <= y
}

#[inline]
pub fn add(x: f64, y: f64) -> f64 {
    x + y
}

#[inline]
pub fn sub(x: f64, y: f64) -> f64 {
    x - y
}

#[inline]
pub fn mul(x: f64, y: f64) -> f64 {
    x * y
}

/// A 0 divisor gives an infinity, or `NaN` for `0.0 / 0.0`.
#[inline]
pub fn div(x: f64, y: f64) -> f64 {
    x / y
}

#[inline]
pub fn neg(x: f64) -> f64 {
    -x
}

/// The shortest text that reads back as `x` (Rust's `{:?}`), with `.0` before an exponent where
/// the digits have no point (`1.0e20`), so it reads as a float literal; `inf`, `-inf`, `nan`.
pub fn show(x: f64) -> Arc<str> {
    if x.is_nan() {
        return "nan".into();
    }
    let t = format!("{x:?}");
    match t.split_once('e') {
        Some((m, e)) if !m.contains('.') => format!("{m}.0e{e}").into(),
        _ => t.into(),
    }
}

pub fn inf() -> f64 {
    f64::INFINITY
}

pub fn nan() -> f64 {
    f64::NAN
}

/// The nearest `f64`.
pub fn float(n: u64) -> f64 {
    n as f64
}

/// Rust's `as`: saturating, `NaN` and negatives 0, +infinity and past `u64` the largest number.
fn num(x: f64) -> u64 {
    x as u64
}

/// Toward 0, saturating.
pub fn trunc(x: f64) -> u64 {
    num(x)
}

/// To the nearest, halves away from 0, saturating.
pub fn round(x: f64) -> u64 {
    num(x.round())
}

pub fn floor(x: f64) -> f64 {
    x.floor()
}

pub fn ceil(x: f64) -> f64 {
    x.ceil()
}
