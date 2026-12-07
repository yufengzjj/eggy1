//! The Rust of std's integer types other than `num`, a module each (`int::i32`): the operators of
//! their implementations in `num.tn`, `show` of `io.tn`'s, their literals, `number` and the
//! conversion to the type.

macro_rules! int_module {
    ($t:ident, $signed:expr) => {
        pub mod $t {
            use crate::std::num::{Number, Wide, wide};
            use crate::{Cx, Error};
            use std::sync::Arc;

            #[inline]
            pub fn eq(x: $t, y: $t) -> bool {
                x == y
            }

            #[inline]
            pub fn lt(x: $t, y: $t) -> bool {
                x < y
            }

            #[inline]
            pub fn le(x: $t, y: $t) -> bool {
                x <= y
            }

            #[inline]
            pub fn add(x: $t, y: $t) -> $t {
                x.wrapping_add(y)
            }

            #[inline]
            pub fn sub(x: $t, y: $t) -> $t {
                x.wrapping_sub(y)
            }

            #[inline]
            pub fn mul(x: $t, y: $t) -> $t {
                x.wrapping_mul(y)
            }

            /// Toward 0; all ones for a 0 divisor, and the least value divided by -1 is itself.
            #[inline]
            pub fn div(x: $t, y: $t) -> $t {
                match y {
                    0 => !0,
                    _ => x.wrapping_div(y),
                }
            }

            #[inline]
            pub fn neg(x: $t) -> $t {
                x.wrapping_neg()
            }

            pub fn show(x: $t) -> Arc<str> {
                x.to_string().into()
            }

            /// The digits of a literal, decimal or hex after `0x`, as their bit pattern in the
            /// width; an error from `2^width` on.
            pub fn literal(digits: &str) -> Result<$t, Error> {
                let v = match digits.strip_prefix("0x") {
                    Some(h) => u64::from_str_radix(h, 16),
                    None => digits.parse(),
                };
                let max = u64::MAX >> (64 - <$t>::BITS);
                match v {
                    Ok(v) if v <= max => Ok(v as $t),
                    _ => Err(Error::new(format!("number too large; {} literals are at most {max}", stringify!($t)))),
                }
            }

            /// Sign-extended where the type has a sign.
            #[inline]
            pub fn bits(x: $t) -> u64 {
                x as u64
            }

            #[inline]
            pub fn value(x: $t) -> f64 {
                x as f64
            }

            #[inline]
            pub fn kind(_: $t) -> u64 {
                match $signed {
                    true => crate::std::num::SIGNED,
                    false => crate::std::num::UNSIGNED,
                }
            }

            /// Rust's `as` from the `u64`, `i64` or `f64` that `x` is.
            #[inline]
            pub fn to<A, N: Number<A>>(cx: &Cx, n: &N, x: A) -> Result<$t, Error> {
                Ok(match wide(cx, n, &x)? {
                    Wide::Unsigned(v) => v as $t,
                    Wide::Signed(v) => v as $t,
                    Wide::Float(v) => v as $t,
                })
            }
        }
    };
}

int_module!(u8, false);
int_module!(u16, false);
int_module!(u32, false);
int_module!(i8, true);
int_module!(i16, true);
int_module!(i32, true);
int_module!(i64, true);
