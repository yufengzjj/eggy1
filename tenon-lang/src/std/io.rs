//! The Rust of the module `io`.

use super::num::INF;
use crate::{Apply, Cx, Error};
use std::sync::Arc;

/// The Rust trait of `show` (`io.tn`).
pub trait Show<A> {
    fn show(&self, cx: &Cx, x: &A) -> Result<Arc<str>, Error>;
}

/// The text of a string literal.
pub fn of_literal(s: &str) -> Arc<str> {
    s.into()
}

pub fn show_num(x: u64) -> Arc<str> {
    match x {
        INF => "inf".into(),
        n => n.to_string().into(),
    }
}

pub fn show_text(x: Arc<str>) -> Arc<str> {
    x
}

#[inline]
pub fn show_list<A, E: Show<A>>(cx: &Cx, show: &E, x: &[A]) -> Result<Arc<str>, Error> {
    let shown = x.iter().map(|v| show.show(cx, v)).collect::<Result<Vec<_>, _>>()?;
    Ok(format!("[{}]", shown.join(", ")).into())
}

#[inline]
pub fn show_opt<A, E: Show<A>>(cx: &Cx, show: &E, x: Option<&A>) -> Result<Arc<str>, Error> {
    x.map_or_else(|| Ok("none".into()), |v| show.show(cx, v))
}

/// Evaluates each argument's `show`, then writes them, separated by spaces, and a newline
/// to the run's output channel.
pub fn print(cx: &Cx, xs: &[&dyn Apply<Arc<str>>]) -> Result<(), Error> {
    let shown = xs.iter().map(|x| x.apply(cx, 0)).collect::<Result<Vec<_>, _>>()?;
    if let Some(e) = cx.failed() {
        return Err(e);
    }
    cx.output(&format!("{}\n", shown.join(" ")));
    Ok(())
}

/// Nothing when `c` holds; else the error `msg`.
pub fn assert(c: bool, msg: &str) -> Result<(), Error> {
    match c {
        true => Ok(()),
        false => Err(Error::new(msg)),
    }
}
