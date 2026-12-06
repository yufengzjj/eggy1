//! The Rust functions the items of the language's modules declare by `(rust ...)` and `@rust`,
//! generic where the item is: the code the language registers for them calls them at `Value`,
//! and code compiled to Rust calls them at its own types.

/// The module `num`.
pub mod num {
    use super::super::error::Error;
    use super::super::eval::Cx;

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
}

/// The module `io`.
pub mod io {
    use super::super::error::Error;
    use super::super::eval::Cx;
    use super::super::rep::Apply;
    use std::sync::Arc;

    /// The Rust trait of `show` (`io.tn`).
    pub trait Show<A> {
        fn show(&self, cx: &Cx, x: &A) -> Result<Arc<str>, Error>;
    }

    use super::num::INF;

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
}

/// The module `pipe`.
pub mod pipe {
    use super::super::error::Error;
    use super::super::eval::Cx;
    use super::super::step::{Cond, Step, Tail, TailParam};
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
}

/// The module `list`.
pub mod list {
    use super::super::error::Error;
    use super::super::eval::Cx;
    use super::super::step::{Cond, Step};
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
}

/// The module `time`.
pub mod time {
    pub fn clock() -> u64 {
        clock_ns() / 1_000_000
    }

    /// Nanoseconds since the process first read the clock.
    pub fn clock_ns() -> u64 {
        static EPOCH: std::sync::LazyLock<std::time::Instant> = std::sync::LazyLock::new(std::time::Instant::now);
        EPOCH.elapsed().as_nanos() as u64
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

    /// `f` as a program's run: its output going where `options` say, the calls no deeper than
    /// its `max_depth`.
    pub fn run<R>(options: &Options, f: impl FnOnce(&Cx) -> Result<R, Error>) -> Result<R, Error> {
        super::super::eval::with_output(options.output.clone(), || {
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
    /// term as written, which the error past the depth's limit names; `id` tells it apart in
    /// memo keys (`Step::id`).
    pub trait Func<A, B> {
        fn call(&self, cx: &Cx, x: A) -> Result<B, Error>;
        fn freeze(&self) -> FnVal<A, B>;
        fn name(&self) -> &'static str;
        fn id(&self) -> Option<u64>;
    }

    /// A function value: a function of the run's context and its parameters (a tuple where it
    /// takes several), its name and its number (`Func::id`).
    pub struct FnVal<A, B>(Rc<dyn Fn(&Cx, A) -> Result<B, Error>>, &'static str, Option<u64>);

    impl<A, B> FnVal<A, B> {
        #[inline]
        pub fn new(name: &'static str, id: Option<u64>, f: impl Fn(&Cx, A) -> Result<B, Error> + 'static) -> FnVal<A, B> {
            FnVal(Rc::new(f), name, id)
        }
    }

    impl<A, B> Clone for FnVal<A, B> {
        #[inline]
        fn clone(&self) -> Self {
            FnVal(self.0.clone(), self.1, self.2)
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
        #[inline]
        fn id(&self) -> Option<u64> {
            self.2
        }
    }

    /// A function argument run in the run it is written in: its name, its number, its code
    /// (`call`) and the maker of its function value (`freeze`).
    pub struct Frozen<F, G>(pub &'static str, pub Option<u64>, pub F, pub G);

    impl<A, B, F: Fn(&Cx, A) -> Result<B, Error>, G: Fn() -> FnVal<A, B>> Func<A, B> for Frozen<F, G> {
        #[inline]
        fn call(&self, cx: &Cx, x: A) -> Result<B, Error> {
            (self.2)(cx, x)
        }
        #[inline]
        fn freeze(&self) -> FnVal<A, B> {
            (self.3)()
        }
        #[inline]
        fn name(&self) -> &'static str {
            self.0
        }
        #[inline]
        fn id(&self) -> Option<u64> {
            self.1
        }
    }

    /// The function parameter of a `def` that calls itself in tail position giving it new
    /// arguments: the caller's argument, or one such a call made, which keeps what it reads.
    pub enum FnArg<'a, A, B> {
        Given(&'a dyn Func<A, B>),
        Made(FnVal<A, B>),
    }

    impl<A, B> Func<A, B> for FnArg<'_, A, B> {
        #[inline]
        fn call(&self, cx: &Cx, x: A) -> Result<B, Error> {
            match self {
                FnArg::Given(f) => f.call(cx, x),
                FnArg::Made(f) => f.call(cx, x),
            }
        }
        fn freeze(&self) -> FnVal<A, B> {
            match self {
                FnArg::Given(f) => f.freeze(),
                FnArg::Made(f) => f.clone(),
            }
        }
        fn name(&self) -> &'static str {
            match self {
                FnArg::Given(f) => f.name(),
                FnArg::Made(f) => f.name(),
            }
        }
        fn id(&self) -> Option<u64> {
            match self {
                FnArg::Given(f) => f.id(),
                FnArg::Made(f) => f.id(),
            }
        }
    }

    /// A function of the run's context as a `Step`, and its number (`Step::id`).
    pub struct StepFn<F>(pub F, pub Option<u64>);

    impl<A, B, F: Fn(&Cx, A) -> Result<B, Error>> Step<A, B> for StepFn<F> {
        #[inline]
        fn call(&self, cx: &Cx, x: A) -> Result<B, Error> {
            (self.0)(cx, x)
        }
        fn id(&self, _: &Cx) -> Option<u64> {
            self.1
        }
        fn name(&self, _: &Cx) -> String {
            "step".into()
        }
    }

    /// A step that gives a word is also a condition: it holds where the word is not 0. The host
    /// function's parameter type picks which one a call passes.
    impl<A: Clone, B: Word, F: Fn(&Cx, A) -> Result<B, Error>> Cond<A> for StepFn<F> {
        #[inline]
        fn holds(&self, cx: &Cx, x: &A) -> Result<bool, Error> {
            Ok((self.0)(cx, x.clone())?.word() != 0)
        }
        fn id(&self, _: &Cx) -> Option<u64> {
            self.1
        }
        fn name(&self, _: &Cx) -> String {
            "condition".into()
        }
    }

    /// The call of a host function `f` on `args` (a tuple), its context given first where it
    /// takes one (`WithCx`), else left out (`NoCx`).
    #[inline(always)]
    pub fn host<M, Args, F: Host<M, Args>>(cx: &Cx, f: F, args: Args) -> F::Out {
        f.host(cx, args)
    }

    /// A function of Rust callable on a tuple of arguments, with or without the context first.
    pub trait Host<M, Args> {
        type Out;
        fn host(&self, cx: &Cx, args: Args) -> Self::Out;
    }

    pub struct WithCx;
    pub struct NoCx;

    macro_rules! hosts {
        ($(($($a:ident $k:tt),*)),*) => {$(
            impl<F, R, $($a),*> Host<WithCx, ($($a,)*)> for F where F: Fn(&Cx, $($a),*) -> R {
                type Out = R;
                #[inline(always)]
                #[allow(unused_variables)]
                fn host(&self, cx: &Cx, args: ($($a,)*)) -> R {
                    self(cx, $(args.$k),*)
                }
            }
            impl<F, R, $($a),*> Host<NoCx, ($($a,)*)> for F where F: Fn($($a),*) -> R {
                type Out = R;
                #[inline(always)]
                #[allow(unused_variables)]
                fn host(&self, _: &Cx, args: ($($a,)*)) -> R {
                    self($(args.$k),*)
                }
            }
        )*};
    }

    hosts!(
        (),
        (A0 0),
        (A0 0, A1 1),
        (A0 0, A1 1, A2 2),
        (A0 0, A1 1, A2 2, A3 3),
        (A0 0, A1 1, A2 2, A3 3, A4 4),
        (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5),
        (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6),
        (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7),
        (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8),
        (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9),
        (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9, A10 10),
        (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9, A10 10, A11 11),
        (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9, A10 10, A11 11, A12 12),
        (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9, A10 10, A11 11, A12 12, A13 13),
        (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9, A10 10, A11 11, A12 12, A13 13, A14 14),
        (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9, A10 10, A11 11, A12 12, A13 13, A14 14, A15 15),
        (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9, A10 10, A11 11, A12 12, A13 13, A14 14, A15 15, A16 16),
        (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9, A10 10, A11 11, A12 12, A13 13, A14 14, A15 15, A16 16, A17 17),
        (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9, A10 10, A11 11, A12 12, A13 13, A14 14, A15 15, A16 16, A17 17, A18 18),
        (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9, A10 10, A11 11, A12 12, A13 13, A14 14, A15 15, A16 16, A17 17, A18 18, A19 19)
    );

    /// Structural equality of compiled values, as `==` compares where the check finds it
    /// structural: a foreign value by `Foreign::same`, a function value never equal.
    pub trait Same {
        fn same(&self, o: &Self) -> bool;
    }

    impl<T: super::super::value::Foreign> Same for T {
        #[inline]
        fn same(&self, o: &T) -> bool {
            super::super::value::Foreign::same(self, o)
        }
    }

    impl Same for u64 {
        #[inline]
        fn same(&self, o: &u64) -> bool {
            self == o
        }
    }

    impl Same for Arc<str> {
        #[inline]
        fn same(&self, o: &Arc<str>) -> bool {
            self == o
        }
    }

    impl Same for () {
        #[inline]
        fn same(&self, _: &()) -> bool {
            true
        }
    }

    impl<T: Same> Same for Vec<T> {
        fn same(&self, o: &Vec<T>) -> bool {
            self.len() == o.len() && self.iter().zip(o).all(|(a, b)| a.same(b))
        }
    }

    impl<T: Same> Same for Option<T> {
        fn same(&self, o: &Option<T>) -> bool {
            match (self, o) {
                (Some(a), Some(b)) => a.same(b),
                (a, b) => a.is_none() && b.is_none(),
            }
        }
    }

    impl<T: Same> Same for Rc<T> {
        #[inline]
        fn same(&self, o: &Rc<T>) -> bool {
            (**self).same(o)
        }
    }

    impl<A, B> Same for FnVal<A, B> {
        fn same(&self, _: &FnVal<A, B>) -> bool {
            false
        }
    }

    macro_rules! same_tuples {
        ($(($($a:ident $k:tt),*)),*) => {$(
            impl<$($a: Same),*> Same for ($($a,)*) {
                fn same(&self, o: &Self) -> bool {
                    $(self.$k.same(&o.$k))&&*
                }
            }
        )*};
    }

    same_tuples!(
        (A0 0, A1 1),
        (A0 0, A1 1, A2 2),
        (A0 0, A1 1, A2 2, A3 3),
        (A0 0, A1 1, A2 2, A3 3, A4 4),
        (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5),
        (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6),
        (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7),
        (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8),
        (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9),
        (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9, A10 10),
        (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9, A10 10, A11 11)
    );

    /// A host function's result: `ok` gives a `Result`'s as it is and makes any other value one.
    pub struct Wrap<T>(pub T);

    impl<T> Wrap<Result<T, Error>> {
        #[inline(always)]
        pub fn ok(self) -> Result<T, Error> {
            self.0
        }
    }

    /// `Wrap::ok` for a result that is no `Result`.
    pub trait Plain {
        type T;
        fn ok(self) -> Result<Self::T, Error>;
    }

    impl<T> Plain for Wrap<T> {
        type T = T;
        #[inline(always)]
        fn ok(self) -> Result<T, Error> {
            Ok(self.0)
        }
    }

    /// A value parameter of a host function made of the compiled value `x` of type `T`: the
    /// value, a reference to it, a number as the Rust number type the function takes, a text as
    /// `&str` or `String`, a list as a slice, an option of a reference.
    pub trait Pass<'a, T>: Sized {
        fn pass(x: &'a T) -> Self;
    }

    impl<'a, T: Clone> Pass<'a, T> for T {
        #[inline(always)]
        fn pass(x: &'a T) -> T {
            x.clone()
        }
    }

    impl<'a, T> Pass<'a, T> for &'a T {
        #[inline(always)]
        fn pass(x: &'a T) -> &'a T {
            x
        }
    }

    macro_rules! pass_words {
        ($($t:ty),*) => {$(
            impl<'a> Pass<'a, u64> for $t {
                #[inline(always)]
                fn pass(x: &'a u64) -> $t {
                    <$t as Word>::from_word(*x)
                }
            }
            impl<'a> Pass<'a, Option<u64>> for Option<$t> {
                #[inline(always)]
                fn pass(x: &'a Option<u64>) -> Option<$t> {
                    x.map(<$t as Word>::from_word)
                }
            }
            impl<'a> Pass<'a, Vec<u64>> for Vec<$t> {
                #[inline(always)]
                fn pass(x: &'a Vec<u64>) -> Vec<$t> {
                    x.iter().map(|n| <$t as Word>::from_word(*n)).collect()
                }
            }
        )*};
    }

    pass_words!(usize, u32, bool);

    impl<'a> Pass<'a, Arc<str>> for &'a str {
        #[inline(always)]
        fn pass(x: &'a Arc<str>) -> &'a str {
            x
        }
    }

    impl<'a> Pass<'a, Arc<str>> for String {
        #[inline(always)]
        fn pass(x: &'a Arc<str>) -> String {
            x.to_string()
        }
    }

    impl<'a, T> Pass<'a, Vec<T>> for &'a [T] {
        #[inline(always)]
        fn pass(x: &'a Vec<T>) -> &'a [T] {
            x
        }
    }

    impl<'a, T> Pass<'a, Option<T>> for Option<&'a T> {
        #[inline(always)]
        fn pass(x: &'a Option<T>) -> Option<&'a T> {
            x.as_ref()
        }
    }

    /// The compiled value of type `T` a host function's result `self` stands for.
    pub trait Back<T> {
        fn back(self) -> T;
    }

    impl<T> Back<T> for T {
        #[inline(always)]
        fn back(self) -> T {
            self
        }
    }

    macro_rules! back_words {
        ($($t:ty),*) => {$(
            impl Back<u64> for $t {
                #[inline(always)]
                fn back(self) -> u64 {
                    Word::word(self)
                }
            }
            impl Back<Option<u64>> for Option<$t> {
                #[inline(always)]
                fn back(self) -> Option<u64> {
                    self.map(Word::word)
                }
            }
            impl Back<Vec<u64>> for Vec<$t> {
                #[inline(always)]
                fn back(self) -> Vec<u64> {
                    self.into_iter().map(Word::word).collect()
                }
            }
        )*};
    }

    back_words!(usize, u32, bool);

    impl Back<Arc<str>> for String {
        #[inline(always)]
        fn back(self) -> Arc<str> {
            self.into()
        }
    }

    /// The cell of a global variable of compiled code holding a number: the number, and whether
    /// the variable holds one, which only hosts read (`Global::word`).
    pub struct WordCell {
        value: std::cell::Cell<u64>,
        bound: std::cell::Cell<bool>,
    }

    impl WordCell {
        #[allow(clippy::new_without_default)]
        pub const fn new() -> WordCell {
            WordCell { value: std::cell::Cell::new(0), bound: std::cell::Cell::new(false) }
        }

        #[inline(always)]
        pub fn get(&self) -> u64 {
            self.value.get()
        }

        #[inline(always)]
        pub fn set(&self, v: u64) {
            self.value.set(v);
            self.bound.set(true);
        }

        /// The number it holds, `None` where it holds none.
        #[inline]
        pub fn held(&self) -> Option<u64> {
            self.bound.get().then(|| self.value.get())
        }

        /// Puts back what `held` gave.
        #[inline]
        pub fn put(&self, v: Option<u64>) {
            self.value.set(v.unwrap_or(0));
            self.bound.set(v.is_some());
        }
    }

    /// The global variable `i` of compiled code holding a number in the cell `cell`, as hosts
    /// read it (`Start::global`).
    pub const fn global(i: usize, cell: &'static std::thread::LocalKey<WordCell>) -> super::super::registry::Global {
        super::super::registry::Global::compiled(i, cell)
    }

    /// The global variable `i` of compiled code of any type without function values, read as a
    /// value by `read` and bound to one by `bind` (`Start::global`).
    pub const fn global_value(i: usize, read: fn() -> super::super::eval::Value, bind: fn(super::super::eval::Value)) -> super::super::registry::Global {
        super::super::registry::Global::compiled_value(i, read, bind)
    }

    /// A compiled value as a run in process holds it, and back: what `Global` reads and
    /// binds of a global variable of compiled code.
    pub trait Conv: Sized {
        fn value(&self) -> super::super::eval::Value;
        fn of(v: &super::super::eval::Value) -> Self;
    }

    impl Conv for u64 {
        fn value(&self) -> super::super::eval::Value {
            super::super::eval::Value::Word(*self)
        }
        fn of(v: &super::super::eval::Value) -> u64 {
            super::super::rep::word(v)
        }
    }

    impl Conv for Arc<str> {
        fn value(&self) -> super::super::eval::Value {
            super::super::eval::Value::Str(self.clone())
        }
        fn of(v: &super::super::eval::Value) -> Arc<str> {
            <Arc<str> as super::super::rep::Rep>::from_value(v)
        }
    }

    impl Conv for () {
        fn value(&self) -> super::super::eval::Value {
            super::super::eval::Value::Nothing
        }
        fn of(_: &super::super::eval::Value) {}
    }

    impl<T: super::super::value::Foreign + Clone> Conv for T {
        fn value(&self) -> super::super::eval::Value {
            super::super::rep::Rep::into_value(self.clone())
        }
        fn of(v: &super::super::eval::Value) -> T {
            super::super::rep::Rep::from_value(v)
        }
    }

    impl<T: Conv> Conv for Vec<T> {
        fn value(&self) -> super::super::eval::Value {
            super::super::eval::Value::Seq(self.iter().map(Conv::value).collect())
        }
        fn of(v: &super::super::eval::Value) -> Vec<T> {
            v.elems().iter().map(T::of).collect()
        }
    }

    impl<T: Conv> Conv for Option<T> {
        fn value(&self) -> super::super::eval::Value {
            super::super::eval::Value::opt(self.as_ref().map(Conv::value))
        }
        fn of(v: &super::super::eval::Value) -> Option<T> {
            v.as_some().map(T::of)
        }
    }

    impl<T: Conv> Conv for Rc<T> {
        fn value(&self) -> super::super::eval::Value {
            (**self).value()
        }
        fn of(v: &super::super::eval::Value) -> Rc<T> {
            Rc::new(T::of(v))
        }
    }

    macro_rules! conv_tuples {
        ($(($($a:ident $k:tt),*)),*) => {$(
            impl<$($a: Conv),*> Conv for ($($a,)*) {
                fn value(&self) -> super::super::eval::Value {
                    super::super::eval::Value::Tuple(Rc::from([$(self.$k.value()),*]))
                }
                fn of(v: &super::super::eval::Value) -> Self {
                    match v {
                        super::super::eval::Value::Tuple(vs) => ($($a::of(&vs[$k]),)*),
                        _ => unreachable!("a tuple, which the check gives"),
                    }
                }
            }
        )*};
    }

    conv_tuples!(
        (A0 0, A1 1),
        (A0 0, A1 1, A2 2),
        (A0 0, A1 1, A2 2, A3 3),
        (A0 0, A1 1, A2 2, A3 3, A4 4),
        (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5),
        (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6),
        (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7),
        (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8),
        (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9),
        (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9, A10 10),
        (A0 0, A1 1, A2 2, A3 3, A4 4, A5 5, A6 6, A7 7, A8 8, A9 9, A10 10, A11 11)
    );

    /// The value of a sum's tag `name` carrying `carried` (`Conv` of a compiled sum).
    pub fn sum_value(name: &str, carried: Option<super::super::eval::Value>) -> super::super::eval::Value {
        super::super::eval::Value::Sum(super::super::sums::tag_id(name), carried.map(Rc::new))
    }

    /// The tag of the value of a sum `v` and the value it carries.
    pub fn sum_parts(v: &super::super::eval::Value) -> (Arc<str>, Option<&super::super::eval::Value>) {
        match v {
            super::super::eval::Value::Sum(t, c) => (super::super::sums::tag_name(*t), c.as_deref()),
            _ => unreachable!("a value of a sum, which the check gives"),
        }
    }

    /// Runs the `on_start` of each library installed, the global variables hosts read being
    /// `globals`, by full name.
    pub fn start(globals: &'static [(&'static str, super::super::registry::Global)]) {
        super::super::registry::start_compiled(globals);
    }

    /// The scopes of the global variables of compiled code: a binding keeps the value it hides
    /// for the innermost scope (`keeps`, `keep`), which puts it back when it ends.
    pub mod scope {
        use std::cell::{Cell, RefCell};

        type Saved = (u32, usize, Box<dyn FnOnce()>);

        thread_local! {
            static DEPTH: Cell<u32> = const { Cell::new(0) };
            /// The depth of the scope of the last value kept, 0 for none.
            static TOP: Cell<u32> = const { Cell::new(0) };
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
            #[inline]
            fn drop(&mut self) {
                DEPTH.with(|d| d.set(self.0 - 1));
                if TOP.with(Cell::get) >= self.0 {
                    put_back(self.0);
                }
            }
        }

        /// Puts back the values the scope at depth `d` and those inside it kept.
        #[cold]
        fn put_back(d: u32) {
            while let Some((_, _, back)) = SAVED.with(|s| s.borrow_mut().pop_if(|e| e.0 >= d)) {
                back();
            }
            settle_top();
        }

        fn settle_top() {
            TOP.with(|t| t.set(SAVED.with(|s| s.borrow().last().map_or(0, |e| e.0))));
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
                settle_top();
            }
        }

        /// Whether a binding of the variable `g` now has to keep the value it hides: inside a
        /// scope that has not kept one of it.
        #[inline]
        pub fn keeps(g: usize) -> bool {
            let d = DEPTH.with(Cell::get);
            d > 0 && (TOP.with(Cell::get) < d || !SAVED.with(|s| s.borrow().iter().rev().take_while(|e| e.0 == d).any(|e| e.1 == g)))
        }

        /// Keeps `back`, which puts back the value of the variable `g`, for the innermost scope.
        pub fn keep(g: usize, back: Box<dyn FnOnce()>) {
            let d = DEPTH.with(Cell::get);
            SAVED.with(|s| s.borrow_mut().push((d, g, back)));
            TOP.with(|t| t.set(d));
        }

        /// Binds the variable `g` holding a number in `cell` to `v` in the innermost scope.
        pub fn set_word(g: usize, cell: &'static std::thread::LocalKey<super::WordCell>, v: u64) {
            if keeps(g) {
                let old = cell.with(super::WordCell::held);
                keep(g, Box::new(move || cell.with(|c| c.put(old))));
            }
            cell.with(|c| c.set(v));
        }
    }
}
