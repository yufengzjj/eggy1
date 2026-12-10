//! A library that knows nothing of Tenon, which `tests/plain/plain.tn` declares for programs
//! compiled by `tenonc build`.

pub fn add(a: u64, b: u64) -> u64 {
    a.wrapping_add(b)
}

pub fn is_even(n: u64) -> bool {
    n % 2 == 0
}

pub fn vowels(s: &str) -> usize {
    s.chars().filter(|c| "aeiou".contains(*c)).count()
}

pub fn greet(name: &str) -> String {
    format!("hello, {name}")
}

pub fn shout(s: String) -> String {
    s.to_uppercase()
}

pub fn upto(n: u64) -> Vec<u64> {
    (1..=n).collect()
}

pub fn sum(xs: &[u64]) -> u64 {
    xs.iter().sum()
}

pub fn first_over(k: u64, xs: &[u64]) -> Option<u64> {
    xs.iter().copied().find(|x| *x > k)
}

pub fn diff(a: i64, b: i64) -> i64 {
    a - b
}

pub fn half(x: f64) -> f64 {
    x / 2.0
}

pub mod words {
    pub fn count(s: &str) -> usize {
        s.split_whitespace().count()
    }
}

pub fn parse(s: &str) -> Result<u64, std::num::ParseIntError> {
    s.parse()
}

pub struct Odd(pub u64);

impl std::fmt::Display for Odd {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "{} is odd", self.0)
    }
}

pub fn check_even(n: u64) -> Result<(), Odd> {
    match n % 2 {
        0 => Ok(()),
        _ => Err(Odd(n)),
    }
}

pub mod nums {
    pub fn mid(a: u8, b: u8) -> u8 {
        ((a as u16 + b as u16) / 2) as u8
    }

    pub fn swap(x: u16) -> u16 {
        x.swap_bytes()
    }

    pub fn ones(x: u32) -> u32 {
        x.count_ones()
    }

    pub fn neg(x: i8) -> i8 {
        x.wrapping_neg()
    }

    pub fn widen(x: i16) -> i32 {
        x as i32 * 1000
    }

    pub fn total(xs: &[i32]) -> i64 {
        xs.iter().map(|x| *x as i64).sum()
    }

    pub fn smallest(xs: &[i64]) -> Option<i64> {
        xs.iter().copied().min()
    }

    pub fn evens(n: i64) -> Vec<i64> {
        (0..n).map(|k| 2 * k - n).collect()
    }

    pub fn area(r: f32) -> f32 {
        3.0 * r * r
    }

    pub fn offset(i: isize) -> isize {
        i - 10
    }

    pub fn index(i: usize, xs: &[u8]) -> Option<u8> {
        xs.get(i).copied()
    }
}

/// A count that is neither `Clone` nor comparable.
pub struct Tally {
    n: u64,
}

pub fn tally(n: u64) -> Tally {
    Tally { n }
}

pub fn count(t: &Tally) -> u64 {
    t.n
}

pub fn bump(t: Tally) -> Tally {
    Tally { n: t.n + 1 }
}

#[derive(PartialEq, Debug)]
pub struct Point {
    pub x: i64,
    pub y: i64,
}

impl std::fmt::Display for Point {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "<{} {}>", self.x, self.y)
    }
}

pub fn point(x: i64, y: i64) -> Point {
    Point { x, y }
}

pub fn diagonal(n: i64) -> Vec<Point> {
    (0..n).map(|k| Point { x: k, y: k }).collect()
}

pub fn left(p: &Point) -> Option<Point> {
    (p.x > 0).then(|| Point { x: p.x - 1, y: p.y })
}

#[derive(Debug)]
pub enum Shape {
    Dot,
    Line(u64),
}

pub fn shape(n: u64) -> Shape {
    match n {
        0 => Shape::Dot,
        n => Shape::Line(n),
    }
}

impl Point {
    pub fn new(x: i64, y: i64) -> Point {
        Point { x, y }
    }

    pub fn norm(&self) -> i64 {
        self.x.abs() + self.y.abs()
    }

    pub fn moved(self, dx: i64) -> Point {
        Point { x: self.x + dx, ..self }
    }
}

pub fn sum_x(ps: &[Point]) -> i64 {
    ps.iter().map(|p| p.x).sum()
}

pub fn ys(ps: Vec<&Point>) -> Vec<i64> {
    ps.iter().map(|p| p.y).collect()
}

pub fn sum_counts(ts: Vec<Tally>) -> u64 {
    ts.iter().map(|t| t.n).sum()
}

pub fn count_or(t: Option<&Tally>) -> u64 {
    t.map_or(0, |t| t.n)
}

/// Functions of the Rust types a text, a list and a tuple are passed as and given back from.
pub mod shapes {
    use std::borrow::Cow;
    use std::path::{Path, PathBuf};

    #[allow(clippy::ptr_arg)]
    pub fn len_of(s: &String) -> usize {
        s.len()
    }

    pub fn ext(p: &Path) -> Option<String> {
        p.extension().map(|e| e.to_string_lossy().into_owned())
    }

    pub fn join(dir: PathBuf, file: &str) -> PathBuf {
        dir.join(file)
    }

    pub fn label(n: u64) -> Cow<'static, str> {
        match n {
            0 => Cow::Borrowed("none"),
            n => Cow::Owned(format!("{n} of them")),
        }
    }

    pub fn trimmed(s: Cow<str>) -> Box<str> {
        s.trim().into()
    }

    pub fn checksum(b: &[u8]) -> u64 {
        b.iter().map(|x| *x as u64).sum()
    }

    pub fn name() -> &'static str {
        "plain"
    }

    pub fn split(s: &str) -> Vec<String> {
        s.split(',').map(String::from).collect()
    }

    pub fn joined(xs: &[String]) -> String {
        xs.join("+")
    }

    pub fn longest(xs: &[&str]) -> Option<String> {
        xs.iter().max_by_key(|x| x.len()).map(|x| x.to_string())
    }

    pub fn upper_all(xs: Vec<String>) -> Vec<String> {
        xs.into_iter().map(|x| x.to_uppercase()).collect()
    }

    pub fn first_word(s: Option<&str>) -> Option<String> {
        s?.split_whitespace().next().map(String::from)
    }

    pub fn pair(s: &str) -> (String, usize) {
        (s.to_uppercase(), s.len())
    }

    pub fn weigh(p: (&str, u64)) -> u64 {
        p.0.len() as u64 * p.1
    }

    pub fn widest(xs: &[usize]) -> usize {
        xs.iter().copied().max().unwrap_or(0)
    }

    pub fn chars_of<S: AsRef<str>>(s: S) -> usize {
        s.as_ref().chars().count()
    }
}

/// Functions whose signatures a declaration does not fit (`tests/plain/unfit.tn`).
pub mod unfit {
    pub fn bump(x: &mut u64) -> u64 {
        *x += 1;
        *x
    }

    pub fn below(n: u64) -> impl Iterator<Item = u64> {
        0..n
    }

    pub fn shown(x: &dyn std::fmt::Display) -> String {
        x.to_string()
    }

    pub fn len(s: &str) -> usize {
        s.len()
    }

    pub fn pairs() -> Vec<(String, usize)> {
        Vec::new()
    }

    pub fn one(a: u64) -> u64 {
        a
    }

    pub fn apply(f: impl Fn(u64) -> u64, x: u64) -> u64 {
        f(x)
    }

    pub fn chars(s: impl AsRef<str>) -> usize {
        s.as_ref().chars().count()
    }
}
