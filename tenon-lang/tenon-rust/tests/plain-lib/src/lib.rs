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
