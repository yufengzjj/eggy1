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
