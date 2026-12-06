//! The Rust of the module `time`.

pub fn clock() -> u64 {
    clock_ns() / 1_000_000
}

/// Nanoseconds since the process first read the clock.
pub fn clock_ns() -> u64 {
    static EPOCH: std::sync::LazyLock<std::time::Instant> = std::sync::LazyLock::new(std::time::Instant::now);
    EPOCH.elapsed().as_nanos() as u64
}
