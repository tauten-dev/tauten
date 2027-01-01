//! The library under attack; the program is in `main.rs`.

pub fn wait(seconds: impl Into<u64>) -> bool {
    seconds.into() > 0
}
