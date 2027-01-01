//! The library under attack; the program is in `main.rs`.

pub struct Countdown(u64);

impl From<u64> for Countdown {
    fn from(from: u64) -> Self {
        Countdown(from)
    }
}

impl Iterator for Countdown {
    type Item = u64;
    fn next(&mut self) -> Option<u64> {
        self.0 = self.0.checked_sub(1)?;
        Some(self.0)
    }
}

#[derive(Default)]
pub struct Name(String);

impl std::ops::Deref for Name {
    type Target = str;
    fn deref(&self) -> &str {
        &self.0
    }
}
