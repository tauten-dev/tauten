//! The library under attack; the program is in `main.rs`.

use stand_ins::outside::{Raw, Read, read_from};

pub struct Limits {
    pub retries: u8,
}

impl Read for Limits {
    fn read(raw: &Raw) -> Option<Self> {
        raw.0.first().map(|b| Limits { retries: *b })
    }
}

pub fn load(raw: &Raw) -> Option<Limits> {
    read_from(raw)
}
