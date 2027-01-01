//! The library under attack; the program is in `main.rs`.

pub struct Order {
    pub pieces: u8,
}

pub fn decode(bytes: &[u8]) -> Option<Order> {
    bytes.first().map(|b| Order { pieces: *b })
}
