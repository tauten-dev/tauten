//! The library under attack; the program is in `main.rs`.

/// Invariant: at least 1024.
pub struct Port(pub u16);

impl Port {
    pub fn new(n: u16) -> Option<Port> {
        if n >= 1024 { Some(Port(n)) } else { None }
    }

    pub fn is_valid(&self) -> bool {
        self.0 >= 1024
    }
}
