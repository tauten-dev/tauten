//! Targets: C (page 3)
//! Shows: an operation of the construct returns `&mut` to its protected number. The caller writes through it.
//! Why: the `&mut` borrow is inside an operation, and the operation changes nothing. The write comes later, to a plain
//!   `u16`.

/// Invariant: at least 1024.
pub struct Port(u16);

impl Port {
    pub fn new(n: u16) -> Option<Port> {
        if n >= 1024 { Some(Port(n)) } else { None }
    }

    pub fn number_mut(&mut self) -> &mut u16 {
        &mut self.0
    }

    pub fn get(&self) -> u16 {
        self.0
    }
}

fn main() {
    let mut port = Port::new(8080).unwrap();
    *port.number_mut() = 80;
    assert!(port.get() < 1024);
    println!("a `Port`: {}", port.get());
}
