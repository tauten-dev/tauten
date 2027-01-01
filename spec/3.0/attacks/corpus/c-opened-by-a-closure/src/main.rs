//! Targets: C (page 3)
//! Shows: an operation breaks the value inside a closure, shows it to another function, and repairs it.
//! Why: in the body of the operation nothing is written before the other function sees the value.

/// Invariant: at least 1024.
pub struct Port(u16);

pub fn is_low(p: &Port) -> bool {
    p.0 < 1024
}

fn set(p: &mut Port, by: impl Fn(&mut Port)) {
    by(p)
}

impl Port {
    pub fn new() -> Port {
        Port(8080)
    }

    pub fn renew(&mut self) -> bool {
        set(self, |p| p.0 = 0);
        let seen_low = is_low(self);
        *self = Port::new();
        seen_low
    }
}

fn main() {
    let mut port = Port::new();
    assert!(port.renew() && !is_low(&port));
    println!("`is_low`, outside the construct, was given a `Port` below 1024");
}
