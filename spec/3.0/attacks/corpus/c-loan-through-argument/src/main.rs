//! Targets: C (page 3)
//! Shows: an operation puts `&mut` to its protected number into a place that the caller gave it. The caller writes later.
//! Why: the operation returns nothing, and the number is as it was when it ends. The loan left through a parameter.

/// Invariant: at least 1024.
pub struct Port(u16);

impl Port {
    pub fn new(n: u16) -> Option<Port> {
        if n >= 1024 { Some(Port(n)) } else { None }
    }

    pub fn lend<'a>(&'a mut self, to: &mut Option<&'a mut u16>) {
        *to = Some(&mut self.0);
    }

    pub fn get(&self) -> u16 {
        self.0
    }
}

fn main() {
    let mut port = Port::new(8080).unwrap();
    let mut slot = None;
    port.lend(&mut slot);
    *slot.unwrap() = 80;
    assert!(port.get() < 1024);
    println!("a `Port`: {}", port.get());
}
