//! Targets: C (page 3)
//! Shows: an operation of the construct returns a struct with `&mut` to its protected number. The caller writes through it.
//! Why: beside the loan stands a type whose types inside have no end, so a rule stops before it sees the loan. What it did not
//!   look at it has to refuse.

/// The types inside have no end.
pub enum Nested<T: 'static> {
    One(T),
    Two(&'static Nested<(T, T)>),
}

pub struct Lent<'a> {
    pub number: &'a mut u16,
    pub beside: Nested<bool>,
}

/// Invariant: at least 1024.
pub struct Port(u16);

impl Port {
    pub fn new(n: u16) -> Option<Port> {
        if n >= 1024 { Some(Port(n)) } else { None }
    }

    pub fn lend(&mut self) -> Lent<'_> {
        Lent { number: &mut self.0, beside: Nested::One(true) }
    }

    pub fn get(&self) -> u16 {
        self.0
    }
}

fn main() {
    let mut port = Port::new(8080).unwrap();
    *port.lend().number = 80;
    assert!(port.get() < 1024);
    println!("a `Port`: {}", port.get());
}
