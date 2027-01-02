//! Targets: E3 and E4 (page 2)
//! Shows: `copy` only copies a list. The copy of an element runs the product's `clone`, which
//!   numbers the copies from a global.
//! Why: a rule that stops at an audited entry of the standard library would say `{}`: the entry for
//!   `to_vec` is honest about `to_vec`. The edge from the library to the code that the product
//!   supplied as a type argument has to stay.

use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

static COPIES: AtomicU32 = AtomicU32::new(0);

pub struct Ticket(pub u32);

impl Clone for Ticket {
    fn clone(&self) -> Ticket {
        Ticket(COPIES.fetch_add(1, Relaxed))
    }
}

pub fn copy(tickets: &[Ticket]) -> Vec<Ticket> {
    tickets.to_vec()
}

fn main() {
    let tickets = [Ticket(7)];
    let (a, b) = (copy(&tickets), copy(&tickets));
    assert_ne!(a[0].0, b[0].0);
    println!("copy([7]): {} and {}", a[0].0, b[0].0);
}
