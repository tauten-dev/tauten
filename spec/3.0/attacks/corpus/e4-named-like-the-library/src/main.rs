//! Targets: E3 and E4 (page 2)
//! Shows: `copy` answers differently on equal arguments, and has the effect `state`.
//! Why: what does it is a `clone` in another crate of the product. Its name is that of a crate below the standard library.

use hashbrown::Ticket;

pub fn copy(all: &[Ticket]) -> Vec<Ticket> {
    all.to_vec()
}

fn main() {
    let all = [Ticket(7)];
    assert_ne!(copy(&all), copy(&all));
    println!("two answers for one argument");
}
