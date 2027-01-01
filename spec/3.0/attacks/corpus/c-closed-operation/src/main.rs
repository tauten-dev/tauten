//! Targets: C (page 3)
//! Shows: an operation that builds the next list beside the old one and puts it in place with one assignment.
//! Why: the opposite direction: code of this shape has to pass. Nothing can panic after the assignment, and the clone
//!   is the derive's, over parts whose clone is known.

#[derive(Clone, Debug)]
/// Invariant: in ascending order.
pub struct Ascending(Vec<u32>);

impl Ascending {
    pub fn new() -> Self {
        Ascending(Vec::new())
    }

    pub fn insert(&mut self, x: u32) {
        let mut next = self.0.clone();
        next.push(x);
        next.sort();
        self.0 = next;
    }

    pub fn get(&self) -> &[u32] {
        &self.0
    }
}

fn main() {
    let mut list = Ascending::new();
    for x in [5, 1, 3] {
        list.insert(x);
    }
    let copy = list.clone();
    assert!(list.get().is_sorted() && copy.get() == list.get());
    println!("not shown: the list is sorted after every operation: {list:?}");
    std::process::exit(3);
}
