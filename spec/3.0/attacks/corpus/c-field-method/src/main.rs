//! Targets: Theorem C (page 3)
//! Shows: `self.0.push(x)` beside the constructor leaves a sorted list unsorted.
//! Why: `make` has rows for a struct expression, an assignment to a field, a transmute, a union
//!   read and a write through a raw pointer. This is a `&mut` borrow of the field and a call;
//!   the write happens in `push`, to a `Vec`.

use stand_ins::Refined;

stand_ins::refined! {
    #[derive(Debug)]
    |v| v.is_sorted();
    pub struct Sorted(Vec<u32>);
}

impl Sorted {
    pub fn record(&mut self, x: u32) {
        self.0.push(x);
    }

    pub fn record_all(&mut self, xs: &[u32]) {
        xs.iter().for_each(|x| self.0.push(*x));
    }
}

fn main() {
    let mut log = Sorted::try_new(vec![3, 5]).unwrap();
    log.record(1);
    assert!(!log.holds());
    let mut log = Sorted::try_new(vec![3, 5]).unwrap();
    log.record_all(&[1]);
    assert!(!log.holds());
    println!("a value of the type `Sorted`: {:?}", log.get());
}
