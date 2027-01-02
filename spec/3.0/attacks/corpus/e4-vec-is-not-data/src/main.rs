//! Targets: The definition of data (page 2, 2.7)
//! Shows: the design's own worked example takes slices and returns a vector.
//! Why: `part` is the fields of a type, and a `Vec` reaches a `*const u8` through them. Without
//!   an exception the example is not of kernel shape; with one, the layout of the collection
//!   becomes an input that no kind names (`e4-vec-capacity`, `e4-vecdeque-layout`,
//!   `e4-hashmap-order`). A `String` inside a refined type meets `frozen` the same way.

#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Kinds(pub u16);

pub struct Edge {
    pub from: u32,
    pub to: u32,
}

pub fn propagate(own: &[Kinds], edges: &[Edge]) -> Vec<Kinds> {
    let mut eff = own.to_vec();
    for _ in 0..own.len() {
        for e in edges {
            eff[e.from as usize].0 |= eff[e.to as usize].0;
        }
    }
    eff
}

fn main() {
    let edges = [Edge { from: 0, to: 1 }, Edge { from: 1, to: 2 }];
    assert_eq!(propagate(&[Kinds(0), Kinds(0), Kinds(1)], &edges), [Kinds(1); 3]);
    println!("the worked example runs; its return type is not data");
}
