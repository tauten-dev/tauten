//! The example of the spread of effects, as `attacks/corpus/e4-vec-is-not-data` has it. The sketch has no body.
#[derive(Clone, Copy, PartialEq)]
pub struct Kinds(pub u16);
#[derive(Clone, Copy, PartialEq)]
pub struct Edge { pub from: u32, pub to: u32 }
pub fn propagate(own: &[Kinds], edges: &[Edge]) -> Vec<Kinds> {
    let mut eff = own.to_vec();
    for _ in 0..own.len() {
        for e in edges {
            eff[e.from as usize].0 |= eff[e.to as usize].0;
        }
    }
    eff
}
