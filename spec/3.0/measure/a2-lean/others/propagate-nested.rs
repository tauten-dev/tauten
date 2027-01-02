//! One function, with a loop inside a loop, and no flag.
#[derive(Clone, Copy, PartialEq)]
pub struct Kinds(pub u16);
#[derive(Clone, Copy, PartialEq)]
pub struct Edge { pub from: u32, pub to: u32 }
pub fn propagate(own: &[Kinds], edges: &[Edge]) -> Vec<Kinds> {
    let mut eff = Vec::new();
    for k in own { eff.push(*k); }
    let mut n = 0;
    while n < own.len() {
        let mut i = 0;
        while i < edges.len() {
            let (from, to) = (edges[i].from as usize, edges[i].to as usize);
            if from < eff.len() && to < eff.len() {
                let both = Kinds(eff[from].0 | eff[to].0);
                eff[from] = both;
            }
            i += 1;
        }
        n += 1;
    }
    eff
}
