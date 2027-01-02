//! The same in two functions, each with one `while` loop: a pass over the edges, and the passes. An edge out of range changes nothing.
#[derive(Clone, Copy, PartialEq)]
pub struct Kinds(pub u16);
#[derive(Clone, Copy, PartialEq)]
pub struct Edge { pub from: u32, pub to: u32 }
pub fn propagate(own: &[Kinds], edges: &[Edge]) -> Vec<Kinds> {
    let mut eff = copied(own);
    let mut i = 0;
    while i < own.len() { eff = pass(eff, edges); i += 1; }
    eff
}
fn copied(own: &[Kinds]) -> Vec<Kinds> {
    let mut all = Vec::new();
    for k in own { all.push(*k); }
    all
}
fn pass(mut eff: Vec<Kinds>, edges: &[Edge]) -> Vec<Kinds> {
    let mut i = 0;
    while i < edges.len() {
        let (from, to) = (edges[i].from as usize, edges[i].to as usize);
        if from < eff.len() && to < eff.len() {
            let both = Kinds(eff[from].0 | eff[to].0);
            eff[from] = both;
        }
        i += 1;
    }
    eff
}
