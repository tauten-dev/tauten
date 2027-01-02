//! Values and runs as a caller makes them, from a seed or by hand. Only the public interface of the two crates is used.
#![allow(dead_code)] // each test takes a part of it
use tauten_ratchet::*;
use tauten_verdict::coverage::{Coverage, Points};
use tauten_verdict::hashes::{Hash256, Hashes};
use tauten_verdict::run::RunId;
use tauten_verdict::verdict::*;

pub fn h(n: u8) -> Hash256 { Hash256([n; 32]) }
/// As `h(n)` but for its last byte, for whoever looks at the beginning alone.
pub fn near(n: u8) -> Hash256 { let mut all = [n; 32]; all[31] ^= 0x80; Hash256(all) }
pub fn set(list: &[u8]) -> Hashes { Hashes::checked(list.iter().map(|n| h(*n)).collect()).expect("it rises") }
pub fn claim(n: u8) -> ClaimId { ClaimId { kind: h(1), subject: h(n), statement: h(n) } }
pub fn cover(points: Points) -> Coverage { Coverage::checked(points).expect("it covers something") }
/// The claim 1 with another statement, by the last byte.
pub fn near_claim() -> ClaimId { ClaimId { statement: near(1), ..claim(1) } }
pub fn bases(list: &[Base]) -> Bases { Bases::of(list) }
pub const EVERY_BASE: [Base; 6] = [Base::Rule, Base::Sampler, Base::Explorer, Base::Replayer, Base::Verifier, Base::Kernel];
pub fn waiver() -> Entry { Entry::Waiver { meaning: h(1), content: h(1) } }
pub fn relaxation(content: u8) -> Entry { Entry::Relaxation { of: None, content: h(content) } }
pub fn draws(n: u64) -> Coverage { cover(Points::Sampled { n, generator: h(1), seed: 1 }) }
pub fn held(cover: Coverage, base: Base, assumes: &[u8]) -> Evidence { Evidence::Held { cover, base, assumes: set(assumes) } }
pub fn promise(minimum: Minimum) -> Promise { Promise { meaning: h(1), domain: h(1), generator: h(1), minimum: Least::of(minimum), bounds: Bounds { names: 1, commands: 1, steps: 1 } } }

pub fn header(run: u8, tree: u8) -> Header { long_header(u64::from(run), tree) }
pub fn long_header(run: u64, tree: u8) -> Header {
    let build = Build { toolchain: h(0), target: h(0), features: vec![], cfg: vec![], overflow_checks: true, panic: Panic::Abort, profile: h(0), env: vec![] };
    Header { schema: 1, tree: h(tree), build, run: RunId::drawn(u128::from(run).to_le_bytes()) }
}
/// A green of a run that showed this, each by a job of its own. A plan can be made by anybody, and this is one.
pub fn green(header: &Header, shown: &[(ClaimId, Purpose, Evidence)]) -> Green {
    let (mut jobs, mut found, mut owed) = (vec![], vec![], vec![Obligation { claim: claim(0), minimum: Minimum::Structural }]);
    for (i, (claim, purpose, evidence)) in shown.iter().enumerate() {
        let Evidence::Held { base, .. } = evidence else { panic!("no green has a counterexample") };
        let job = Job { claim: claim.clone(), issuer: Issuer::Tool, draw: i as u32, configuration: h(0), purpose: *purpose };
        jobs.push(Planned { job: job.clone(), key: h(0), grant: Grant { cover: cover(Points::All), base: *base, assumes: set(&[]) } });
        found.push(Found { record: Record { job, evidence: evidence.clone() }, key: h(0), run: header.run.bytes() });
        owed.push(Obligation { claim: claim.clone(), minimum: Minimum::Structural });
    }
    match verdict(&Plan::checked(header.clone(), false, jobs).expect("each job once"), &owed, &found, &[]) { Verdict::Green(g) => g, Verdict::Red(_) => panic!("a red run") }
}

/// Numbers from a seed (splitmix64).
pub struct Draw(pub u64);
impl Draw {
    pub fn below(&mut self, n: u64) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        (z ^ (z >> 31)) % n
    }
    pub fn one_in(&mut self, n: u64) -> bool { self.below(n) == 0 }
    pub fn of<T: Clone>(&mut self, all: &[T]) -> T { all[self.below(all.len() as u64) as usize].clone() }
    fn hash(&mut self) -> Hash256 { h(1 + self.below(2) as u8) }
    fn some(&mut self) -> Vec<u8> { (1..4).filter(|_| self.one_in(2)).collect() }
    /// Some of the six, in any order, and now and then one of them twice.
    pub fn bases(&mut self) -> Vec<Base> {
        let mut all: Vec<Base> = EVERY_BASE.into_iter().filter(|_| self.one_in(2)).collect();
        if let Some(b) = all.first().copied() && self.one_in(4) { all.push(b) }
        self.shuffle(&mut all);
        all
    }
    pub fn shuffle<T>(&mut self, all: &mut [T]) { for i in (1..all.len()).rev() { all.swap(i, self.below(i as u64 + 1) as usize) } }
    pub fn cover(&mut self) -> Coverage {
        cover(match self.below(6) {
            0 => Points::All,
            1 => Points::Bounded { size: self.below(3), domain: self.hash() },
            2 => Points::Replayed(set(&[&[1][..], &[2], &[1, 2]][self.below(3) as usize])),
            _ => Points::Sampled { n: 1 + self.below(3), generator: h(1), seed: self.below(8) / 7 },
        })
    }
    pub fn evidence(&mut self) -> Evidence { let some = self.some(); held(self.cover(), self.of(&EVERY_BASE), &some) }
    pub fn minimum(&mut self) -> Minimum {
        match self.below(6) { 0 => Minimum::Waived, 1 => Minimum::Structural, _ => Minimum::Need { cover: self.cover(), bases: self.bases(), assumes: set(&self.some()) } }
    }
    /// An entry of the kind of this key.
    pub fn entry(&mut self, key: &Key) -> Entry {
        match key {
            Key::Promise(_) => {
                let text = |d: &mut Draw| if d.one_in(8) { h(2) } else { h(1) };
                let bounds = Bounds { names: 1 + self.below(4) / 3, commands: 1 + self.below(4) / 3, steps: 1 + self.below(4) / 3 };
                Entry::Promise(Promise { meaning: text(self), domain: text(self), generator: text(self), minimum: Least::of(self.minimum()), bounds })
            }
            Key::Tasks(_) => Entry::Tasks(set(&self.some())),
            Key::Shown(_) => loop {
                let list: Vec<Evidence> = (0..1 + self.below(3)).map(|_| self.evidence()).collect();
                if let Some(s) = Shown::of(&list) { return Entry::Shown(s) }
            },
            Key::Floor(..) => Entry::Floor(match self.below(6) {
                0 => Floor::Waived,
                1 => Floor::Structural,
                _ => Floor::Need { amount: match self.below(3) { 0 => Amount::All, 1 => Amount::Bound(self.below(3)), _ => Amount::Draws { more: 998 + self.below(3) } }, bases: bases(&self.bases()) },
            }),
            Key::Admits(_) => Entry::Admits(bases(&self.bases())),
            Key::Seconds(_) => Entry::Seconds(59 + self.below(3)),
            Key::Pin(_) | Key::Gate(_) | Key::Objective(_) | Key::Rest => Entry::Fixed(self.hash()),
            Key::Budget(_) => Entry::Budget(set(&[&[1][..], &[2], &[3], &[1, 2], &[1, 3], &[1, 2, 3]][self.below(6) as usize])),
            Key::Waiver(_) => Entry::Waiver { meaning: if self.one_in(8) { h(2) } else { h(1) }, content: self.hash() },
            Key::Relaxation(_) => Entry::Relaxation { of: if self.one_in(2) { Some(Promised { claim: claim(1), meaning: h(1) }) } else { None }, content: self.hash() },
        }
    }
}
/// One key of each kind, and two where a history needs them.
pub fn keys() -> Vec<Key> {
    let mut all = vec![Key::Floor(ClaimKind::Law, Tier::B), Key::Floor(ClaimKind::Conforms, Tier::D), Key::Admits(Strength::Sampled), Key::Admits(Strength::Proved), Key::Seconds(Tier::B), Key::Seconds(Tier::D)];
    for c in [claim(1), claim(2), near_claim()] { all.extend([Key::Promise(c.clone()), Key::Tasks(c.clone()), Key::Waiver(c)]) }
    all.extend([Key::Pin(h(1)), Key::Pin(near(1)), Key::Gate(h(1)), Key::Objective(h(1)), Key::Rest, Key::Budget(h(1)), Key::Relaxation(h(1)), Key::Relaxation(h(2))]);
    all
}
