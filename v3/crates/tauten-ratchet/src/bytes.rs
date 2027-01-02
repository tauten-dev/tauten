//! One text for each value, and its SHA-256. Two values have two texts: each choice has a number before it, each list its length.
use crate::baseline::Step;
use crate::entry::{Amount, Entry, Floor, Key};
use std::cmp::Ordering;
use tauten_verdict::coverage::{Coverage, Points};
use tauten_verdict::hashes::Hash256;
use tauten_verdict::verdict::{Base, ClaimId, Evidence, Minimum};

pub(crate) struct Text(Vec<u8>);
impl Text {
    pub(crate) fn empty() -> Text { Text(Vec::new()) }
    pub(crate) fn done(self) -> Vec<u8> { self.0 }
    /// The number of a choice, before what it holds.
    pub(crate) fn choice(mut self, n: u8) -> Text {
        self.0.push(n);
        self
    }
    pub(crate) fn bytes(mut self, all: &[u8]) -> Text {
        for b in all {
            self.0.push(*b);
        }
        self
    }
    fn number(self, n: u64) -> Text { self.bytes(&n.to_le_bytes()) }
    pub(crate) fn hash(self, h: &Hash256) -> Text { self.bytes(&h.0) }
    fn hashes(self, all: &[Hash256]) -> Text {
        let mut out = self.number(all.len() as u64);
        for h in all {
            out = out.hash(h);
        }
        out
    }
    fn bases(self, all: &[Base]) -> Text {
        let mut out = self.number(all.len() as u64);
        for b in all {
            out = out.choice(*b as u8);
        }
        out
    }
    fn claim(self, c: &ClaimId) -> Text { self.hash(&c.kind).hash(&c.subject).hash(&c.statement) }
    fn cover(self, c: &Coverage) -> Text {
        match c.points() {
            Points::Sampled { n, generator, seed } => self.choice(0).number(*n).hash(generator).number(*seed),
            Points::Bounded { size, domain } => self.choice(1).number(*size).hash(domain),
            Points::Replayed(runs) => self.choice(2).hashes(runs.list()),
            Points::All => self.choice(3),
        }
    }
    fn minimum(self, m: &Minimum) -> Text {
        match m {
            Minimum::Waived => self.choice(0),
            Minimum::Structural => self.choice(1),
            Minimum::Need { cover, bases, assumes } => self.choice(2).cover(cover).bases(bases).hashes(assumes.list()),
        }
    }
    pub(crate) fn evidence(self, e: &Evidence) -> Text {
        match e {
            Evidence::Refuted { witness } => self.choice(0).number(witness.len() as u64).bytes(witness),
            Evidence::Held { cover, base, assumes } => self.choice(1).cover(cover).choice(*base as u8).hashes(assumes.list()),
        }
    }
    fn floor(self, f: &Floor) -> Text {
        let (amount, bases) = match f {
            Floor::Waived => return self.choice(0),
            Floor::Structural => return self.choice(1),
            Floor::Need { amount, bases } => (amount, bases),
        };
        let out = match amount {
            Amount::Draws { more } => self.choice(2).number(*more),
            Amount::Bound(k) => self.choice(3).number(*k),
            Amount::All => self.choice(4),
        };
        out.bases(bases.list())
    }
    pub(crate) fn key(self, key: &Key) -> Text {
        match key {
            Key::Promise(c) => self.choice(0).claim(c),
            Key::Tasks(c) => self.choice(1).claim(c),
            Key::Shown(c) => self.choice(2).claim(c),
            Key::Waiver(c) => self.choice(3).claim(c),
            Key::Floor(kind, tier) => self.choice(4).choice(*kind as u8).choice(*tier as u8),
            Key::Admits(strength) => self.choice(5).choice(*strength as u8),
            Key::Seconds(tier) => self.choice(6).choice(*tier as u8),
            Key::Pin(n) => self.choice(7).hash(n),
            Key::Gate(n) => self.choice(8).hash(n),
            Key::Objective(n) => self.choice(9).hash(n),
            Key::Rest => self.choice(10),
            Key::Budget(n) => self.choice(11).hash(n),
            Key::Relaxation(n) => self.choice(12).hash(n),
        }
    }
    fn entry(self, e: &Entry) -> Text {
        match e {
            Entry::Promise(p) => {
                let out = self.choice(1).hash(&p.meaning).hash(&p.domain).hash(&p.generator).minimum(p.minimum.minimum());
                out.number(p.bounds.names).number(p.bounds.commands).number(p.bounds.steps)
            }
            Entry::Tasks(names) => self.choice(2).hashes(names.list()),
            Entry::Shown(shown) => {
                let mut out = self.choice(3).number(shown.list().len() as u64);
                for e in shown.list() {
                    out = out.evidence(e);
                }
                out
            }
            Entry::Floor(f) => self.choice(4).floor(f),
            Entry::Admits(bases) => self.choice(5).bases(bases.list()),
            Entry::Seconds(n) => self.choice(6).number(*n),
            Entry::Fixed(h) => self.choice(7).hash(h),
            Entry::Budget(effects) => self.choice(8).hashes(effects.list()),
            Entry::Waiver { meaning, content } => self.choice(9).hash(meaning).hash(content),
            Entry::Relaxation { of: None, content } => self.choice(10).hash(content),
            Entry::Relaxation { of: Some(p), content } => self.choice(11).claim(&p.claim).hash(&p.meaning).hash(content),
        }
    }
    /// What one merge changed. That a step was read is not in it, for it follows from the entries before and after.
    pub(crate) fn steps(self, all: &[Step]) -> Text {
        let mut out = self.number(all.len() as u64);
        for s in all {
            out = out.key(&s.key);
            out = match &s.after {
                None => out.choice(0),
                Some(e) => out.entry(e),
            };
        }
        out
    }
}

/// The order of two texts: the first byte that differs decides, and then the length. Only a text is equal to itself.
pub(crate) fn compare(a: &[u8], b: &[u8]) -> Ordering {
    let mut i = 0;
    while i < a.len() && i < b.len() {
        if a[i] != b[i] {
            return if a[i] < b[i] { Ordering::Less } else { Ordering::Greater };
        }
        i += 1;
    }
    a.len().cmp(&b.len())
}
pub(crate) fn before(a: &[u8], b: &[u8]) -> bool { matches!(compare(a, b), Ordering::Less) }

/// SHA-256 (FIPS 180-4). A word is kept in 64 bits, and [`low`] takes the sum back to 32.
pub(crate) fn sha256(text: Text) -> Hash256 {
    let mut all = text.0;
    let bits = (all.len() as u64) * 8;
    all.push(0x80);
    while all.len() % 64 != 56 {
        all.push(0);
    }
    for i in 0..8 {
        all.push(((bits >> (56 - 8 * i)) & 0xff) as u8);
    }
    let mut state: [u64; 8] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
    for n in 0..all.len() / 64 {
        block(&mut state, &all, 64 * n);
    }
    let mut out = [0; 32];
    for i in 0..32 {
        out[i] = ((state[i / 4] >> (24 - 8 * (i % 4))) & 0xff) as u8;
    }
    Hash256(out)
}
fn low(n: u64) -> u64 { n & 0xffff_ffff }
fn turned(n: u64, by: u32) -> u64 { low((n >> by) | (n << (32 - by))) }
fn block(state: &mut [u64; 8], all: &[u8], at: usize) {
    let mut w = [0u64; 64];
    for i in 0..16 {
        let j = at + 4 * i;
        w[i] = ((all[j] as u64) << 24) | ((all[j + 1] as u64) << 16) | ((all[j + 2] as u64) << 8) | (all[j + 3] as u64);
    }
    for i in 16..64 {
        let (x, y) = (w[i - 15], w[i - 2]);
        let s0 = turned(x, 7) ^ turned(x, 18) ^ (x >> 3);
        let s1 = turned(y, 17) ^ turned(y, 19) ^ (y >> 10);
        w[i] = low(w[i - 16] + s0 + w[i - 7] + s1);
    }
    let mut v = *state;
    for i in 0..64 {
        let s1 = turned(v[4], 6) ^ turned(v[4], 11) ^ turned(v[4], 25);
        let chosen = (v[4] & v[5]) ^ (low(!v[4]) & v[6]);
        let t1 = v[7] + s1 + chosen + K[i] + w[i];
        let s0 = turned(v[0], 2) ^ turned(v[0], 13) ^ turned(v[0], 22);
        let most = (v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]);
        v = [low(t1 + s0 + most), v[0], v[1], v[2], low(v[3] + t1), v[4], v[5], v[6]];
    }
    for i in 0..8 {
        state[i] = low(state[i] + v[i]);
    }
}
#[rustfmt::skip]
const K: [u64; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

#[cfg(test)]
mod tests {
    use super::{Text, compare, sha256};
    use std::cmp::Ordering;
    fn hash(text: &[u8]) -> tauten_verdict::hashes::Hash256 { sha256(Text::empty().bytes(text)) }
    fn hex(text: &[u8]) -> String {
        hash(text).0.iter().map(|b| format!("{b:02x}")).collect()
    }
    /// It is the order of the library, and a text is equal to itself: a sort may ask for it.
    #[test]
    fn two_texts_are_compared_as_lists() {
        let all: [&[u8]; 7] = [&[], &[0], &[0, 1], &[0, 2], &[1], &[1, 0], &[2, 0]];
        for a in all { for b in all { assert_eq!(compare(a, b), a.cmp(b)) } }
        assert_eq!(compare(&[3], &[3]), Ordering::Equal);
    }
    /// The example of the standard, the lengths around the end of a block, and the hash of the hashes of all lengths up to 299, which
    /// Python's `hashlib` gives.
    #[test]
    fn sha256_is_that_of_the_standard() {
        assert_eq!(hex(b"abc"), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
        assert_eq!(hex(b""), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
        let all: Vec<u8> = (0..300).flat_map(|n: usize| hash(&(0..n).map(|i| (i % 251) as u8).collect::<Vec<u8>>()).0).collect();
        assert_eq!(hex(&all), "fa70b867db0a30acb7218d62945db0df52eb393808b30675ea9aac6b058a9a9d");
    }
}
