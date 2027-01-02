//! The shapes of the baseline and of an acknowledgement, and the ways between them and the types of the ratchet.
use crate::wire::{Hex, Read as In, WireBase, WireClaim, WireCoverage, all_out, base_in, base_out, claim_in, claim_out, cover_in, cover_out, hash, hex, set_in, unhex};
use crate::{SCHEMA, Unreadable};
use serde::{Deserialize, Serialize};
use tauten_ratchet::{Amount, Baseline, Bases, Bounds, ClaimKind, Entry, Floor, Key, Least, Link, Loss, Promise, Promised, Shown, Step, Strength, Tier};
use tauten_verdict::run::RunId;
use tauten_verdict::verdict::{Base, Evidence, Minimum};

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BaselineFile { schema: u32, merges: Vec<WireLink> }
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireLink { run: Hex, tree: Hex, steps: Vec<WireStep> }
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireStep { key: WireKey, after: Option<WireEntry>, read: bool }
/// It is written only. What is read is compared with this, for each loss at hand.
#[derive(Serialize)]
pub struct AcknowledgementFile { schema: u32, baseline: Hex, run: Hex, tree: Hex, key: WireKey, before: Option<WireEntry>, after: Option<WireEntry> }

#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum WireKey {
    Promise(WireClaim), Tasks(WireClaim), Shown(WireClaim), Waiver(WireClaim), Floor(WireKind, WireTier), Admits(WireStrength), Seconds(WireTier),
    Pin(Hex), Gate(Hex), Objective(Hex), Rest, Budget(Hex), Relaxation(Hex),
}
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum WireTier { A, B, C, D }
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum WireKind { Rule, Case, Law, Decision, Own, EveryAnswer, Adequate, World, Conforms }
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum WireStrength { Sampled, Explored, Verified, Proved }
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum WireEntry {
    Promise { meaning: Hex, domain: Hex, generator: Hex, minimum: WireMinimum, names: u64, commands: u64, steps: u64 },
    Tasks(Vec<Hex>), Shown(Vec<WireShown>), Floor(WireFloor), Admits(Vec<WireBase>), Seconds(u64), Fixed(Hex), Budget(Vec<Hex>),
    Waiver { meaning: Hex, content: Hex }, Relaxation { of: Option<WirePromised>, content: Hex },
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WirePromised { claim: WireClaim, meaning: Hex }
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum WireMinimum { Waived, Structural, Need { cover: WireCoverage, bases: Vec<WireBase>, assumes: Vec<Hex> } }
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireShown { cover: WireCoverage, base: WireBase, assumes: Vec<Hex> }
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum WireFloor { Waived, Structural, Need { amount: WireAmount, bases: Vec<WireBase> } }
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum WireAmount { Draws { more: u64 }, Bound(u64), All }

fn bases_out(all: &[Base]) -> Vec<WireBase> { all.iter().map(|b| base_out(*b)).collect() }
/// Of a list in another order, or with a member twice, this makes the set that it means. Then the file is not as it is written, and is refused.
fn bases_in(all: &[WireBase]) -> Bases { Bases::of(&all.iter().map(base_in).collect::<Vec<Base>>()) }

fn tier_out(t: Tier) -> WireTier { match t { Tier::A => WireTier::A, Tier::B => WireTier::B, Tier::C => WireTier::C, Tier::D => WireTier::D } }
fn tier_in(t: &WireTier) -> Tier { match t { WireTier::A => Tier::A, WireTier::B => Tier::B, WireTier::C => Tier::C, WireTier::D => Tier::D } }
fn strength_out(s: Strength) -> WireStrength {
    match s { Strength::Sampled => WireStrength::Sampled, Strength::Explored => WireStrength::Explored, Strength::Verified => WireStrength::Verified, Strength::Proved => WireStrength::Proved }
}
fn strength_in(s: &WireStrength) -> Strength {
    match s { WireStrength::Sampled => Strength::Sampled, WireStrength::Explored => Strength::Explored, WireStrength::Verified => Strength::Verified, WireStrength::Proved => Strength::Proved }
}
fn kind_out(k: ClaimKind) -> WireKind {
    use {ClaimKind as K, WireKind as W};
    match k {
        K::Rule => W::Rule, K::Case => W::Case, K::Law => W::Law, K::Decision => W::Decision, K::Own => W::Own,
        K::EveryAnswer => W::EveryAnswer, K::Adequate => W::Adequate, K::World => W::World, K::Conforms => W::Conforms,
    }
}
fn kind_in(k: &WireKind) -> ClaimKind {
    use {ClaimKind as K, WireKind as W};
    match k {
        W::Rule => K::Rule, W::Case => K::Case, W::Law => K::Law, W::Decision => K::Decision, W::Own => K::Own,
        W::EveryAnswer => K::EveryAnswer, W::Adequate => K::Adequate, W::World => K::World, W::Conforms => K::Conforms,
    }
}
fn key_out(k: &Key) -> WireKey {
    match k {
        Key::Promise(c) => WireKey::Promise(claim_out(c)),
        Key::Tasks(c) => WireKey::Tasks(claim_out(c)),
        Key::Shown(c) => WireKey::Shown(claim_out(c)),
        Key::Waiver(c) => WireKey::Waiver(claim_out(c)),
        Key::Floor(k, t) => WireKey::Floor(kind_out(*k), tier_out(*t)),
        Key::Admits(s) => WireKey::Admits(strength_out(*s)),
        Key::Seconds(t) => WireKey::Seconds(tier_out(*t)),
        Key::Pin(n) => WireKey::Pin(hex(&n.0)),
        Key::Gate(n) => WireKey::Gate(hex(&n.0)),
        Key::Objective(n) => WireKey::Objective(hex(&n.0)),
        Key::Rest => WireKey::Rest,
        Key::Budget(n) => WireKey::Budget(hex(&n.0)),
        Key::Relaxation(n) => WireKey::Relaxation(hex(&n.0)),
    }
}
fn key_in(k: &WireKey) -> In<Key> {
    Ok(match k {
        WireKey::Promise(c) => Key::Promise(claim_in(c)?),
        WireKey::Tasks(c) => Key::Tasks(claim_in(c)?),
        WireKey::Shown(c) => Key::Shown(claim_in(c)?),
        WireKey::Waiver(c) => Key::Waiver(claim_in(c)?),
        WireKey::Floor(k, t) => Key::Floor(kind_in(k), tier_in(t)),
        WireKey::Admits(s) => Key::Admits(strength_in(s)),
        WireKey::Seconds(t) => Key::Seconds(tier_in(t)),
        WireKey::Pin(n) => Key::Pin(hash(n)?),
        WireKey::Gate(n) => Key::Gate(hash(n)?),
        WireKey::Objective(n) => Key::Objective(hash(n)?),
        WireKey::Rest => Key::Rest,
        WireKey::Budget(n) => Key::Budget(hash(n)?),
        WireKey::Relaxation(n) => Key::Relaxation(hash(n)?),
    })
}
fn minimum_out(m: &Least) -> WireMinimum {
    match m.minimum() {
        Minimum::Waived => WireMinimum::Waived,
        Minimum::Structural => WireMinimum::Structural,
        Minimum::Need { cover, bases, assumes } => WireMinimum::Need { cover: cover_out(cover), bases: bases_out(bases), assumes: all_out(assumes.list()) },
    }
}
fn minimum_in(m: &WireMinimum) -> In<Least> {
    Ok(Least::of(match m {
        WireMinimum::Waived => Minimum::Waived,
        WireMinimum::Structural => Minimum::Structural,
        WireMinimum::Need { cover, bases, assumes } => Minimum::Need { cover: cover_in(cover)?, bases: bases_in(bases).list().to_vec(), assumes: set_in(assumes)? },
    }))
}
fn floor_out(f: &Floor) -> WireFloor {
    match f {
        Floor::Waived => WireFloor::Waived,
        Floor::Structural => WireFloor::Structural,
        Floor::Need { amount, bases } => {
            let amount = match amount { Amount::Draws { more } => WireAmount::Draws { more: *more }, Amount::Bound(k) => WireAmount::Bound(*k), Amount::All => WireAmount::All };
            WireFloor::Need { amount, bases: bases_out(bases.list()) }
        }
    }
}
fn floor_in(f: &WireFloor) -> Floor {
    match f {
        WireFloor::Waived => Floor::Waived,
        WireFloor::Structural => Floor::Structural,
        WireFloor::Need { amount, bases } => {
            let amount = match amount { WireAmount::Draws { more } => Amount::Draws { more: *more }, WireAmount::Bound(k) => Amount::Bound(*k), WireAmount::All => Amount::All };
            Floor::Need { amount, bases: bases_in(bases) }
        }
    }
}
fn shown_out(s: &Shown) -> Vec<WireShown> {
    let one = |e: &Evidence| match e {
        Evidence::Held { cover, base, assumes } => WireShown { cover: cover_out(cover), base: base_out(*base), assumes: all_out(assumes.list()) },
        Evidence::Refuted { .. } => unreachable!("what was shown held: `Shown::of` takes nothing else"),
    };
    s.list().iter().map(one).collect()
}
fn shown_in(all: &[WireShown]) -> In<Shown> {
    let one = |s: &WireShown| Ok(Evidence::Held { cover: cover_in(&s.cover)?, base: base_in(&s.base), assumes: set_in(&s.assumes)? });
    Shown::of(&all.iter().map(one).collect::<In<Vec<_>>>()?).ok_or(Unreadable::Value("what was shown is empty"))
}
fn entry_out(e: &Entry) -> WireEntry {
    match e {
        Entry::Promise(p) => WireEntry::Promise {
            meaning: hex(&p.meaning.0), domain: hex(&p.domain.0), generator: hex(&p.generator.0), minimum: minimum_out(&p.minimum),
            names: p.bounds.names, commands: p.bounds.commands, steps: p.bounds.steps,
        },
        Entry::Tasks(names) => WireEntry::Tasks(all_out(names.list())),
        Entry::Shown(s) => WireEntry::Shown(shown_out(s)),
        Entry::Floor(f) => WireEntry::Floor(floor_out(f)),
        Entry::Admits(bases) => WireEntry::Admits(bases_out(bases.list())),
        Entry::Seconds(n) => WireEntry::Seconds(*n),
        Entry::Fixed(h) => WireEntry::Fixed(hex(&h.0)),
        Entry::Budget(effects) => WireEntry::Budget(all_out(effects.list())),
        Entry::Waiver { meaning, content } => WireEntry::Waiver { meaning: hex(&meaning.0), content: hex(&content.0) },
        Entry::Relaxation { of, content } => {
            WireEntry::Relaxation { of: of.as_ref().map(|p| WirePromised { claim: claim_out(&p.claim), meaning: hex(&p.meaning.0) }), content: hex(&content.0) }
        }
    }
}
fn entry_in(e: &WireEntry) -> In<Entry> {
    Ok(match e {
        WireEntry::Promise { meaning, domain, generator, minimum, names, commands, steps } => Entry::Promise(Promise {
            meaning: hash(meaning)?, domain: hash(domain)?, generator: hash(generator)?, minimum: minimum_in(minimum)?,
            bounds: Bounds { names: *names, commands: *commands, steps: *steps },
        }),
        WireEntry::Tasks(names) => Entry::Tasks(set_in(names)?),
        WireEntry::Shown(s) => Entry::Shown(shown_in(s)?),
        WireEntry::Floor(f) => Entry::Floor(floor_in(f)),
        WireEntry::Admits(bases) => Entry::Admits(bases_in(bases)),
        WireEntry::Seconds(n) => Entry::Seconds(*n),
        WireEntry::Fixed(h) => Entry::Fixed(hash(h)?),
        WireEntry::Budget(effects) => Entry::Budget(set_in(effects)?),
        WireEntry::Waiver { meaning, content } => Entry::Waiver { meaning: hash(meaning)?, content: hash(content)? },
        WireEntry::Relaxation { of, content } => {
            let of = of.as_ref().map(|p| Ok(Promised { claim: claim_in(&p.claim)?, meaning: hash(&p.meaning)? })).transpose()?;
            Entry::Relaxation { of, content: hash(content)? }
        }
    })
}

impl From<&Baseline> for BaselineFile {
    fn from(b: &Baseline) -> BaselineFile {
        let step = |s: &Step| WireStep { key: key_out(&s.key), after: s.after.as_ref().map(entry_out), read: s.read };
        let merges = b.history().iter().map(|l| WireLink { run: hex(&l.run.bytes()), tree: hex(&l.tree.0), steps: l.steps.iter().map(step).collect() });
        BaselineFile { schema: SCHEMA, merges: merges.collect() }
    }
}
impl BaselineFile {
    pub fn history(&self) -> In<Vec<Link>> {
        let step = |s: &WireStep| Ok(Step { key: key_in(&s.key)?, after: s.after.as_ref().map(entry_in).transpose()?, read: s.read });
        let link = |l: &WireLink| Ok(Link { run: RunId::drawn(unhex(&l.run)?), tree: hash(&l.tree)?, steps: l.steps.iter().map(step).collect::<In<_>>()? });
        self.merges.iter().map(link).collect()
    }
}
impl From<&Loss> for AcknowledgementFile {
    fn from(l: &Loss) -> AcknowledgementFile {
        let c = l.change();
        let (before, after) = (c.before.as_ref().map(entry_out), c.after.as_ref().map(entry_out));
        AcknowledgementFile { schema: SCHEMA, baseline: hex(&l.baseline().0), run: hex(&l.run().bytes()), tree: hex(&l.tree().0), key: key_out(&c.key), before, after }
    }
}
