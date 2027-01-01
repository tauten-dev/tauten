//! The policy file, and the two tables that it fills: the minimum and the tasks of each kind of claim at each tier.
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use tauten::design::{Data, verdict::{Base, Coverage, Hash256, Minimum}};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Data, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Tier { A, B, C, D }
impl Tier {
    pub const ALL: [Tier; 4] = [Tier::A, Tier::B, Tier::C, Tier::D];
    pub fn letter(self) -> &'static str { ["a", "b", "c", "d"][self as usize] }
    /// A tier and the tiers before it. `Tier.upTo`.
    pub fn up_to(self) -> impl Iterator<Item = Tier> { Tier::ALL.into_iter().filter(move |t| *t <= self) }
    /// Only tier d qualifies, and it is the only one without a cache.
    pub fn reads_a_cache(self) -> bool { self != Tier::D }
}

/// What the functions of a unit are. The real tool finds it from the facts.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Data, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Class { Law, Decision, Own }

/// A field that this tool does not know is an error: it may be one that asks for more.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Policy { pub tauten: String, pub toolchain: String, pub class: Class, pub samples: u64, pub seconds: BTreeMap<Tier, u32>, pub engines: BTreeMap<String, String> }
impl Policy {
    pub fn read(bytes: &[u8]) -> Result<Policy, String> {
        let policy: Policy = toml::from_str(std::str::from_utf8(bytes).map_err(|e| e.to_string())?).map_err(|e| e.message().to_owned())?;
        for name in Engine::ALL.map(Engine::name) { if !policy.engines.contains_key(name) { return Err(format!("no pin for the engine `{name}`")) } }
        for tier in Tier::ALL { if !policy.seconds.contains_key(&tier) { return Err(format!("no budget for tier {}", tier.letter())) } }
        if policy.samples == 0 { return Err("`samples` is 0, and no draw shows nothing".into()) }
        Ok(policy)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Data, Serialize, Deserialize)]
pub enum Engine { Sampler, Explorer, Verifier, Kernel }
impl Engine {
    pub const ALL: [Engine; 4] = [Engine::Sampler, Engine::Explorer, Engine::Verifier, Engine::Kernel];
    pub fn name(self) -> &'static str { ["sampler", "explorer", "verifier", "kernel"][self as usize] }
    /// The one base of its results.
    pub fn base(self) -> Base { [Base::Sampler, Base::Explorer, Base::Verifier, Base::Kernel][self as usize] }
    /// What a result of it rests on in any case.
    pub fn assumes(self) -> BTreeSet<String> { if self == Engine::Verifier { ["the verifier is sound".to_owned()].into() } else { BTreeSet::new() } }
}

/// What decides the minimums of a claim, with the draws that the policy states for it. `Judge.Tiers.Kind`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub enum Kind { Law(Coverage), Decision(Coverage), Own(Coverage), Case(Coverage), EveryAnswer }

fn by(bases: &[Base]) -> BTreeSet<Base> { bases.iter().copied().collect() }
/// `Strength.admits`: sampled, explored, verified, proved.
pub fn admits(strength: usize) -> BTreeSet<Base> { by(&[Base::Sampler, Base::Explorer, Base::Verifier, Base::Kernel][strength..]) }

/// **The table of tiers.** `Judge.Tiers.defaultMin`.
pub fn default_min(kind: &Kind, allows: &BTreeSet<String>, tier: Tier) -> Minimum {
    let need = |cover: &Coverage, strength| Minimum::Need { cover: cover.clone(), bases: admits(strength), assumes: allows.clone() };
    match (tier, kind) {
        (Tier::A, _) | (Tier::B | Tier::C, Kind::EveryAnswer) => Minimum::Structural,
        (Tier::B, Kind::Case(c) | Kind::Law(c) | Kind::Decision(c) | Kind::Own(c)) | (_, Kind::Case(c) | Kind::Law(c)) => need(c, 0),
        (_, Kind::Decision(_)) => need(&Coverage::All, 2),
        (_, Kind::Own(_)) => need(&Coverage::All, 3),
        (Tier::D, Kind::EveryAnswer) => need(&Coverage::All, 1),
    }
}
/// The tasks that a tier adds: the part that an engine plays, and whether the draw is a fresh one.
pub fn own_tasks(kind: &Kind, tier: Tier) -> Vec<(Engine, bool)> {
    match (tier, kind) {
        (Tier::B, Kind::Law(_) | Kind::Decision(_) | Kind::Own(_) | Kind::Case(_)) => vec![(Engine::Sampler, false)],
        (Tier::C, Kind::Decision(_)) => vec![(Engine::Verifier, false)],
        (Tier::C, Kind::Own(_)) => vec![(Engine::Kernel, false)],
        (Tier::D, Kind::Law(_) | Kind::Decision(_) | Kind::Own(_)) => vec![(Engine::Sampler, true)],
        (Tier::D, Kind::EveryAnswer) => vec![(Engine::Explorer, false)],
        _ => vec![],
    }
}
/// The draws of a case: one, made by the function of the case.
pub fn one_draw(case: Hash256) -> Coverage { Coverage::Sampled { n: 1, generator: case, seed: 0 } }
