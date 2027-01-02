//! Everything that the answer of an engine may depend on, as a value. The key is the hash of it, and the adapter is given
//! it and nothing else. `Judge.Key.Input`.
use crate::policy::Engine;
use serde::Serialize;
use sketch_facts::{Arg, UnitFacts, hash_of};
use std::collections::BTreeMap;
use tauten::design::{Data, verdict::{Build, Hash256, Panic}};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Data, Serialize)]
pub enum Part { Subject, Law, Invariant, Generator, Case,
    /// A definition that the outcome of a case names.
    Outcome,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Data, Serialize)]
pub struct Input {
    pub kind: String,
    /// Of the instance, and the outcome that a case names.
    pub args: Vec<Arg>,
    pub gives: Option<String>,
    /// Each definition that the claim starts from, with the part it plays.
    pub roots: Vec<(Part, String)>,
    /// Each definition that the roots reach, by its full path, with its text.
    pub table: BTreeMap<String, String>,
    pub env: Vec<(String, Option<String>)>,
    pub unit: Unit,
    pub toolchain: String,
    pub engine: (Engine, String),
    pub tool: String,
    pub config: Config,
    pub draw: u32,
    /// One input to run again, as an expression, and nothing else is tried.
    pub only: Option<String>,
    pub artifact: Option<[u8; 32]>,
    pub runs: Vec<[u8; 32]>,
}
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data, Serialize)]
pub struct Unit { target: String, features: Vec<String>, cfg: Vec<String>, overflow_checks: bool, abort: bool, profile: String }
impl Unit {
    pub fn of(b: &Build) -> Unit { Unit { target: b.target.clone(), features: b.features.clone(), cfg: b.cfg.clone(), overflow_checks: b.overflow_checks, abort: b.panic == Panic::Abort, profile: b.profile.clone() } }
}
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data, Serialize)]
pub struct Config { pub samples: u64, pub seed: u64, pub seconds: u32 }

impl Input { pub fn key(&self) -> Hash256 { hash_of(self) } }

/// The seed of a sampler: the hash of the claim and the draw. It leaves out the subject with what only the subject reaches,
/// the number of draws, the engine, the toolchain and the unit. `Judge.Key.Input.seed`.
pub fn seed(facts: &UnitFacts, kind: &str, args: &[Arg], roots: &[(Part, String)], draw: u32) -> u64 {
    let stated: Vec<&(Part, String)> = roots.iter().filter(|(part, _)| *part != Part::Subject).collect();
    let table = facts.cone(stated.iter().map(|(_, name)| name.as_str()));
    let hash = hash_of(&(kind, args, &stated, table, draw));
    u64::from_le_bytes(hash.0[..8].try_into().expect("eight of thirty-two"))
}
/// The seed as page 12 first had it, made from the whole input: the body of the subject is in it. Kept as a control.
pub fn seed_with_the_body(facts: &UnitFacts, kind: &str, args: &[Arg], roots: &[(Part, String)], draw: u32) -> u64 {
    let hash = hash_of(&(kind, args, roots, facts.cone(roots.iter().map(|(_, name)| name.as_str())), draw));
    u64::from_le_bytes(hash.0[..8].try_into().expect("eight of thirty-two"))
}
/// The key that forgets what makes the inputs. Kept as a control.
pub fn key_without_generator(input: &Input) -> Hash256 {
    let mut of = input.clone();
    of.roots.retain(|(part, name)| { if *part == Part::Generator { of.table.retain(|path, _| path.rsplit("::").next() != Some(name)); } *part != Part::Generator });
    of.config.seed = 0;
    of.key()
}
/// From the facts, the kind and the arguments of a claim, its roots and the number of the draw.
pub type Seed = fn(&UnitFacts, &str, &[Arg], &[(Part, String)], u32) -> u64;
