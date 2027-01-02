//! What the job of the build server does itself, with no version of tauten: it reads the pins of both trees, it decides which tool is
//! started, and it makes the number that counts. `Ratchet.across`.
//!
//! **Who computed a value is in its type**, [`By`]. Only this module makes one, each at the place where the value comes in. The count
//! takes values of the server and of the tool of the base. What the tool of the candidate says is compared with them, and no function
//! makes a number from it:
//!
//! ```
//! use sketch_cargo_tauten::{manifest::Comparison, server::*};
//! fn number(served: &Served, stored: &By<Server, sketch_cargo_tauten::manifest::Stored>, read: &By<ToolOfTheBase, Reading>) -> Comparison { count(served, stored, read) }
//! ```
//! The same with a reading by the tool of the candidate does not compile, and nor does it to call one the other:
//! ```compile_fail,E0308
//! use sketch_cargo_tauten::{manifest::Comparison, server::*};
//! fn number(served: &Served, stored: &By<Server, sketch_cargo_tauten::manifest::Stored>, read: &By<ToolOfTheCandidate, Reading>) -> Comparison { count(served, stored, read) }
//! ```
//! ```compile_fail,E0624
//! use sketch_cargo_tauten::server::*;
//! fn launder(said: &By<ToolOfTheCandidate, u8>) -> By<ToolOfTheBase, u8> { By::made(*said.get()) }
//! ```
use crate::kernel::{Right, Work, tree_hash};
use crate::ledger::{Book, What};
use crate::manifest::{Comparison, Entry, EntryKey, Manifest, Pin, Stored, compare};
use crate::policy::{Engine, Policy, Tier};
use crate::{files, site::{Files, sources}};
use sketch_facts::{hash, hash_of};
use std::collections::BTreeMap;
use std::marker::PhantomData;
use tauten::design::{RunId, verdict::{Build, Found, Hash256}};

/// The server reads the repository and keeps its own store. The tool of the base is a released version. The tool of the candidate is
/// the one that is under examination. `Server.Who`.
pub enum Server {}
pub enum ToolOfTheBase {}
pub enum ToolOfTheCandidate {}
/// A value, with who computed it. `Server.By`.
pub struct By<Who, T> { value: T, who: PhantomData<fn() -> Who> }
impl<Who, T> By<Who, T> {
    fn made(value: T) -> Self { By { value, who: PhantomData } }
    pub fn get(&self) -> &T { &self.value }
}

/// The files of a commit as the server checked them out, and what it builds them with.
pub struct Checkout { pub files: Files, pub build: Build }
pub fn checkout(files: Files, build: Build) -> By<Server, Checkout> { By::made(Checkout { files, build }) }
/// The manifest of the base, from the store of the server.
pub fn stored(bytes: Option<&[u8]>) -> By<Server, Stored> { By::made(bytes.map(files::read_manifest)) }
pub fn ledger(bytes: &[u8]) -> Result<By<Server, Book>, String> { files::read_book(bytes).map(By::made) }
/// What the engines answered, as the server took it in. The run of the candidate's tool starts the engines. That it changes no answer on the way is
/// not shown here.
pub fn records(found: Vec<Found>) -> By<Server, Vec<Found>> { By::made(found) }
/// And what the tool of the candidate says that the manifest is.
pub fn said(bytes: &[u8]) -> Result<By<ToolOfTheCandidate, Manifest>, String> { files::read_manifest(bytes).map(By::made) }

/// `Ratchet.Pinned`: the pins of a tree, and one hash of all the rest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Pinned { pub pins: BTreeMap<Pin, Hash256>, pub others: Hash256 }
/// The pins are the two versions and the table of engines in `tauten.toml`, which a parser of TOML reads. An engine that the server does
/// not know is refused.
fn pinned(files: &Files) -> Result<Pinned, String> {
    let mut policy: toml::Table = files.get("tauten.toml").ok_or("no tauten.toml")?.parse().map_err(|e: toml::de::Error| e.message().to_owned())?;
    let mut pins = BTreeMap::new();
    let mut pin = |pin: Pin, value: Option<toml::Value>| match value {
        Some(toml::Value::String(text)) => { pins.insert(pin, hash_of(&text)); Ok(()) }
        _ => Err(format!("no pin for the {}", pin.name())),
    };
    pin(Pin::Tool, policy.remove("tauten"))?;
    pin(Pin::Toolchain, policy.remove("toolchain"))?;
    let Some(toml::Value::Table(mut engines)) = policy.remove("engines") else { return Err("no table of engines".into()) };
    for engine in Engine::ALL { pin(Pin::Engine(engine), engines.remove(engine.name()))?; }
    if let Some(name) = engines.keys().next() { return Err(format!("no engine is called `{name}`")) }
    let others: BTreeMap<&String, &String> = files.iter().filter(|(path, _)| *path != "tauten.toml").collect();
    Ok(Pinned { pins, others: hash_of(&(policy.to_string(), others)) })
}

/// The versions of tauten that were released, as the server keeps them: one hash of what a tree writes for each.
pub struct Released(pub Vec<Hash256>);
/// The right to start the tools that both trees pin. Only [`served`] gives it.
pub struct Served<'a> { base: By<Server, Pinned>, now: By<Server, Pinned>, tree: &'a By<Server, Checkout> }
/// **Only a released version is started, and only known engines.** Asked about both trees before anything is. `Ratchet.served`.
pub fn served<'a>(list: &Released, base: &By<Server, Checkout>, now: &'a By<Server, Checkout>) -> Result<Served<'a>, String> {
    let of = |tree: &By<Server, Checkout>| pinned(&tree.get().files).map(By::<Server, _>::made);
    let (old, new) = (of(base)?, of(now)?);
    if ![&old, &new].iter().all(|p| list.0.contains(&p.get().pins[&Pin::Tool])) { return Err("a pinned tauten is no released version".into()) }
    Ok(Served { base: old, now: new, tree: now })
}

/// What a tool reads in the tree of the candidate, and what it makes of it. `Server.Reading`.
pub struct Reading { pub manifest: Manifest, pub listed: Vec<What>, pub unresolved: Vec<(tauten::design::verdict::ClaimId, Vec<u8>)> }
impl Served<'_> {
    /// **The tool of the base reads the candidate itself**: the policy and the sources from the files, what was shown from the records, and
    /// what was parted from in the ledger. Nothing that the tool of the candidate read or derived comes in.
    pub fn read(&self, run: RunId, found: &By<Server, Vec<Found>>, book: &By<Server, Book>) -> Result<By<ToolOfTheBase, Reading>, String> {
        let Checkout { files, build } = self.tree.get();
        let mut work = Work::new(Tier::D);
        work.policy = Some(Policy::read(files.get("tauten.toml").ok_or("no tauten.toml")?.as_bytes())?);
        work.facts = Some(sketch_facts::read(&sources(files), build.clone())?);
        work.tree = tree_hash(&files.iter().map(|(path, text)| (path.clone(), hash(text.as_bytes()))).collect());
        work.book = book.get().clone();
        work.found = found.get().iter().map(|f| (f.clone(), false)).collect();
        work.plan::<Right>(run);
        let manifest = work.derived().ok_or("the tree has no manifest")?;
        work.list(&manifest);
        Ok(By::made(Reading { manifest, listed: work.listed, unresolved: work.unresolved }))
    }
}

/// **The comparison that counts.** Its arguments are of the server and of the tool of the base.
pub fn count(served: &Served, stored: &By<Server, Stored>, read: &By<ToolOfTheBase, Reading>) -> Comparison {
    let (base, now, manifest) = (served.base.get(), served.now.get(), &read.get().manifest);
    if let Some(pin) = Pin::ALL.into_iter().find(|pin| manifest.get(&pin.key()) != now.pins.get(pin).map(|h| Entry::Fixed(*h)).as_ref()) { return Comparison::NotComparable(format!("the server reads another pin of the {}", pin.name())) }
    if base.pins != now.pins && base.others != now.others { return Comparison::NotComparable("a pin is changed, and something else with it".into()) }
    compare(stored.get(), manifest, true)
}
/// The first entry of which the two tools do not say the same.
fn apart(read: &By<ToolOfTheBase, Reading>, said: &By<ToolOfTheCandidate, Manifest>) -> Option<EntryKey> {
    let (old, new) = (&read.get().manifest, said.get());
    old.keys().chain(new.keys()).find(|k| old.get(k) != new.get(k)).cloned()
}
/// The number, if the tool of the candidate says the same of every entry. It is made once the engines have ended.
pub fn across(served: &Served, stored: &By<Server, Stored>, read: &By<ToolOfTheBase, Reading>, said: &By<ToolOfTheCandidate, Manifest>) -> Comparison {
    match apart(read, said) { Some(k) => Comparison::NotComparable(format!("the two tools differ at {}", k.name())), None => count(served, stored, read) }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::site::{build, files_of};
    fn with(from: &str, to: &str) -> Files {
        let mut files = files_of("draft");
        let text = files.get_mut("tauten.toml").unwrap();
        assert_eq!(text.matches(from).count(), 1, "{from}");
        *text = text.replace(from, to);
        files
    }
    /// A test of the product is no part of the unit that is judged.
    #[test]
    fn the_sources_are_those_of_the_unit() {
        let mut files = same();
        files.insert("tests/more.rs".into(), "fn f() {}".into());
        assert_eq!(sources(&files).into_keys().collect::<Vec<_>>(), same().into_keys().filter(|p| p.ends_with(".rs")).collect::<Vec<_>>());
    }
    fn same() -> Files { files_of("draft") }
    #[test]
    fn a_policy_without_each_pin_is_refused() {
        let why = |files: Files| pinned(&files).unwrap_err();
        assert_eq!(pinned(&same()).unwrap().pins.len(), Pin::ALL.len());
        assert_eq!(why(Files::new()), "no tauten.toml");
        assert_eq!(why(with("tauten = \"3.0.0-sketch\"", "tauten = 3")), "no pin for the tool");
        assert_eq!(why(with("toolchain = \"1.98.0\"", "")), "no pin for the toolchain");
        assert_eq!(why(with("kernel = \"kernel-1\"", "")), "no pin for the engine kernel");
        assert_eq!(why(with("kernel = \"kernel-1\"", "kernel = 1")), "no pin for the engine kernel");
        assert_eq!(why(with("[engines]", "[motors]")), "no table of engines");
        assert_eq!(why(with("[engines]", "[engines]\ntoolchain = \"1.98.0\"")), "no engine is called `toolchain`");
    }
    #[test]
    fn the_tool_of_each_tree_is_a_released_one() {
        let tree = |files: Files| checkout(files, build("1.98.0"));
        let list = Released(vec![hash_of(&"3.0.0-sketch")]);
        let other = || with("3.0.0-sketch", "other");
        assert!(served(&list, &tree(same()), &tree(same())).is_ok());
        for (base, now) in [(other(), same()), (same(), other()), (other(), other())] { assert!(served(&list, &tree(base), &tree(now)).is_err()); }
    }
    /// The tool of the base and the server read one file. Were they to read two pins, there is no number.
    #[test]
    fn the_server_and_the_tool_of_the_base_read_the_same_pins() {
        let tree = checkout(same(), build("1.98.0"));
        let served = served(&Released(vec![hash_of(&"3.0.0-sketch")]), &tree, &tree).unwrap();
        let number = |pin: Option<(Pin, &str)>| {
            let mut manifest: Manifest = pinned(&same()).unwrap().pins.into_iter().map(|(p, h)| (p.key(), Entry::Fixed(h))).collect();
            if let Some((pin, to)) = pin { manifest.insert(pin.key(), Entry::Fixed(hash_of(&to))); }
            count(&served, &stored(None), &By::made(Reading { manifest, listed: vec![], unresolved: vec![] }))
        };
        assert_eq!(number(None), Comparison::NoBase(vec![]));
        for pin in Pin::ALL { assert_eq!(number(Some((pin, "other"))), Comparison::NotComparable(format!("the server reads another pin of the {}", pin.name()))); }
    }
    /// What only one tool says is a difference, whichever of them says it.
    #[test]
    fn two_tools_say_the_same_entries() {
        let entry = |pin: Pin| (pin.key(), Entry::Seconds(1));
        let (one, two): (Manifest, Manifest) = ([entry(Pin::Tool)].into(), [entry(Pin::Tool), entry(Pin::Toolchain)].into());
        let differ = |old: &Manifest, new: &Manifest| apart(&By::made(Reading { manifest: old.clone(), listed: vec![], unresolved: vec![] }), &By::made(new.clone()));
        assert_eq!((differ(&one, &one), differ(&one, &two), differ(&two, &one)), (None, Some(Pin::Toolchain.key()), Some(Pin::Toolchain.key())));
    }
    /// A pin that moves beside another part of the policy, which is no pin, does not stand alone.
    #[test]
    fn the_rest_has_the_rest_of_the_policy_and_no_pin() {
        let others = |files: Files| pinned(&files).unwrap().others;
        assert_eq!(others(same()), others(with("1.98.0", "1.98.1")));
        assert_ne!(others(same()), others(with("samples = 16", "samples = 8")));
    }
}
