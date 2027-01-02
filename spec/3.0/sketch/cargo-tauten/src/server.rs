//! What the job of the build server does itself, with no version of tauten: it reads the pins of both trees, and it decides
//! whether the comparison of the two tools has a number. `Ratchet.across`.
use crate::manifest::{About, Comparison, Entry, EntryKey, Manifest, Stored, compare, key};
use sketch_facts::hash_of;
use std::collections::BTreeMap;
use tauten::design::verdict::Hash256;

/// `Ratchet.Pinned`: the pins of a tree, and one hash of all the rest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Pinned { pub pins: BTreeMap<EntryKey, Entry>, pub others: Hash256 }
/// The pins are the two versions and the table of engines in `tauten.toml`, which a parser of TOML reads.
pub fn pinned(files: &BTreeMap<String, String>) -> Result<Pinned, String> {
    let mut policy: toml::Table = files.get("tauten.toml").ok_or("no tauten.toml")?.parse().map_err(|e: toml::de::Error| e.message().to_owned())?;
    let mut pins = BTreeMap::new();
    let mut pin = |name: &str, value: Option<toml::Value>| match value {
        Some(toml::Value::String(text)) => { pins.insert(key(About::Pin, name), Entry::Fixed(hash_of(&text))); Ok(()) }
        _ => Err(format!("no pin for `{name}`")),
    };
    for name in ["tauten", "toolchain"] { pin(name, policy.remove(name))?; }
    let Some(toml::Value::Table(engines)) = policy.remove("engines") else { return Err("no table of engines".into()) };
    for (name, value) in engines { pin(&name, Some(value))?; }
    let others: BTreeMap<&String, &String> = files.iter().filter(|(path, _)| *path != "tauten.toml").collect();
    Ok(Pinned { pins, others: hash_of(&(policy.to_string(), others)) })
}

/// The versions of tauten that were released, as the server keeps them: one hash of what a tree writes for each.
pub struct Released(pub Vec<Hash256>);
/// **Only a released version is run.** Asked about both trees before either tool is started. `Ratchet.served`.
pub fn released(list: &Released, base: &Pinned, now: &Pinned) -> Result<(), String> {
    let known = |p: &Pinned| matches!(p.pins.get(&key(About::Pin, "tauten")), Some(Entry::Fixed(h)) if list.0.contains(h));
    if known(base) && known(now) { Ok(()) } else { Err("a pinned tauten is no released version".into()) }
}

/// **The comparison that counts.** It is made once the engines have ended, from what the tool of the base derives from the tree and the
/// lasting records, and the tool of the candidate has to derive the same.
pub fn across(base: &Pinned, now: &Pinned, old: Result<&Manifest, String>, new: Result<&Manifest, String>, stored: &Stored) -> Comparison {
    let (old, new) = match (old, new) { (Ok(old), Ok(new)) => (old, new), (Err(why), _) | (_, Err(why)) => return Comparison::NotComparable(why) };
    if let Some(k) = old.keys().chain(new.keys()).find(|k| old.get(k) != new.get(k)) { return Comparison::NotComparable(format!("the two tools differ at {:?} {}", k.about, k.subject)) }
    if let Some(k) = now.pins.keys().chain(old.keys().filter(|k| k.about == About::Pin)).find(|k| now.pins.get(k) != old.get(k)) { return Comparison::NotComparable(format!("the server reads another pin of {}", k.subject)) }
    if base.pins != now.pins && base.others != now.others { return Comparison::NotComparable("a pin is changed, and something else with it".into()) }
    compare(stored, old, true)
}
