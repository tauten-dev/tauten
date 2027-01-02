//! What the table cites is there: each item in its file, each definition in the record of what Lean states. And the two
//! crates that the seam is between do not use each other both ways.
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

fn spec() -> PathBuf { Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(2).unwrap().to_path_buf() }
fn item(cited: &str) -> bool {
    let Some((file, name)) = cited.split_once('#') else { return false };
    let Ok(text) = std::fs::read_to_string(spec().join(file)) else { return false };
    syn::parse_file(&text).unwrap().items.iter().any(|i| match i { syn::Item::Fn(f) => f.sig.ident == name, syn::Item::Struct(s) => s.ident == name, syn::Item::Enum(e) => e.ident == name, _ => false })
}
fn stated() -> BTreeSet<String> {
    let files = std::fs::read_dir(spec().join("lean/statements")).unwrap().map(|e| std::fs::read_to_string(e.unwrap().path()).unwrap());
    files.flat_map(|t| t.lines().map(|l| serde_json::from_str::<serde_json::Value>(l).unwrap()["name"].as_str().unwrap().to_owned()).collect::<Vec<_>>()).collect()
}
/// What each crate of the workspace uses in any way, for tests and for building too.
fn uses() -> BTreeMap<String, BTreeSet<String>> {
    let out = std::process::Command::new("cargo").args(["metadata", "--offline", "--no-deps", "--format-version", "1"]).current_dir(env!("CARGO_MANIFEST_DIR")).output().unwrap();
    let all: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    let text = |v: &serde_json::Value| v.as_str().unwrap().to_owned();
    all["packages"].as_array().unwrap().iter().map(|p| (text(&p["name"]), p["dependencies"].as_array().unwrap().iter().map(|d| text(&d["name"])).collect())).collect()
}
fn reaches(uses: &BTreeMap<String, BTreeSet<String>>, from: &str) -> BTreeSet<String> {
    let (mut seen, mut next) = (BTreeSet::new(), vec![from.to_owned()]);
    while let Some(at) = next.pop() { for to in uses.get(&at).into_iter().flatten() { if seen.insert(to.clone()) { next.push(to.clone()); } } }
    seen
}

/// `follows`: definitions and statements that other tables name.
pub fn check(follows: &[&str], cited: &[(&str, &str)]) -> (String, bool) {
    let stated = stated();
    let missing: Vec<&str> = cited.iter().flat_map(|(i, d)| [(*i, item(i)), (*d, stated.contains(*d))]).chain(follows.iter().map(|d| (*d, stated.contains(*d)))).filter(|(_, there)| !there).map(|(name, _)| name).collect();
    // The same question about names that are not there, so that a check that says yes to all is seen.
    let bites = !item("sketch/facts/src/lib.rs#nowhere") && !stated.contains("Judge.nowhere");
    let uses = uses();
    let (facts, verdict) = (reaches(&uses, "sketch-facts"), reaches(&uses, "tauten-iface"));
    let round: Vec<&String> = uses.keys().filter(|c| reaches(&uses, c).contains(*c)).collect();
    let fine = missing.is_empty() && bites && facts.contains("tauten-iface") && !verdict.contains("sketch-facts") && round.is_empty();
    let text = format!("\nwhat the table cites, and the crates:\n  cited and not there: {}\n  the crate of the facts uses the crate of the verdict: {}; the other way: {}\n  crates of the sketch that use themselves through others: {}\n",
        if missing.is_empty() { "nothing".into() } else { missing.join(", ") }, facts.contains("tauten-iface"), verdict.contains("sketch-facts"), round.len());
    (text, fine)
}
