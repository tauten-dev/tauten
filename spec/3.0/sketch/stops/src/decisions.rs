//! `decisions.tsv`: what became of each stop of `stops.toml`. None may be left without a line, and a line is one of:
//!
//! * `compiles: ..`: the thing that could not be written is in `now/<id>.rs`, and it compiles;
//! * `runs: NAME: ..`: `expected/NAME.txt` shows it, or a test of that name does, or the recorded file `NAME` below `spec/3.0`;
//! * `decided: ..`: it is out of reach of this crate, and the page that settles it is named;
//! * `open: ..`: with what would settle it. The stop is still owed.
//!
//! `refused/` holds what must not compile, each with the code of its error, or words of it where it has no code.
use serde::Deserialize;
use std::{collections::{BTreeMap, BTreeSet}, fs, path::Path};

#[derive(Deserialize)]
struct Stops { stop: Vec<Stop> }
#[derive(Deserialize)]
struct Stop { id: String }

fn rust_files(dir: &Path) -> BTreeSet<String> {
    fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "rs")).map(|p| p.file_stem().unwrap().to_str().unwrap().into()).collect()
}
fn tests() -> String {
    let mut all = String::new();
    for member in ["iface", "batch", "interactive", "draft", "pool", "publish", "facts", "cargo-tauten"] {
        for dir in ["src", "src/design", "tests"] {
            for f in fs::read_dir(crate::sketch().join(member).join(dir)).into_iter().flatten().flatten() { all += &fs::read_to_string(f.path()).unwrap_or_default(); }
        }
    }
    all
}

pub fn run() -> bool {
    let dir = crate::sketch().join("stops");
    let stops: Stops = toml::from_str(&fs::read_to_string(dir.join("stops.toml")).unwrap()).unwrap();
    let table = fs::read_to_string(dir.join("decisions.tsv")).unwrap();
    let mut decisions: BTreeMap<&str, &str> = table.lines().filter(|l| !l.starts_with('#')).filter_map(|l| l.split_once('\t')).collect();
    let (mut now, tests) = (rust_files(&dir.join("now")), tests());
    let (mut ok, mut counts) = (true, BTreeMap::new());
    println!("what became of each stop:");
    for Stop { id } in &stops.stop {
        let (kind, rest) = decisions.remove(id.as_str()).and_then(|d| d.split_once(": ")).unwrap_or(("BARE", ""));
        let file = id.to_lowercase();
        let (fine, evidence) = match kind {
            "compiles" => {
                let there = now.remove(&file);
                let errors = if there { crate::compile::errors(&dir.join(format!("now/{file}.rs"))) } else { vec!["no such file".into()] };
                (errors.is_empty(), if errors.is_empty() { format!("now/{file}.rs compiles") } else { format!("now/{file}.rs DOES NOT COMPILE: {}", errors.join(" ")) })
            }
            "runs" => {
                let name = rest.split(':').next().unwrap();
                let file = if name.contains('/') { format!("../{name}") } else { format!("expected/{name}.txt") };
                let output = crate::sketch().join(&file).exists();
                (output || tests.contains(&format!("fn {name}(")), if output { file.trim_start_matches("../").into() } else { format!("test `{name}`") })
            }
            "decided" | "open" => (!rest.is_empty(), rest.into()),
            _ => (false, String::new()),
        };
        ok &= fine;
        *counts.entry(kind).or_insert(0) += 1;
        println!("{id:<5} {:<9} {evidence}{}", kind, if fine { "" } else { "  WRONG" });
    }
    for left in decisions.keys().map(|k| (*k).to_owned()).chain(now) { println!("{left} belongs to no stop  WRONG"); ok = false; }
    println!("in all: {}", counts.iter().map(|(k, n)| format!("{n} {k}")).collect::<Vec<_>>().join(", "));
    println!("what must not compile:");
    for name in rust_files(&dir.join("refused")) {
        let file = dir.join(format!("refused/{name}.rs"));
        let text = fs::read_to_string(&file).unwrap();
        let (code, why) = text.lines().next().unwrap().trim_start_matches("// ").split_once(". ").unwrap();
        let errors = crate::compile::errors(&file);
        let fine = !errors.is_empty() && errors.iter().all(|e| e.contains(code));
        ok &= fine;
        println!("{name:<23} {code:<6} {why}{}", if fine { String::new() } else { format!("  WRONG: got {errors:?}") });
    }
    ok
}
