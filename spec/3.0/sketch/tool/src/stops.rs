//! `stops/stops.toml`: every point at which a skeleton could not go on. A stop has evidence that this program checks:
//! a file that must fail to compile with a stated code, or a test or exploration of the sketch that shows it.

use serde::Deserialize;

#[derive(Deserialize)]
struct Stops { stop: Vec<Stop> }
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Stop {
    id: String,
    /// What the program has to do.
    must: String,
    /// The rule or the missing item, with its place.
    forbids: String,
    /// PROPOSED, the smallest addition.
    add: String,
    /// Which of the three variants removes it: `configure`, `stated`, `modes`.
    #[serde(default)] variant: String,
    /// Whether the two outside reviews had it.
    known: bool,
    /// A probe and its error code, or a test by name.
    #[serde(default)] probe: String,
    #[serde(default)] code: String,
    #[serde(default)] test: String,
    /// A program of the sketch whose recorded output shows it.
    #[serde(default)] run: String,
}

pub fn run(markdown: bool) -> bool {
    let dir = crate::sketch().join("stops");
    let stops: Stops = toml::from_str(&std::fs::read_to_string(dir.join("stops.toml")).unwrap()).unwrap();
    let mut sources = String::new();
    for c in ["batch", "interactive", "cargo-tauten", "pool", "publish"] {
        for f in std::fs::read_dir(crate::sketch().join(c).join("src")).unwrap() { sources += &std::fs::read_to_string(f.unwrap().path()).unwrap(); }
    }
    let mut ok = true;
    let mut probes = std::collections::BTreeSet::new();
    let mut group = ' ';
    for s in &stops.stop {
        if markdown && !s.id.starts_with(group) {
            group = s.id.chars().next().unwrap();
            println!("\n| | It must | What forbids it, or is missing | Smallest addition (proposed) | Variant | In the reviews | Evidence |\n|---|---|---|---|---|---|---|");
        }
        let (fine, evidence) = if !s.probe.is_empty() {
            probes.insert(s.probe.clone());
            let errors = crate::compile(&dir.join(&s.probe), false);
            let only = !errors.is_empty() && errors.iter().all(|e| e.contains(&s.code));
            (only, format!("{} fails with {}{}", s.probe, s.code, if only { "".into() } else { format!(", BUT GOT {errors:?}") }))
        } else if !s.test.is_empty() {
            let found = sources.contains(&format!("fn {}(", s.test));
            (found, format!("test `{}`{}", s.test, if found { "" } else { " NOT FOUND" }))
        } else if !s.run.is_empty() {
            (crate::sketch().join("expected").join(format!("{}.txt", s.run)).exists(), format!("output `expected/{}.txt`", s.run))
        } else {
            (true, "by reading".into())
        };
        ok &= fine;
        if markdown {
            println!("| {} | {} | {} | {} | {} | {} | {evidence} |", s.id, s.must, s.forbids, s.add, if s.variant.is_empty() { "-" } else { &s.variant }, if s.known { "yes" } else { "**no**" });
        } else {
            println!("{:<5} {:<5} {evidence}", s.id, if fine { "ok" } else { "WRONG" });
        }
    }
    for f in std::fs::read_dir(&dir).unwrap() {
        let f = f.unwrap().file_name().into_string().unwrap();
        if f.ends_with(".rs") && !probes.contains(&f) { println!("{f} belongs to no stop"); ok = false; }
    }
    if !markdown {
        for (p, t) in [("A", "any product"), ("B", "sketch-batch"), ("T", "sketch-cargo-tauten"), ("I", "sketch-interactive"), ("X", "the two examples")] {
            let of: Vec<&Stop> = stops.stop.iter().filter(|s| s.id.starts_with(p)).collect();
            println!("{t}: {} stops, {} not in the reviews", of.len(), of.iter().filter(|s| !s.known).count());
        }
    }
    ok
}
