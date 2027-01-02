//! Everything a block can be filled from, read once.
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Component, Path, PathBuf};

/// One line of `lean/statements/<module>.jsonl`, written by Lean itself.
#[derive(Deserialize, Clone, Debug)]
pub struct Declaration {
    pub name: String,
    pub kind: String,
    pub axioms: Vec<String>,
    pub text: String,
    /// Of the elaborated statement with every definition it reaches.
    pub hash: String,
}

/// One line of `lean/shapes/<module>.jsonl`, written by Lean itself: what it has of these.
#[derive(Deserialize, Clone, Debug, Default)]
#[serde(default)]
pub struct Shape {
    pub name: String,
    /// At how many places a theorem has hypotheses.
    pub places: usize,
    /// How many more there would be with every definition opened, and not one.
    pub deeper: usize,
    /// The propositions that could not be opened, so that nobody knows whether there is an "if" in them.
    pub shut: Vec<String>,
    pub case: Vec<Case>,
    /// Each predicate that a theorem without hypotheses denies, and what it is denied of.
    pub denies: Vec<Denied>,
    /// A definition whose value is a proposition.
    pub predicate: bool,
}

/// The place of a theorem for which another one shows a case, and what that case does not show.
#[derive(Deserialize, Clone, Debug)]
pub struct Case {
    pub of: String,
    pub place: usize,
    pub lacks: Option<String>,
}

#[derive(Deserialize, Clone, Debug)]
pub struct Denied {
    pub predicate: String,
    pub of: Vec<String>,
}

/// A table: a line that starts with `# ` is a comment, and the last of them names the columns.
#[derive(Clone, Debug, Default)]
pub struct Table {
    pub columns: Vec<String>,
    pub rows: Vec<Vec<String>>,
}

impl Table {
    pub fn parse(text: &str) -> Result<Table, String> {
        let mut table = Table::default();
        for (n, line) in text.lines().enumerate() {
            let at = n + 1;
            if let Some(comment) = line.strip_prefix("# ") {
                if !table.rows.is_empty() {
                    return Err(format!("line {at}: a comment below the first row"));
                }
                table.columns = comment.split('\t').map(str::to_owned).collect();
                continue;
            }
            let row: Vec<String> = line.split('\t').map(str::to_owned).collect();
            if row.len() != table.columns.len() {
                return Err(format!("line {at}: {} columns, and the header has {}", row.len(), table.columns.len()));
            }
            if row.iter().any(|c| c.is_empty() || c.trim() != c) {
                return Err(format!("line {at}: an empty cell, or space around one"));
            }
            table.rows.push(row);
        }
        if table.columns.len() < 2 { Err("no header `# column<tab>column`".into()) } else { Ok(table) }
    }
}

#[derive(Clone, Debug)]
pub struct Status {
    pub page: String,
    pub label: String,
    pub status: String,
    pub source: Vec<String>,
    pub statement: String,
    pub note: String,
}

/// What shows that a row is not empty.
#[derive(Clone, Debug)]
pub struct Witness {
    pub page: String,
    pub label: String,
    pub by: Vec<String>,
}

#[derive(Clone, Debug)]
pub struct Regress {
    pub page: String,
    pub id: String,
    pub kind: String,
    pub name: String,
    pub old: String,
    pub new: String,
    pub statement: String,
}

#[derive(Clone, Debug)]
pub struct Attack {
    pub family: String,
    pub id: String,
    pub old: String,
    pub new: String,
    pub old_answer: String,
    pub new_answer: String,
}

pub struct Sources {
    pub repo: PathBuf,
    pub spec: PathBuf,
    pub lean: BTreeMap<String, Declaration>,
    pub shapes: BTreeMap<String, Shape>,
    pub status: Vec<Status>,
    pub witness: Vec<Witness>,
    pub regress: Vec<Regress>,
    pub attacks: Vec<Attack>,
    pub stops: BTreeSet<String>,
    /// Stops that `sketch/stops/decisions.tsv` answers.
    pub decided: BTreeSet<String>,
    /// Stops that are open there, with what it says of them.
    pub open: BTreeMap<String, String>,
    /// The map, the engineering pages and the wiki pages, in order.
    pub pages: Vec<PathBuf>,
}

pub const STATUS: [&str; 5] = ["label", "status", "source", "statement", "note"];
pub const WITNESS: [&str; 2] = ["label", "by"];
pub const REGRESS: [&str; 6] = ["id", "kind", "name", "old", "new", "statement"];
pub const ATTACKS: [&str; 11] = [
    "id",
    "statement",
    "old",
    "new",
    "origin",
    "rank",
    "query",
    "old answer",
    "new answer",
    "shown functions",
    "in the compiled form",
];

pub fn files(dir: &Path, extension: &str) -> Vec<PathBuf> {
    let Ok(entries) = std::fs::read_dir(dir) else { return vec![] };
    let paths = entries.map(|e| e.expect("a directory entry").path());
    let mut all: Vec<PathBuf> = paths.filter(|p| p.extension().is_some_and(|e| e == extension)).collect();
    all.sort();
    all
}

pub fn stem(file: &Path) -> String { file.file_stem().unwrap_or_default().to_string_lossy().into_owned() }

pub fn squeeze(s: &str) -> String { s.split_whitespace().collect::<Vec<_>>().join(" ") }

/// The names after `lean:` in a list of sources.
pub fn lean_names(sources: &[String]) -> Vec<&str> { sources.iter().filter_map(|s| s.strip_prefix("lean:")).collect() }

fn listed(cell: &str) -> Vec<String> {
    if cell == "-" { vec![] } else { cell.split("; ").map(str::to_owned).collect() }
}

impl Regress {
    /// `excluded by lean:A; run:B` shows its new outcome by A and B.
    pub fn shown_by(&self) -> Vec<String> {
        self.new.split_once(" by ").map(|(_, by)| listed(by)).unwrap_or_default()
    }

    /// Every Lean name the row rests on.
    pub fn lean(&self) -> Vec<String> {
        let own = (self.kind == "lean").then(|| self.name.clone());
        own.into_iter().chain(lean_names(&self.shown_by()).into_iter().map(str::to_owned)).collect()
    }
}

impl Sources {
    pub fn load(repo: &Path) -> Result<Sources, Vec<String>> {
        let spec = repo.join("spec/3.0");
        let docs = repo.join("docs");
        let mut errors = vec![];
        let mut pages: Vec<PathBuf> = [docs.join("architecture/3.0.md")].into_iter().filter(|p| p.exists()).collect();
        pages.extend(files(&docs.join("architecture/3.0"), "md"));
        pages.extend(files(&docs.join("wiki/3.0"), "md"));
        let mut s = Sources {
            repo: repo.to_path_buf(),
            spec: spec.clone(),
            lean: BTreeMap::new(),
            shapes: BTreeMap::new(),
            status: vec![],
            witness: vec![],
            regress: vec![],
            attacks: vec![],
            stops: BTreeSet::new(),
            decided: BTreeSet::new(),
            open: BTreeMap::new(),
            pages,
        };
        for file in files(&spec.join("lean/statements"), "jsonl") {
            for (n, line) in std::fs::read_to_string(&file).expect("statements").lines().enumerate() {
                match serde_json::from_str::<Declaration>(line) {
                    Ok(d) => drop(s.lean.insert(d.name.clone(), d)),
                    Err(e) => errors.push(format!("{}: line {}: {e}", s.name(&file), n + 1)),
                }
            }
        }
        for file in files(&spec.join("lean/shapes"), "jsonl") {
            for (n, line) in std::fs::read_to_string(&file).expect("shapes").lines().enumerate() {
                match serde_json::from_str::<Shape>(line) {
                    Ok(d) => drop(s.shapes.insert(d.name.clone(), d)),
                    Err(e) => errors.push(format!("{}: line {}: {e}", s.name(&file), n + 1)),
                }
            }
        }
        for file in files(&spec.join("witness"), "tsv") {
            for [label, by] in s.rows(&file, WITNESS, &mut errors) {
                s.witness.push(Witness { page: stem(&file), label, by: listed(&by) });
            }
        }
        for file in files(&spec.join("status"), "tsv") {
            for [label, status, source, statement, note] in s.rows(&file, STATUS, &mut errors) {
                let (page, source) = (stem(&file), listed(&source));
                s.status.push(Status { page, label, status, source, statement, note });
            }
        }
        for file in files(&spec.join("regress"), "tsv") {
            for [id, kind, name, old, new, statement] in s.rows(&file, REGRESS, &mut errors) {
                s.regress.push(Regress { page: stem(&file), id, kind, name, old, new, statement });
            }
        }
        for file in files(&spec.join("attacks/attacks.d"), "tsv") {
            for [id, _, old, new, _, _, _, old_answer, new_answer, _, _] in s.rows(&file, ATTACKS, &mut errors) {
                s.attacks.push(Attack { family: stem(&file), id, old, new, old_answer, new_answer });
            }
        }
        if let Ok(text) = std::fs::read_to_string(spec.join("sketch/stops/stops.toml")) {
            match text.parse::<toml::Table>() {
                Ok(t) => {
                    let stops = t.get("stop").and_then(|s| s.as_array()).into_iter().flatten();
                    s.stops.extend(stops.filter_map(|stop| stop.get("id")?.as_str().map(str::to_owned)));
                }
                Err(e) => errors.push(format!("sketch/stops/stops.toml: {}", e.message())),
            }
        }
        let decisions = spec.join("sketch/stops/decisions.tsv");
        if decisions.exists() {
            let rows = s.rows(&decisions, ["id", "decision"], &mut errors);
            // An `open` line says what would settle the stop, so the stop is still owed.
            for [id, decision] in rows {
                if decision.starts_with("open:") { s.open.insert(id, decision); } else { s.decided.insert(id); }
            }
        }
        if errors.is_empty() { Ok(s) } else { Err(errors) }
    }

    fn rows<const N: usize>(&self, file: &Path, columns: [&str; N], errors: &mut Vec<String>) -> Vec<[String; N]> {
        let text = std::fs::read_to_string(file).expect("a listed table");
        match Table::parse(&text) {
            Ok(t) if t.columns == columns => {
                return t.rows.into_iter().map(|r| r.try_into().expect("as many cells as columns")).collect();
            }
            Ok(t) => errors.push(format!("{}: the columns are {:?} and not {columns:?}", self.name(file), t.columns)),
            Err(e) => errors.push(format!("{}: {e}", self.name(file))),
        }
        vec![]
    }

    /// The path of a file as messages show it.
    pub fn name(&self, file: &Path) -> String { file.strip_prefix(&self.repo).unwrap_or(file).display().to_string() }

    pub fn row(&self, label: &str) -> Option<&Status> { self.status.iter().find(|s| s.label == label) }

    /// The wiki page of a table `PNN`.
    pub fn wiki(&self, page: &str) -> Option<&PathBuf> {
        let start = format!("3.0-{}-", page.trim_start_matches('P'));
        self.pages.iter().find(|p| stem(p).starts_with(&start))
    }

    /// One number for what several Lean declarations say. `-` when there are none or one is missing.
    pub fn pin(&self, names: &[String]) -> String {
        let mut h: u64 = 0xcbf2_9ce4_8422_2325;
        for n in names {
            let Some(d) = self.lean.get(n) else { return "-".into() };
            for b in format!("{n}={}\n", d.hash).bytes() {
                h = (h ^ u64::from(b)).wrapping_mul(0x100_0000_01b3);
            }
        }
        if names.is_empty() { "-".into() } else { format!("{h:016x}") }
    }

    /// The attacks that `family=count` or a single id names.
    pub fn attack(&self, name: &str) -> Result<Vec<&Attack>, String> {
        let Some((family, count)) = name.split_once('=') else {
            let found: Vec<_> = self.attacks.iter().filter(|a| a.id == name).collect();
            return if found.is_empty() { Err(format!("no attack `{name}`")) } else { Ok(found) };
        };
        let found: Vec<_> = self.attacks.iter().filter(|a| a.family == family).collect();
        if found.is_empty() {
            Err(format!("no family of attacks `{family}`"))
        } else if count != found.len().to_string() {
            Err(format!("the family `{family}` has {} programs and not {count}", found.len()))
        } else {
            Ok(found)
        }
    }

    /// The lines of a recorded output that begin with the key, whatever the width of its columns, each followed by
    /// its indented lines when it ends with a colon. Without a key, the whole file.
    pub fn output(&self, file_and_key: &str) -> Result<Vec<String>, String> {
        let (file, key) = file_and_key.split_once('#').unwrap_or((file_and_key, ""));
        let text = std::fs::read_to_string(self.inside(file)?).map_err(|e| format!("{file}: {e}"))?;
        let key = squeeze(key);
        let (mut found, mut below) = (vec![], false);
        for line in text.lines() {
            if squeeze(line).starts_with(&key) {
                below = line.ends_with(':');
                found.push(line.trim_end().to_owned());
            } else if below && line.starts_with(' ') {
                found.push(line.trim_end().to_owned());
            } else {
                below = false;
            }
        }
        if found.is_empty() { Err(format!("{file} has no line that begins with `{key}`")) } else { Ok(found) }
    }

    /// A path below `spec/3.0`, and nowhere else.
    pub fn inside(&self, file: &str) -> Result<PathBuf, String> {
        let plain = Path::new(file).components().all(|c| matches!(c, Component::Normal(_)));
        if plain { Ok(self.spec.join(file)) } else { Err(format!("{file} is not a path below spec/3.0")) }
    }
}
