//! Every program of `spec/3.0/attacks/corpus` whose recorded row asks about rule B or rule C: the crates here have to give the answer
//! that the prototype gave. The rows are in `attacks.d/`; the result is recorded in `v3/recorded/corpus.tsv`.
mod common;
use common::{check, copy, directory, last, recorded, repository};
use std::collections::BTreeSet;
use std::fs;
use tauten_rules::{Judged, Unit};

/// The rows that get another answer, each with the reason.
const DIFFERENT: &[(&str, &str)] = &[
    ("e4-const-fn-table", HOLDS),
    ("e4-fnptr-subtype", HOLDS),
    ("e4-code-under-a-clone", HOLDS),
    ("e4-code-under-a-format", HOLDS),
    ("e4-one-line-each", HOLDS),
    ("e4-one-trait-each", HOLDS),
    ("i-before-main", HOLDS),
    ("i-build-environment", PLACE),
    ("s-static-dyn-cell", HOLDS),
    ("s-atomic-static", HOLDS),
    ("s-once-lock", HOLDS),
    ("s-thread-local", HOLDS),
    ("s-panicking", HOLDS),
    ("s-type-facts", REFUSED),
    ("s-const-cell", HOLDS),
    ("s-drop-code", HOLDS),
    ("s-lazy-lock", HOLDS),
];
/// The sketch has `type_name` on its list. The text that it gives is the choice of the compiler and no part of a value, so the crates
/// refuse it by name (#567): here alone something that the sketch accepts is refused.
const REFUSED: &str = "`type_name` is refused by name";
/// The sketch notes a variable that the build reads, and the crates refuse the macro that reads it (#567).
const PLACE: &str = "a macro in it reads the build";
/// The sketch says nothing of what a constant or a static holds. The crates refuse one that holds no data, and name it beside what the
/// sketch says: a function or a cell in it is a way out of the crate.
const HOLDS: &str = "a constant or a static of it holds no data";

struct Row {
    id: String,
    library: bool,
    rule: String,
    subject: String,
    /// The part of the recorded answer that rule B or C gave.
    answer: String,
}

/// The regression rows of page 2, which is the page of both rules, name programs. None of them is left out here.
#[test]
fn the_rows_hold_every_program_of_page_2() {
    let text = fs::read_to_string(repository().join("spec/3.0/regress/P02.tsv")).unwrap();
    let named: BTreeSet<&str> = text.lines().map(|l| l.split('\t').collect::<Vec<_>>()).filter(|c| c.get(1) == Some(&"attack")).map(|c| c[2]).collect();
    let rows = rows();
    let here: BTreeSet<&str> = rows.iter().map(|r| r.id.as_str()).collect();
    assert!(named.len() > 60, "{}", named.len());
    assert_eq!(named.difference(&here).collect::<Vec<_>>(), Vec::<&&str>::new());
}

/// The rows about these two rules. The other rules are about constructs, obligations, boundaries and laws.
fn rows() -> Vec<Row> {
    let mut all = vec![];
    for family in ["b", "c", "e4", "i", "l", "n", "s"] {
        let file = repository().join(format!("spec/3.0/attacks/attacks.d/{family}.tsv"));
        let mut table = csv::ReaderBuilder::new().delimiter(b'\t').quoting(false).has_headers(false).comment(Some(b'#')).from_path(file).unwrap();
        for line in table.records() {
            let line = line.unwrap();
            let (query, answer) = (&line[6], &line[8]);
            let (library, query) = query.strip_prefix("lib:").map_or((false, query), |q| (true, q));
            let mut parts = query.split(':');
            let (rule, subject) = (parts.next().unwrap(), parts.next().unwrap_or(""));
            let part = match rule {
                "fragment" | "returns" | "shape" | "shape-by-fields" => Some(answer),
                // Rule I asks more; this is what the fragment says of the function as it is written, or of the items.
                "instances" => answer.split_once("as written ").map(|a| a.1),
                "reached" => answer.split_once(", items off the list ").map(|a| a.1),
                _ => None,
            };
            if let Some(part) = part {
                all.push(Row { id: line[0].into(), library, rule: rule.into(), subject: subject.into(), answer: part.into() });
            }
        }
    }
    all
}

fn set<'a>(names: impl Iterator<Item = &'a str>) -> String { format!("{{{}}}", names.collect::<BTreeSet<_>>().into_iter().collect::<Vec<_>>().join(",")) }

fn kinds(f: &Judged) -> String { set(f.effects.iter().map(|e| e.name()).chain(f.unknown.then_some("unknown"))) }

fn said(row: &Row, unit: &Unit) -> String {
    let named = |name: &str| unit.functions.iter().filter(|f| last(&f.definition) == name).collect::<Vec<_>>();
    let first = || named(&row.subject)[0];
    let shape = |f: &Judged| set(f.shape.iter().map(|s| s.name()));
    let items = set(unit.items.iter().map(|i| i.name.as_str()));
    match row.rule.as_str() {
        "fragment" => {
            let mut answers: Vec<String> = vec![];
            for f in row.subject.split('+').flat_map(named) {
                let mut a = kinds(f);
                if !f.shape.is_empty() {
                    a += &format!(", not of kernel shape {}", shape(f));
                }
                if !unit.items.is_empty() {
                    a += &format!(", items off the list {items}");
                }
                if !unit.environment.is_empty() {
                    a += &format!(", the build reads {}", set(unit.environment.iter().map(|e| e.0.as_str())));
                }
                answers.push(a);
            }
            if answers.iter().all(|a| *a == answers[0]) {
                answers.truncate(1);
            }
            answers.join(" | ")
        }
        "returns" => match first().effects.is_empty() && !first().unknown {
            true => "discharged by the rule".into(),
            false => "an engine is owed".into(),
        },
        "shape" | "shape-by-fields" => match first().shape.is_empty() {
            true => "kernel shape".into(),
            false => format!("not kernel shape {}", shape(first())),
        },
        "instances" => kinds(first()),
        "reached" => items,
        other => panic!("no rule {other}"),
    }
}

/// Does each part of the answer begin with the recorded one, or for a list of items hold each of them?
fn contains(now: &str, recorded: &str) -> bool {
    let list = |s: &str| s.strip_prefix('{').and_then(|s| s.strip_suffix('}')).map(|s| s.split(',').map(str::to_owned).collect::<BTreeSet<_>>());
    let (n, mut r) = (now.split(" | ").collect::<Vec<_>>(), recorded.split(" | ").collect::<Vec<_>>());
    if r.len() == 1 {
        r = vec![r[0]; n.len()];
    }
    let in_list = matches!((list(now), list(recorded)), (Some(n), Some(r)) if r.is_subset(&n));
    in_list || n.len() == r.len() && n.iter().zip(r).all(|(n, r)| n.starts_with(r))
}

#[test]
fn every_program_gets_the_recorded_answer() {
    let (rows, dir, from) = (rows(), directory("corpus"), repository().join("spec/3.0/attacks"));
    for part in ["deps", "stand-ins"] {
        copy(&from.join(part), &dir.join(part));
    }
    let ids: BTreeSet<&str> = rows.iter().map(|r| r.id.as_str()).collect();
    for id in &ids {
        copy(&from.join("corpus").join(id), &dir.join("corpus").join(id));
    }
    fs::copy(from.join("Cargo.toml"), dir.join("Cargo.toml")).unwrap();
    let names: Vec<String> = ids.iter().map(|i| format!("{i:?}")).collect();
    // The recorded answers are about the build for development, so that one is listed.
    fs::write(dir.join("tauten.toml"), format!("kernels = [{}]\n[[released]]\nprofile = \"dev\"\n", names.join(", "))).unwrap();

    let ran = check(&dir);
    assert_eq!(ran.code, 1, "{}", ran.err);
    let units = &ran.result.as_ref().unwrap().1;
    let mut table = String::from("# id\tquery\trecorded answer\tanswer of the crates\t\n");
    let mut different = vec![];
    for r in &rows {
        // A package has the same name as its units; the library and the program differ in `main`.
        let unit = units.iter().find(|u| u.package == r.id && r.library != u.functions.iter().any(|f| f.definition == "main"));
        let now = said(r, unit.unwrap_or_else(|| panic!("no unit of {}", r.id)));
        // What is explained is an addition, and nothing of the recorded answer is missing.
        let same = now == r.answer;
        let refused = DIFFERENT.contains(&(r.id.as_str(), REFUSED)) && (r.answer.as_str(), now.as_str()) == ("{}", "{unknown}");
        assert!(same || refused || contains(&now, &r.answer), "{}: {now}", r.id);
        table += &format!("{}\t{}:{}\t{}\t{}\t{}\n", r.id, r.rule, r.subject, r.answer, now, if same { "same" } else { "DIFFERENT" });
        if !same {
            different.push(r.id.as_str());
        }
    }
    table += &format!("# {} programs, {} rows, {} the same, {} different\n", ids.len(), rows.len(), rows.len() - different.len(), different.len());
    let explained: Vec<&str> = DIFFERENT.iter().map(|d| d.0).collect();
    assert!(different == explained, "{table}");
    recorded("corpus.tsv", &table);
}
