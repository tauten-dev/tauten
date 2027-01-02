//! That a proved row is not true for want of a case, and that a goal is not met by doing nothing: `witness/PNN.tsv`
//! against what Lean wrote of the shape of each statement.
use crate::Report;
use crate::sources::{Case, Shape, Sources, Status, lean_names};
use std::collections::BTreeSet;

/// What Lean wrote of a name. A name without a line has no shape here, and `owed` says so.
fn shape(s: &Sources, name: &str) -> Shape { s.shapes.get(name).cloned().unwrap_or_default() }

/// The theorems of a proved row that have hypotheses, before their conclusion or inside it.
pub fn conditional<'a>(s: &Sources, row: &'a Status) -> Vec<&'a str> {
    let all = if row.status == "proved" { lean_names(&row.source) } else { vec![] };
    all.into_iter().filter(|n| shape(s, n).places > 0).collect()
}

/// Has the row a place that is seen only when more than one definition is opened?
pub fn deeper(s: &Sources, row: &Status) -> bool { row.status == "proved" && lean_names(&row.source).iter().any(|n| shape(s, n).deeper > 0) }

/// The predicates that a row defines.
pub fn predicates<'a>(s: &Sources, row: &'a Status) -> Vec<&'a str> {
    let all = if row.status == "defined" { lean_names(&row.source) } else { vec![] };
    all.into_iter().filter(|n| shape(s, n).predicate).collect()
}

pub fn by<'a>(s: &'a Sources, row: &Status) -> &'a [String] {
    s.witness.iter().find(|w| w.label == row.label).map_or(&[], |w| &w.by)
}

/// What a row still owes, in words.
pub fn owed(s: &Sources, row: &Status) -> Option<String> {
    let by = by(s, row);
    // What nobody looked at, and what could not be opened, is owed before anything else is asked.
    let rests = if ["proved", "defined"].contains(&row.status.as_str()) { lean_names(&row.source) } else { vec![] };
    let unread: Vec<String> = rests.iter().filter_map(|n| match s.shapes.get(*n) {
        None if s.lean.get(*n).is_none_or(|d| ["theorem", "def", "structure", "inductive"].contains(&d.kind.as_str())) => Some(format!("`{n}`: its shape was not read")),
        Some(x) if !x.shut.is_empty() => Some(format!("`{n}`: nobody can say whether there is an \"if\" in `{}`", x.shut.join("`, `"))),
        _ => None,
    }).collect();
    if !unread.is_empty() {
        return Some(unread.join("; "));
    }
    let cases: Vec<(&str, Case)> = by.iter().filter_map(|w| w.strip_prefix("case:")).flat_map(|n| shape(s, n).case.into_iter().map(move |c| (n, c))).collect();
    let mut left = vec![];
    for name in conditional(s, row) {
        let places = shape(s, name).places;
        for place in 1..=places {
            let mut here = cases.iter().filter(|(_, c)| c.of == name && c.place == place).peekable();
            if here.clone().any(|(_, c)| c.lacks.is_none()) {
                continue;
            }
            let of = if places == 1 { format!("`{name}`") } else { format!("`{name}` at {place} of {places}") };
            left.push(match here.peek() {
                Some((by, Case { lacks: Some(lacks), .. })) => format!("{of}: `{by}` {}", lacks.split_whitespace().collect::<Vec<_>>().join(" ")),
                _ => of,
            });
        }
    }
    if !left.is_empty() {
        return Some(format!("no case in which the hypotheses hold together of {}", left.join("; ")));
    }
    let predicates = predicates(s, row);
    if by.is_empty() && !predicates.is_empty() {
        return Some(format!("`{}`: no wrong implementation that it rejects, and no word that it is no goal", predicates.join("`, `")));
    }
    let weak: Vec<String> = by.iter().filter_map(|w| rejection(s, &predicates, w.strip_prefix("rejects:")?.split_once('=')?).err()).collect();
    (!weak.is_empty()).then(|| weak.join("; "))
}

/// Does the theorem say exactly that the goal is false of the implementation?
fn rejection(s: &Sources, predicates: &[&str], (wrong, name): (&str, &str)) -> Result<(), String> {
    let denies = shape(s, name).denies;
    let mut of = denies.iter().filter(|d| predicates.contains(&d.predicate.as_str())).peekable();
    if of.peek().is_none() {
        Err(format!("`{name}` is the denial of none of `{}`, or has a hypothesis", predicates.join("`, `")))
    } else if !of.any(|d| d.of.iter().any(|o| o == wrong)) {
        Err(format!("`{name}` does not deny it of `{wrong}`"))
    } else {
        Ok(())
    }
}

pub fn check(s: &Sources, report: &mut Report) {
    let mut seen = BTreeSet::new();
    for w in &s.witness {
        let place = format!("witness/{}.tsv: {}", w.page, w.label);
        let mut red = |e: String| report.errors.push(format!("{place}: {e}"));
        if !seen.insert(&w.label) {
            red("the label has two rows".into());
        }
        let Some(row) = s.row(&w.label).filter(|r| r.page == w.page) else {
            red(format!("no such row in status/{}.tsv", w.page));
            continue;
        };
        if w.by.is_empty() {
            red("names nothing; leave the row out".into());
        }
        for by in &w.by {
            if let Err(e) = shows(s, row, by, w.by.len() == 1) {
                red(format!("{by}: {e}"));
            }
        }
    }
    report.no_case = s.status.iter().filter_map(|r| Some(format!("status/{}.tsv: {}: {}", r.page, r.label, owed(s, r)?))).collect();
}

fn shows(s: &Sources, row: &Status, by: &str, alone: bool) -> Result<(), String> {
    match by.split_once(':').unwrap_or((by, "")) {
        ("case", name) => {
            crate::formats::theorem(s, name)?;
            let (of, conditional) = (shape(s, name).case, conditional(s, row));
            if conditional.is_empty() {
                Err("the row has no proved statement with hypotheses".into())
            } else if of.is_empty() {
                Err("it is no case: `case% THEOREM covering ..` states one (lean/Shape.lean)".into())
            } else if !of.iter().any(|c| conditional.contains(&c.of.as_str())) {
                let of: BTreeSet<&str> = of.iter().map(|c| c.of.as_str()).collect();
                Err(format!("its hypotheses are those of `{}`, and the row states `{}`", of.into_iter().collect::<Vec<_>>().join("`, `"), conditional.join("`, `")))
            } else {
                Ok(())
            }
        }
        ("rejects", pair) => {
            let (wrong, name) = pair.split_once('=').ok_or("it is rejects:IMPLEMENTATION=THEOREM")?;
            crate::formats::theorem(s, name)?;
            if !s.lean.contains_key(wrong) {
                Err(format!("no Lean declaration `{wrong}`"))
            } else if predicates(s, row).is_empty() {
                Err("the row defines no predicate".into())
            } else {
                Ok(())
            }
        }
        ("no-goal", "") if !alone => Err("it stands alone".into()),
        ("no-goal", "") if predicates(s, row).is_empty() => Err("the row defines no predicate".into()),
        ("no-goal", "") => Ok(()),
        _ => Err("one of case:THEOREM, rejects:IMPLEMENTATION=THEOREM, no-goal".into()),
    }
}
