//! That a proved row is not true for want of a case, and that a goal is not met by doing nothing: `witness/PNN.tsv`
//! against what Lean wrote of the shape of each statement.
use crate::Report;
use crate::sources::{Shape, Sources, Status, lean_names};
use std::collections::BTreeSet;

fn shape(s: &Sources, name: &str) -> Shape { s.shapes.get(name).cloned().unwrap_or_default() }

/// The theorems of a proved row that have hypotheses.
pub fn conditional<'a>(s: &Sources, row: &'a Status) -> Vec<&'a str> {
    let all = if row.status == "proved" { lean_names(&row.source) } else { vec![] };
    all.into_iter().filter(|n| shape(s, n).hypotheses > 0).collect()
}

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
    let cases: BTreeSet<String> = by.iter().filter_map(|w| w.strip_prefix("case:")).flat_map(|n| shape(s, n).case).collect();
    let left: Vec<&str> = conditional(s, row).into_iter().filter(|n| !cases.contains(*n)).collect();
    if !left.is_empty() {
        return Some(format!("no case in which the hypotheses of `{}` hold together", left.join("`, `")));
    }
    let predicates = predicates(s, row);
    (by.is_empty() && !predicates.is_empty())
        .then(|| format!("`{}`: no wrong implementation that it rejects, and no word that it is no goal", predicates.join("`, `")))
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
                Err("it is no case: `case% THEOREM with ..` states one (lean/Shape.lean)".into())
            } else if !conditional.iter().any(|n| of.iter().any(|o| o == n)) {
                Err(format!("its hypotheses are those of `{}`, and the row states `{}`", of.join("`, `"), conditional.join("`, `")))
            } else {
                Ok(())
            }
        }
        ("rejects", pair) => {
            let (wrong, name) = pair.split_once('=').ok_or("it is rejects:IMPLEMENTATION=THEOREM")?;
            crate::formats::theorem(s, name)?;
            let predicates = predicates(s, row);
            let denies = shape(s, name).denies;
            let of = |d: &&crate::sources::Denied| d.predicates.iter().any(|p| predicates.contains(&p.as_str()));
            if !denies.iter().any(|d| of(&d)) {
                Err(format!("`{name}` denies none of `{}` without a hypothesis", predicates.join("`, `")))
            } else if !denies.iter().filter(of).any(|d| d.of.iter().any(|o| o == wrong)) {
                Err(format!("`{name}` does not deny it of `{wrong}`"))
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
