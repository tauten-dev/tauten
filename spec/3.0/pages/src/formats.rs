//! The rules of the two tables, `status/PNN.tsv` and `regress/PNN.tsv`, and of the attack tables they rest on.
use crate::Report;
use crate::sources::{Attack, Regress, Sources, Status, lean_names, squeeze};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

/// What a page may call a statement with this status; nothing for one that is not true as written.
pub fn called(status: &str) -> Option<&'static str> {
    Some(match status {
        "proved" => "theorem",
        "argued" => "argument",
        "assumed" => "assumption",
        "defined" => "definition",
        "open" => "open",
        _ => return None,
    })
}

const STATUSES: [&str; 6] = ["proved", "refuted", "argued", "assumed", "defined", "open"];
const AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];
const OLD: [&str; 4] = ["BREAKS", "caught", "holds", "refused"];
const NEW: [&str; 7] = ["BREAKS", "caught", "holds", "refused", "passes", "outside", "unknown"];

pub fn is_label(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_alphanumeric())
        && s.ends_with(|c: char| c.is_ascii_alphanumeric() || c == '\'')
        && s.chars().all(|c| c.is_ascii_alphanumeric() || ".'-".contains(c))
}

/// The issues that a text names, as `#12`, each once.
pub fn issues(text: &str) -> BTreeSet<u32> {
    let after = text.split('#').skip(1);
    after.filter_map(|t| t[..t.find(|c: char| !c.is_ascii_digit()).unwrap_or(t.len())].parse().ok()).collect()
}

pub fn check(s: &Sources, report: &mut Report) {
    crate::witness::check(s, report);
    let mut red = |place: String, e: String| report.errors.push(format!("{place}: {e}"));
    attacks(s, &mut red);
    let mut labels = BTreeSet::new();
    for row in &s.status {
        let place = format!("status/{}.tsv: {}", row.page, row.label);
        if !is_label(&row.label) {
            red(place.clone(), "a label has letters, digits, `.`, `-` and `'` only".into());
        }
        if !labels.insert(&row.label) {
            red(place.clone(), "the label has two rows".into());
        }
        status(s, row).into_iter().for_each(|e| red(place.clone(), e));
        let names: Vec<String> = lean_names(&row.source).into_iter().map(str::to_owned).collect();
        pinned(s, &names, &row.statement, &row.label).into_iter().for_each(|e| red(place.clone(), e));
    }
    let (mut ids, mut names) = (BTreeSet::new(), BTreeSet::new());
    let mut owed = vec![];
    for row in &s.regress {
        let place = format!("regress/{}.tsv: {}", row.page, row.id);
        if !row.id.starts_with(&format!("{}-", row.page.replacen('P', "R", 1))) || !ids.insert(&row.id) {
            red(place.clone(), "an id is `RNN-` and a number, NN the page's, and has one row".into());
        }
        if !names.insert((&row.kind, &row.name)) {
            red(place.clone(), format!("`{}` has two rows", row.name));
        }
        match regress(s, row) {
            Ok(true) => {}
            Ok(false) => owed.push(format!("{place}: {} {}: {} is required", row.kind, row.name, row.new)),
            Err(e) => red(place.clone(), e),
        }
        pinned(s, &row.lean(), &row.statement, &row.id).into_iter().for_each(|e| red(place.clone(), e));
    }
    // Nothing that was ever shown against a statement may be left out.
    let mut needed: Vec<(&str, &str)> = s.attacks.iter().map(|a| ("attack", a.id.as_str())).collect();
    needed.extend(s.stops.iter().map(|id| ("sketch", id.as_str())));
    for row in s.status.iter().filter(|r| r.status == "refuted") {
        needed.extend(lean_names(&row.source).into_iter().map(|n| ("lean", n)));
    }
    needed.sort_unstable();
    needed.dedup();
    for (kind, name) in needed {
        if !s.regress.iter().any(|r| r.kind == kind && r.name == name) {
            red("regress/".into(), format!("no row for the {kind} `{name}`"));
        }
    }
    report.owed = owed;
    // Whatever is open has an issue, in which somebody can take it up.
    let rows = s.status.iter().filter(|r| r.status == "open").map(|r| (format!("status/{}.tsv: {}", r.page, r.label), &r.note));
    let stops = s.open.iter().map(|(id, text)| (format!("sketch/stops/decisions.tsv: {id}"), text));
    for (place, text) in rows.chain(stops) {
        let named: Vec<String> = issues(text).iter().map(|n| format!(" #{n}")).collect();
        if named.is_empty() {
            report.no_issue.push(place.clone());
        }
        report.open.push(place + &named.concat());
    }
}

/// The statement behind a row is the one that was read when the row was written.
fn pinned(s: &Sources, names: &[String], recorded: &str, row: &str) -> Option<String> {
    let now = s.pin(names);
    (now != recorded).then(|| {
        format!(
            "the Lean statement is not the one this row was written for (recorded {recorded}, now {now}); read it, \
             correct the row, and accept it with build.sh --pin {row}"
        )
    })
}

pub fn theorem<'a>(s: &'a Sources, name: &str) -> Result<&'a crate::sources::Declaration, String> {
    let d = s.lean.get(name).ok_or_else(|| format!("no Lean declaration `{name}`"))?;
    if d.kind != "theorem" {
        return Err(format!("`{name}` is a {} and not a theorem", d.kind));
    }
    if let Some(a) = d.axioms.iter().find(|a| !AXIOMS.contains(&a.as_str())) {
        return Err(format!("`{name}` rests on the axiom {a}"));
    }
    if squeeze(&d.text) == format!("theorem {name} : True") {
        return Err(format!("`{name}` states `True`"));
    }
    Ok(d)
}

fn status(s: &Sources, row: &Status) -> Vec<String> {
    let mut errors = vec![];
    if !STATUSES.contains(&row.status.as_str()) {
        return vec![format!("no status `{}`; one of {STATUSES:?}", row.status)];
    }
    let (mut lean, mut shown, mut breaks) = (0, 0, 0);
    for source in &row.source {
        let (kind, name) = source.split_once(':').unwrap_or((source, ""));
        let found = match kind {
            "lean" if row.status == "defined" => match s.lean.get(name) {
                Some(d) if d.kind != "theorem" => Ok(()),
                Some(_) => Err(format!("`{name}` is a theorem and not a definition")),
                None => Err(format!("no Lean declaration `{name}`")),
            },
            "lean" => theorem(s, name).map(|_| lean += 1),
            "attack" => s.attack(name).map(|all| {
                shown += all.len();
                breaks += all.iter().filter(|a| a.old == "BREAKS").count();
                if row.status == "argued" {
                    errors.extend(all.iter().filter(|a| a.new == "BREAKS" && !open(s, a)).map(|a| {
                        format!("argued, and `{}` breaks it under the new rules with no open row of its own", a.id)
                    }));
                }
            }),
            "run" => s.output(name).map(|_| shown += 1),
            "code" => name.split_once('#').ok_or("code:PATH#ITEM".to_owned()).and_then(|(path, item)| {
                crate::render::item(s, path, item).map(drop)
            }),
            "table" => s.inside(name).and_then(|p| {
                if p.is_file() { Ok(()) } else { Err(format!("no table {name}")) }
            }),
            "trusted" => match s.row(name) {
                Some(t) if t.status == "assumed" && t.page == "P09" => Ok(()),
                _ => Err(format!("`{name}` is no row of the trusted base, status/P09.tsv")),
            },
            _ => Err(format!("no kind of source `{source}`; lean:, attack:, run:, code:, table: or trusted:")),
        };
        errors.extend(found.err());
    }
    let only = |kinds: &[&str]| row.source.iter().all(|s| kinds.iter().any(|k| s.starts_with(k)));
    let wrong = match row.status.as_str() {
        "proved" if lean == 0 || !only(&["lean:"]) => "proved needs theorems of the Lean project, and nothing else",
        "refuted" if lean + shown == 0 || !only(&["lean:", "attack:", "run:"]) => {
            "refuted needs a countermodel: a theorem, an attack that breaks it or a recorded run"
        }
        "refuted" if row.source.iter().all(|s| s.starts_with("attack:")) && breaks == 0 => {
            "refuted, and none of its attacks ever broke it"
        }
        "argued" if shown == 0 || !only(&["attack:", "run:"]) => "argued needs a corpus: attacks or recorded runs",
        "assumed" if row.source.is_empty() || !only(&["trusted:"]) => "assumed needs a row of the trusted base",
        "defined" if row.source.is_empty() || !only(&["lean:", "code:", "table:"]) => {
            "defined needs its definition: lean:, code: or table:"
        }
        _ => return errors,
    };
    errors.push(wrong.to_owned());
    errors
}

/// An attack may go on breaking only where a row says so.
fn open(s: &Sources, attack: &Attack) -> bool {
    let id = format!("attack:{}", attack.id);
    s.status.iter().any(|r| r.status == "open" && r.source.contains(&id))
}

fn attacks(s: &Sources, red: &mut impl FnMut(String, String)) {
    let mut seen = BTreeMap::new();
    let refused = crate::sources::files(&s.spec.join("attacks/refused"), "rs");
    let mut programs: BTreeSet<String> = refused.iter().map(|p| crate::sources::stem(p)).collect();
    for entry in std::fs::read_dir(s.spec.join("attacks/corpus")).into_iter().flatten().flatten() {
        programs.insert(entry.file_name().to_string_lossy().into_owned());
    }
    for a in &s.attacks {
        let place = format!("attacks.d/{}.tsv: {}", a.family, a.id);
        if !a.id.starts_with(&format!("{}-", a.family)) || seen.insert(&a.id, ()).is_some() {
            red(place.clone(), "an attack has one row, in the table of its family".into());
        }
        if !programs.remove(&a.id) {
            red(place.clone(), "no program in corpus/ or refused/".into());
        }
        if !OLD.contains(&a.old.as_str()) {
            red(place.clone(), format!("no outcome `{}`; old is one of {OLD:?}", a.old));
        }
        if !NEW.contains(&a.new.as_str()) {
            red(place.clone(), format!("no outcome `{}`; new is one of {NEW:?}", a.new));
        }
        // `outside` and `holds` come from a narrower statement; the others only from other rules.
        if a.old != a.new && a.old_answer == a.new_answer && !["outside", "holds"].contains(&a.new.as_str()) {
            red(place.clone(), "another outcome, and the rules answer the same".into());
        }
        if a.new == "BREAKS" {
            let named = |source: &String| {
                source.strip_prefix("attack:").is_some_and(|n| n.split('=').next() == Some(&a.family) || n == a.id)
            };
            let said = |r: &&Status| (r.status == "refuted" || r.status == "open") && r.source.iter().any(named);
            if !s.status.iter().any(|r| said(&r)) {
                red(place, "breaks a statement, and no row of status/ that names it is refuted or open".into());
            }
        }
    }
    for left in programs {
        red("attacks.d/".into(), format!("no row for the program `{left}`"));
    }
}

/// Is the required outcome observed? An error when the old outcome is not, or when the row says something else
/// than its source.
fn regress(s: &Sources, row: &Regress) -> Result<bool, String> {
    for source in row.shown_by() {
        match source.split_once(':') {
            Some(("lean", name)) => drop(theorem(s, name)?),
            Some(("run", name)) => drop(s.output(name)?),
            _ => return Err(format!("the new outcome is shown by lean: or run:, and not by `{source}`")),
        }
    }
    let new = row.new.split(" by ").next().unwrap_or_default();
    let words = |old: &[&str], all: &[&str]| {
        if !old.contains(&row.old.as_str()) {
            Err(format!("no old outcome `{}` of a {} row; one of {old:?}", row.old, row.kind))
        } else if !all.contains(&new) {
            Err(format!("no new outcome `{new}` of a {} row; one of {all:?}", row.kind))
        } else {
            Ok(())
        }
    };
    match row.kind.as_str() {
        // The countermodel, or the rejection of a wrong implementation, is a theorem for ever.
        "lean" => {
            theorem(s, &row.name)?;
            words(&["breaks", "rejected"], &["excluded", "rejected"])?;
            Ok(new == "rejected" || !row.shown_by().is_empty())
        }
        "attack" => {
            let a = s.attack(&row.name)?[0];
            let mut all = NEW.to_vec();
            all.extend(["stopped", "not-BREAKS"]);
            words(&OLD, &all)?;
            if a.old != row.old {
                return Err(format!("recorded {} under the old rules, and attacks.d has {}", row.old, a.old));
            }
            Ok(match new {
                "not-BREAKS" => a.new != "BREAKS",
                "stopped" => ["caught", "refused", "unknown"].contains(&a.new.as_str()),
                exact => a.new == exact,
            })
        }
        "sketch" => {
            words(&["stuck"], &["decided"])?;
            if !s.stops.contains(&row.name) {
                return Err(format!("no stop `{}` in sketch/stops/stops.toml", row.name));
            }
            Ok(s.decided.contains(&row.name))
        }
        "run" => {
            let (file, key) = row.name.split_once('#').ok_or("a run is FILE#KEY")?;
            let line = squeeze(&s.output(&row.name)?[0]);
            let now = line[squeeze(key).len()..].trim();
            if now != row.old {
                return Err(format!("{file} now says `{now}` and not `{}`", row.old));
            }
            if new != "kept" { Err("a run is a control: its new outcome is `kept`".into()) } else { Ok(true) }
        }
        other => Err(format!("no kind `{other}`; lean, attack, sketch or run")),
    }
}

/// Accepts what the Lean statements behind the named rows say now. A name is a label, an id or a whole table.
pub fn pin(repo: &Path, names: &[&str]) -> Result<usize, String> {
    let s = Sources::load(repo).map_err(|e| e.join("\n"))?;
    let mut pins: BTreeMap<(String, String), String> = BTreeMap::new();
    for name in names {
        let before = pins.len();
        for r in s.status.iter().filter(|r| r.label == *name || r.page == *name) {
            let lean: Vec<String> = lean_names(&r.source).into_iter().map(str::to_owned).collect();
            pins.insert((format!("status/{}.tsv", r.page), r.label.clone()), s.pin(&lean));
        }
        for r in s.regress.iter().filter(|r| r.id == *name || r.page == *name) {
            pins.insert((format!("regress/{}.tsv", r.page), r.id.clone()), s.pin(&r.lean()));
        }
        if pins.len() == before {
            return Err(format!("no row or table `{name}`"));
        }
    }
    let files: BTreeSet<&String> = pins.keys().map(|k| &k.0).collect();
    for file in files {
        let path = s.spec.join(file);
        let text = std::fs::read_to_string(&path).map_err(|e| e.to_string())?;
        let at = if file.starts_with("status") { 3 } else { 5 };
        let lines = text.lines().map(|line| {
            let mut cells: Vec<&str> = line.split('\t').collect();
            if let Some(pin) = pins.get(&(file.clone(), cells[0].to_owned())) {
                cells[at] = pin;
            }
            cells.join("\t") + "\n"
        });
        std::fs::write(&path, lines.collect::<String>()).map_err(|e| e.to_string())?;
    }
    Ok(pins.len())
}
