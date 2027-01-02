//! What becomes of a report of the verifier. The report is a real one: what it wrote for v3/examples/locker, kept in
//! v3/recorded/locker. `TAUTEN_BLESS=1 v3/check.sh` writes it again. Each test changes one thing in it.
use serde_json::Value;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use tauten_engines::conclude::{Concluded, Examined, conclude};
use tauten_engines::names::{Names, hash};
use tauten_engines::report::{Ended, Report, Wrote, read};
use tauten_engines::source::{Prepared, prepare};
use tauten_rules::{At, Duties, Owes, State};
use tauten_verdict::run::RunId;
use tauten_verdict::verdict::{Build, Header, Panic, Plan, Reason, Verdict, validate, verdict};

const RUN: [u8; 16] = [7; 16];

fn v3() -> PathBuf { Path::new(env!("CARGO_MANIFEST_DIR")).join("../..") }

fn files() -> BTreeMap<String, String> {
    ["src/lib.rs", "src/decide.rs", "src/laws.rs"].map(|f| (f.to_owned(), fs::read_to_string(v3().join("examples/locker").join(f)).unwrap())).into()
}

fn duties() -> Duties {
    let all: Value = serde_json::from_slice(&fs::read(v3().join("recorded/locker/result.json")).unwrap()).unwrap();
    serde_json::from_value(all["owed"][0].clone()).unwrap()
}

fn wrote() -> Wrote {
    let file = |name| fs::read(v3().join("recorded/locker").join(name)).unwrap();
    Wrote { ended: Ended::Status(1), out: file("report.json"), err: file("messages") }
}

fn changed(change: impl Fn(&mut Value)) -> Wrote {
    let w = wrote();
    let mut all: Value = serde_json::from_slice(&w.out).unwrap();
    change(&mut all);
    Wrote { out: serde_json::to_vec(&all).unwrap(), ..w }
}

/// Every entry of the lists of functions, in all modules.
fn entries(all: &mut Value) -> impl Iterator<Item = &mut Vec<Value>> {
    let modules = all["times-ms"]["smt"]["smt-run-module-times"].as_array_mut().unwrap();
    modules.iter_mut().map(|m| m["function-breakdown"].as_array_mut().unwrap())
}

fn message(text: &str, place: Option<(&str, u32)>) -> Vec<u8> {
    let spans: Vec<Value> = place.iter().map(|(file, line)| serde_json::json!({"file_name": file, "line_start": line, "is_primary": true})).collect();
    let mut all = wrote().err;
    all.extend(serde_json::json!({"level": "error", "message": text, "spans": spans}).to_string().into_bytes());
    all
}

/// What it wrote for each copy with hidden functions.
fn hidden() -> Vec<Wrote> {
    let file = |name| fs::read(v3().join("recorded/locker").join(name)).unwrap();
    (0..copies().hidden.len()).map(|n| Wrote { ended: Ended::Status(1), out: file(format!("hidden-{n}.json")), err: file(format!("hidden-{n}.messages")) }).collect()
}

fn copies() -> Prepared { prepare("src/lib.rs", &files(), &duties()).unwrap() }

fn concluded(d: &Duties, p: Result<&Prepared, String>, r: Result<&Report, String>) -> Concluded {
    with_hidden(d, p, r, &hidden().iter().map(read).collect::<Vec<_>>())
}

fn with_hidden(d: &Duties, p: Result<&Prepared, String>, r: Result<&Report, String>, hidden: &[Result<Report, String>]) -> Concluded {
    conclude(RUN, &[Examined { duties: d, prepared: p, report: r, hidden }], &[])
}

fn judge(c: &Concluded) -> Verdict {
    let n = Names::default().name("x");
    let build = Build { toolchain: n, target: n, features: vec![], cfg: vec![], overflow_checks: true, panic: Panic::Unwind, profile: n, env: vec![] };
    let plan = Plan { header: Header { schema: 1, tree: hash(b"tree"), build, run: RunId::drawn(RUN) }, cache: false, jobs: c.jobs.clone() };
    let valid: Vec<_> = c.found.iter().filter_map(|f| validate(&plan, f.clone()).ok()).collect();
    verdict(&plan, &c.owed, &valid, &c.errors)
}

fn green(w: &Wrote) -> bool {
    let (d, p) = (duties(), prepare("src/lib.rs", &files(), &duties()).unwrap());
    let r = read(w);
    matches!(judge(&concluded(&d, Ok(&p), r.as_ref().map_err(Clone::clone))), Verdict::Green(_))
}

#[test]
fn the_report_of_the_example_is_green() {
    let (d, p, r) = (duties(), prepare("src/lib.rs", &files(), &duties()).unwrap(), read(&wrote()).unwrap());
    let c = concluded(&d, Ok(&p), Ok(&r));
    assert!(matches!(judge(&c), Verdict::Green(_)), "{:#?}", c.said);
    assert_eq!((c.jobs.len(), c.owed.len(), c.found.len(), c.relaxations.len()), (5, 5, 5, 0));
    assert!(c.said.iter().all(|s| s.why_not.is_none()));
    // Each job has its claim among what is owed.
    assert!(c.jobs.iter().all(|j| c.owed.iter().any(|o| o.claim == j.job.claim)));
}

#[test]
fn without_a_whole_report_of_the_right_version_there_is_none() {
    let w = wrote();
    let with = |ended| Wrote { ended, ..w.clone() };
    for (w, why) in [
        (with(Ended::Killed), "stopped or crashed"),
        (with(Ended::OutOfTime), "out of time"),
        (with(Ended::NotStarted("x".into())), "not started"),
        (with(Ended::Status(101)), "status 101"),
        (with(Ended::Status(-1)), "status -1"),
        (Wrote { out: vec![], ..w.clone() }, "empty"),
        (Wrote { out: b" \n".to_vec(), ..w.clone() }, "empty"),
        (Wrote { out: w.out[..w.out.len() / 2].to_vec(), ..w.clone() }, "cannot be read"),
        (Wrote { out: b"{}".to_vec(), ..w.clone() }, "version none"),
        (Wrote { err: vec![0xff], ..w.clone() }, "messages"),
        (changed(|a| a["verus"]["version"] = "0.2026.12.28.fb52791".into()), "version 0.2026.12.28"),
        (changed(|a| a["verus"]["commit"] = "0".into()), "only"),
        (changed(|a| a["verification-results"]["is-verifying-entire-crate"] = false.into()), "a part of the crate"),
        (changed(|a| drop(entries(a).next().unwrap()[0].as_object_mut().unwrap().remove("success"))), "no answer"),
        (changed(|a| drop(entries(a).next().unwrap()[0].as_object_mut().unwrap().remove("def-path"))), "no name"),
    ] {
        let found = read(&w).map(|_| ()).unwrap_err();
        assert!(found.contains(why), "{why}: {found}");
        assert!(!green(&w), "{why}");
    }
}

#[test]
fn every_name_that_a_claim_needs_has_to_be_there_and_shown() {
    let p = prepare("src/lib.rs", &files(), &duties()).unwrap();
    assert_eq!(p.claims.len(), 5);
    for c in &p.claims {
        assert!(!c.needs.is_empty(), "{c:?}");
        for name in [&c.statement, &c.printed, &c.opposite].into_iter().chain(c.needs.iter().map(|(n, _)| n)) {
            // The totals of the report stay as they are: nobody reads them.
            assert!(!green(&changed(|a| entries(a).for_each(|f| f.retain(|f| f["def-path"] != name.as_str())))), "{name} is missing");
            assert!(
                !green(&changed(|a| entries(a).flatten().filter(|f| f["def-path"] == name.as_str()).for_each(|f| f["success"] = (!f["success"].as_bool().unwrap()).into()))),
                "{name} says the other thing"
            );
        }
    }
}

#[test]
fn a_name_that_is_there_twice_is_shown_if_both_are() {
    let law = &duties().laws[0].printed;
    for first in [true, false] {
        let w = changed(|a| {
            let list = entries(a).find(|l| l.iter().any(|f| f["def-path"] == law.as_str())).unwrap();
            let mut other = list.iter().find(|f| f["def-path"] == law.as_str()).unwrap().clone();
            other["success"] = false.into();
            list.insert(if first { 0 } else { list.len() }, other);
        });
        assert_eq!(read(&w).unwrap().shown.get(law), Some(&false));
        assert!(!green(&w));
    }
}

#[test]
fn what_is_taken_on_trust_is_counted_and_has_to_be_declared() {
    let says = "external_body/assume_specification not allowed with `--no-cheating`";
    let listed = Wrote { err: message(says, Some(("src/decide.rs", 3))), ..wrote() };
    let r = read(&listed).unwrap();
    assert_eq!(r.trusted.iter().collect::<Vec<_>>(), [&At { file: "src/decide.rs".into(), line: 3 }]);
    let (d, p) = (duties(), prepare("src/lib.rs", &files(), &duties()).unwrap());
    let c = concluded(&d, Ok(&p), Ok(&r));
    assert_eq!(c.relaxations.len(), 1);
    // The source does not declare this one.
    assert!(matches!(judge(&c), Verdict::Red(_)));

    let nowhere = Wrote { err: message(says, None), ..wrote() };
    assert!(read(&nowhere).unwrap_err().contains("not where"));

    // One that it declares.
    let mut files = files();
    let text = files["src/decide.rs"].replace("pub fn rest", "#[cfg_attr(verus_keep_ghost, verifier::external_body)]\npub fn rest");
    let line = u32::try_from(text.lines().position(|l| l.starts_with("pub fn rest")).unwrap() + 1).unwrap();
    files.insert("src/decide.rs".into(), text);
    let p = prepare("src/lib.rs", &files, &d).unwrap();
    let r = read(&Wrote { err: message(says, Some(("src/decide.rs", line))), ..wrote() }).unwrap();
    let c = concluded(&d, Ok(&p), Ok(&r));
    assert_eq!(c.relaxations.len(), 1);
    assert!(matches!(judge(&c), Verdict::Green(_)));
}

#[test]
fn a_solver_at_its_limit_has_shown_nothing() {
    let law = &duties().laws[0];
    let says = "function body check: Resource limit (rlimit) exceeded";
    assert!(!green(&Wrote { err: message(says, Some((&law.at.file, law.at.line))), ..wrote() }));
    assert!(green(&Wrote { err: message(says, Some(("src/other.rs", law.at.line))), ..wrote() }));
}

#[test]
fn what_is_waived_or_has_no_law_reaches_the_judge() {
    let (mut d, r) = (duties(), read(&wrote()).unwrap());
    let p = prepare("src/lib.rs", &files(), &d).unwrap();
    let more = |state| Owes { function: "locker::more".into(), name: "more".into(), at: d.laws[0].at.clone(), choice: String::new(), state };
    let (waived, missing) = (more(State::Waived("because".into())), more(State::OwesALaw));
    d.owes.push(waived);
    let c = concluded(&d, Ok(&p), Ok(&r));
    assert!(matches!(judge(&c), Verdict::Green(_)));
    assert_eq!(c.relaxations, ["waived: `locker::more`: because"]);
    *d.owes.last_mut().unwrap() = missing;
    let c = concluded(&d, Ok(&p), Ok(&r));
    let Verdict::Red(reasons) = judge(&c) else { panic!("green without a law") };
    assert!(matches!(reasons.as_slice(), [Reason::NotShown(c2)] if c.names.text(&c2.subject) == "locker::more"), "{} reasons", reasons.len());
}

#[test]
fn the_copy_has_the_lines_of_the_source() {
    let (files, p) = (files(), prepare("src/lib.rs", &files(), &duties()).unwrap());
    for (path, text) in &files {
        let (before, after): (Vec<_>, Vec<_>) = (text.lines().collect(), p.files[path].lines().collect());
        assert!(after.len() >= before.len() && (path == "src/lib.rs" || after.len() == before.len()), "{path}");
        for (b, a) in before.iter().zip(after).filter(|(b, _)| b.trim_start().starts_with("//")) {
            assert!(a.ends_with(b), "{path}: {a}");
        }
    }
    let mut ids: Vec<_> = p.claims.iter().map(|c| &c.statement).collect();
    ids.sort();
    ids.dedup();
    assert_eq!(ids.len(), 5);
    assert!(p.trusted.is_empty() && p.silent.is_empty());
}

#[test]
fn a_source_that_the_verifier_might_see_otherwise_is_not_handed_over() {
    for line in [
        "#[cfg(unix)] pub fn f() {}",
        "#[cfg(not(test))] pub fn f() {}",
        "#[cfg(verus_keep_ghost)] pub fn f() {}",
        "#[cfg_attr(unix, inline)] pub fn f() {}",
        "#[cfg_attr(verus_keep_ghost, verifier::external)] pub fn f() {}",
        "#[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)] pub fn f() {}",
        "#[cfg_attr(verus_keep_ghost, verus_spec(ensures true), inline)] pub fn f() {}",
        "pub fn f() -> bool { cfg!(verus_keep_ghost) }",
        "pub fn f() -> bool { r#cfg!(unix) }",
        "macro_rules! m { () => { #[cfg(unix)] pub fn f() {} } }",
        "#[verifier::external_body] pub fn f() {}",
        "use std::cfg as c;",
    ] {
        let mut files = files();
        let text = format!("{}{line}\n", files["src/decide.rs"]);
        let last = u32::try_from(text.lines().count()).unwrap();
        files.insert("src/decide.rs".into(), text);
        let found = prepare("src/lib.rs", &files, &duties()).map(|_| ()).unwrap_err();
        assert!(found.iter().all(|o| o.at == At { file: "src/decide.rs".into(), line: last }), "{line}: {found:?}");
    }
    let mut files = files();
    files.get_mut("src/decide.rs").unwrap().push_str("#[cfg(test)] mod tests {}\n");
    assert!(prepare("src/lib.rs", &files, &duties()).is_ok());
}

#[test]
fn a_loop_without_a_specification_is_named() {
    let mut files = files();
    let text = files["src/decide.rs"].replace("pub fn charge(days: u32) -> Option<u32> {", "pub fn charge(days: u32) -> Option<u32> { if days == 7 { return None; }");
    files.insert("src/decide.rs".into(), text);
    let p = prepare("src/lib.rs", &files, &duties()).unwrap();
    assert_eq!(p.silent.iter().collect::<Vec<_>>(), ["decide::charge"]);
    let changes = BTreeMap::from([("src/decide.rs".to_owned(), files["src/decide.rs"].replace("if days == 7 { return None; }", "").replace("charge(days: u32)", "charge(days: &mut u32)"))]);
    let with = files.clone().into_iter().chain(changes).collect();
    assert_eq!(prepare("src/lib.rs", &with, &duties()).unwrap().silent, p.silent);
    let w = changed(|a| entries(a).flatten().filter(|f| f["def-path"] == "laws::a_day_more_costs_a_day").for_each(|f| f["success"] = false.into()));
    let (d, r) = (duties(), read(&w).unwrap());
    let c = concluded(&d, Ok(&p), Ok(&r));
    let said: Vec<_> = c.said.iter().filter_map(|s| s.why_not.as_ref()).collect();
    assert!(said.len() == 1 && said[0].contains("nothing is said of the answer of decide::charge"), "{said:?}");
}

/// Of each law, what is said when `change` is done to the reports about hidden functions.
fn when_hidden(change: impl Fn(&str, &mut Result<Report, String>)) -> Vec<String> {
    let (d, p, r) = (duties(), copies(), read(&wrote()).unwrap());
    let all = p.claims.iter().map(|c| {
        let mut reports: Vec<_> = hidden().iter().map(read).collect();
        reports.iter_mut().for_each(|r| change(&c.printed, r));
        let c2 = with_hidden(&d, Ok(&p), Ok(&r), &reports);
        assert!(matches!(judge(&c2), Verdict::Red(_)), "{}", c.printed);
        c2.said.into_iter().find(|s| s.law == c.law).unwrap().why_not.unwrap()
    });
    all.collect()
}

#[test]
fn a_law_that_holds_of_every_answer_is_red() {
    let all = when_hidden(|law, r| {
        r.as_mut().unwrap().shown.insert(law.to_owned(), true);
    });
    assert!(all.len() == 5 && all.iter().all(|w| w.contains("does not depend on the answer of `locker::decide::")), "{all:?}");
    // And nobody knows it if the law is not named, the solver stopped at its limit, or there is no report.
    for all in [
        when_hidden(|law, r| {
            r.as_mut().unwrap().shown.remove(law);
        }),
        when_hidden(|law, r| {
            let d = duties();
            r.as_mut().unwrap().limits.insert(d.laws.iter().find(|l| l.printed == law).unwrap().at.clone());
        }),
        when_hidden(|_, r| *r = Err("stopped".into())),
    ] {
        assert!(all.iter().all(|w| w.contains("is not known")), "{all:?}");
    }
    let (d, p, r) = (duties(), copies(), read(&wrote()).unwrap());
    assert!(matches!(judge(&with_hidden(&d, Ok(&p), Ok(&r), &[])), Verdict::Red(_)));
}

#[test]
fn a_hidden_function_has_no_body_and_no_annotation() {
    let p = copies();
    // The law of `first_free` leads to `fits` too, so the two are not hidden together.
    let of = |f: &str| p.hidden.iter().filter(|h| h.subjects.contains(&format!("locker::decide::{f}"))).collect::<Vec<_>>();
    assert!(p.hidden.len() == 2 && !of("fits")[0].subjects.contains("locker::decide::first_free"), "{:?}", p.hidden.iter().map(|h| &h.subjects).collect::<Vec<_>>());
    for (f, body) in [
        ("fits", "(Size::Small, _) => true"),
        ("charge", "days > LAST_DAY"),
        ("may_open", "given == code"),
        ("next", "(Door::Shut, Event::Unlocked)"),
        ("first_free", "wall[i].taken"),
        ("first_free", "matches Some(i)"),
    ] {
        let [h] = of(f)[..] else { panic!("{f} is hidden in {} copies", of(f).len()) };
        let text = &h.files["src/decide.rs"];
        assert!(p.files["src/decide.rs"].contains(body) && !text.contains(body), "{f}: {text}");
        assert!(text.contains(&format!("#[verifier::when_used_as_spec(tauten_any_{f})] pub fn {f}(")), "{f}: {text}");
        // The laws are where they were.
        assert_eq!(h.files["src/laws.rs"].lines().count(), files()["src/laws.rs"].lines().count());
        assert_eq!(text.lines().count(), files()["src/decide.rs"].lines().count());
    }
}
