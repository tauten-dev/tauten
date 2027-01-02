//! What becomes of a report of the verifier. The report is a real one: what it wrote for v3/examples/locker, kept in
//! v3/recorded/locker. `TAUTEN_BLESS=1 v3/check.sh` writes it again. Each test changes one thing in it.
use serde_json::Value;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use tauten_engines::conclude::{Concluded, Examined, conclude};
use tauten_engines::names::{Names, hash};
use tauten_engines::report::{Ended, Report, Wrote, joined, read};
use tauten_engines::same::{Text, asked, conditions, reported};
use tauten_engines::source::{Given, Prepared, bare, blamed, known, prepare};
use tauten_rules::{Duties, Owes, State};
use tauten_verdict::run::RunId;
use tauten_verdict::verdict::{Build, Header, Panic, Plan, Reason, Verdict, verdict};

const RUN: [u8; 16] = [7; 16];

fn v3() -> PathBuf { Path::new(env!("CARGO_MANIFEST_DIR")).join("../..") }

fn files() -> BTreeMap<String, String> {
    ["src/lib.rs", "src/decide.rs", "src/laws.rs"].map(|f| (f.to_owned(), fs::read_to_string(v3().join("examples/locker").join(f)).unwrap())).into()
}

fn duties() -> Duties {
    let all: Value = serde_json::from_slice(&fs::read(v3().join("recorded/locker/result.json")).unwrap()).unwrap();
    serde_json::from_value(all["builds"][0]["owed"][0].clone()).unwrap()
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

fn message(text: &str, place: Option<(&str, u32)>) -> Vec<u8> { messages(text, &place.map(|(f, line)| (f, line, 0)).into_iter().collect::<Vec<_>>()) }

/// One message for each place: a file, a line and a byte. And one without a place, if there is none.
fn messages(text: &str, places: &[(&str, u32, usize)]) -> Vec<u8> {
    let span = |(file, line, byte): &(&str, u32, usize)| serde_json::json!([{"file_name": file, "line_start": line, "byte_start": byte, "is_primary": true}]);
    let spans: Vec<Value> = if places.is_empty() { vec![serde_json::json!([])] } else { places.iter().map(span).collect() };
    let mut all = wrote().err;
    for s in spans {
        all.extend(format!("{}\n", serde_json::json!({"level": "error", "message": text, "spans": s})).into_bytes());
    }
    all
}

/// What it wrote for each copy with hidden functions.
fn hidden() -> Vec<Wrote> {
    let file = |name| fs::read(v3().join("recorded/locker").join(name)).unwrap();
    (0..copies().hidden.len()).map(|n| Wrote { ended: Ended::Status(1), out: file(format!("hidden-{n}.json")), err: file(format!("hidden-{n}.messages")) }).collect()
}

fn copies() -> Prepared { prepare("src/lib.rs", &files(), &duties(), &Given::new()).unwrap() }

/// What the laws lead to themselves, and what the verifier says of each.
fn led() -> BTreeMap<String, Result<(), String>> {
    let (d, file) = (duties(), |name| fs::read(v3().join("recorded/locker").join(name)).unwrap());
    let k = known("src/lib.rs", &files(), &d, &Given::new(), &copies(), &BTreeMap::new()).unwrap().unwrap();
    k.answers(&read(&Wrote { ended: Ended::Status(0), out: file("known.json"), err: file("known.messages") }))
}

fn concluded(d: &Duties, p: Result<&Prepared, String>, r: Result<&Report, String>) -> Concluded {
    with_hidden(d, p, r, &hidden().iter().map(read).collect::<Vec<_>>())
}

fn with_hidden(d: &Duties, p: Result<&Prepared, String>, r: Result<&Report, String>, hidden: &[Result<Report, String>]) -> Concluded {
    conclude(RUN, &[Examined { duties: d, prepared: p, report: r, hidden, known: &led() }], &[])
}

fn judge(c: &Concluded) -> Verdict {
    let n = Names::default().name("x");
    let build = Build { toolchain: n, target: n, features: vec![], cfg: vec![], overflow_checks: true, panic: Panic::Unwind, profile: n, env: vec![] };
    let header = Header { schema: 1, tree: hash(b"tree"), build, run: RunId::drawn(RUN) };
    let plan = Plan::checked(header, false, c.jobs.clone()).unwrap();
    verdict(&plan, &c.owed, &c.found, &c.errors)
}

fn green(w: &Wrote) -> bool {
    let (d, p) = (duties(), prepare("src/lib.rs", &files(), &duties(), &Given::new()).unwrap());
    let r = read(w);
    matches!(judge(&concluded(&d, Ok(&p), r.as_ref().map_err(Clone::clone))), Verdict::Green(_))
}

#[test]
fn the_report_of_the_example_is_green() {
    let (d, p, r) = (duties(), prepare("src/lib.rs", &files(), &duties(), &Given::new()).unwrap(), read(&wrote()).unwrap());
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
    let p = prepare("src/lib.rs", &files(), &duties(), &Given::new()).unwrap();
    assert_eq!(p.claims.len(), 5);
    for c in &p.claims {
        assert!(!c.needs.is_empty(), "{c:?}");
        for name in c.statements.iter().chain([&c.printed, &c.opposite]).chain(c.needs.iter().map(|(n, _)| n)) {
            let names = |f: &Value| f["def-path"].as_str().is_some_and(|p| p == name || p.ends_with(&format!("::{name}")));
            // The totals of the report stay as they are: nobody reads them.
            assert!(!green(&changed(|a| entries(a).for_each(|f| f.retain(|f| !names(f))))), "{name} is missing");
            assert!(
                !green(&changed(|a| entries(a).flatten().filter(|f| names(f)).for_each(|f| f["success"] = (!f["success"].as_bool().unwrap()).into()))),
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

const TRUSTED: &str = "`external_body`/`assume_specification` not allowed with `--no-cheating`";

/// The example with this text at the end of one file, and what its source says then.
fn with_text(text: &str) -> Prepared {
    let mut files = files();
    files.get_mut("src/decide.rs").unwrap().push_str(text);
    prepare("src/lib.rs", &files, &duties(), &Given::new()).unwrap()
}

#[test]
fn what_is_taken_on_trust_is_counted_one_by_one() {
    const X: &str = "#[cfg_attr(verus_keep_ghost, verifier::external_body)]";
    let p = with_text(&format!("{X} fn one() {{}} {X} fn two() {{}} {X} struct Three;\n"));
    assert_eq!(p.trusted.len(), 3);
    let text = &p.files["src/decide.rs"];
    let place = |name: &str| ("src/decide.rs", u32::try_from(text[..text.find(name).unwrap()].lines().count()).unwrap(), text.find(name).unwrap());
    let d = duties();
    let judged = |w: Wrote| {
        let c = concluded(&d, Ok(&p), read(&w).as_ref().map_err(Clone::clone));
        (c.relaxations.len(), matches!(judge(&c), Verdict::Green(_)))
    };
    let (one, two) = (place("fn one"), place("fn two"));
    assert_eq!(one.1, two.1);
    let listed = |places: &[(&str, u32, usize)]| judged(Wrote { err: messages(TRUSTED, places), ..wrote() });
    // The verifier lists no type.
    assert_eq!(listed(&[one, two]), (3, true));
    for wrong in [&[one][..], &[two], &[one, one], &[one, two, two], &[one, two, place("struct Three")], &[one, two, place("pub fn rest")], &[one, two, ("src/other.rs", 1, 0)]] {
        assert_eq!(listed(wrong), (3, false), "{wrong:?}");
    }
    assert!(read(&Wrote { err: message(TRUSTED, None), ..wrote() }).unwrap().trusted.len() == 1);
    assert_eq!(listed(&[]), (3, false));
}

#[test]
fn an_assumption_in_a_body_is_red_wherever_it_stands() {
    let (d, p) = (duties(), copies());
    for place in [Some(("src/decide.rs", 46)), None] {
        let r = read(&Wrote { err: message("`assume`/`admit` not allowed with `--no-cheating`", place), ..wrote() }).unwrap();
        let c = concluded(&d, Ok(&p), Ok(&r));
        assert!(matches!(judge(&c), Verdict::Red(_)));
        assert_eq!(c.relaxations.len(), 1);
    }
}

#[test]
fn a_function_is_known_by_its_place_and_not_by_its_line() {
    // `charge` stands on the line of a trusted function, and is not shown.
    let mut files = files();
    let text = files["src/decide.rs"].replace("pub fn charge", "#[cfg_attr(verus_keep_ghost, verifier::external_body)] fn other() {} pub fn charge");
    files.insert("src/decide.rs".into(), text);
    let mut d = duties();
    let text = &files["src/decide.rs"];
    // The facts of the changed source: what stands behind the addition has moved.
    let (from, by) = (self::files()["src/decide.rs"].find("charge(").unwrap(), text.len() - self::files()["src/decide.rs"].len());
    let all = d.laws.iter_mut().flat_map(|l| l.needs.iter_mut().map(|n| &mut n.spot).chain(l.about.iter_mut().map(|a| &mut a.spot)));
    all.flatten().filter(|s| s.file == "src/decide.rs" && s.byte as usize >= from).for_each(|s| s.byte += u32::try_from(by).unwrap());
    let p = prepare("src/lib.rs", &files, &d, &Given::new()).unwrap();
    let w = changed(|a| entries(a).flatten().filter(|f| f["def-path"] == "decide::charge").for_each(|f| f["success"] = false.into()));
    let c = concluded(&d, Ok(&p), Ok(&read(&w).unwrap()));
    let why = c.said.iter().find(|s| s.subject == "locker::decide::charge").unwrap().why_not.as_ref().unwrap();
    assert!(why.contains("`decide::charge`, which the law leads to, is not shown"), "{why}");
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
    let p = prepare("src/lib.rs", &files(), &d, &Given::new()).unwrap();
    let more = |state| Owes { function: "locker::more".into(), name: "more".into(), at: d.laws[0].at.clone(), spot: None, choice: String::new(), state };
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
    let (files, p) = (files(), prepare("src/lib.rs", &files(), &duties(), &Given::new()).unwrap());
    for (path, text) in &files {
        let (before, after): (Vec<_>, Vec<_>) = (text.lines().collect(), p.files[path].lines().collect());
        assert_eq!(after.len(), before.len(), "{path}");
        for (b, a) in before.iter().zip(after).filter(|(b, _)| b.trim_start().starts_with("//")) {
            assert!(a.ends_with(b), "{path}: {a}");
        }
    }
    let mut ids: Vec<_> = p.claims.iter().flat_map(|c| &c.statements).collect();
    ids.sort();
    ids.dedup();
    assert_eq!(ids.len(), 10);
    assert!(p.trusted.is_empty() && p.silent.is_empty());
}

#[test]
fn only_an_annotation_is_taken_away_before_the_compiler_is_asked() {
    let of = |line: &str| bare(&BTreeMap::from([("a.rs".to_owned(), line.to_owned())])).unwrap()["a.rs"].clone();
    for line in [
        "#[cfg_attr(tauten_reader, tauten::law)] fn f() {}",
        "#[cfg_attr(verus_keep_ghost, verus_spec(ensures true))] fn f() {}",
        "#[cfg_attr(verus_keep_ghost, verifier::external_body)] fn f() {}",
        "#[cfg_attr(verus_keep_ghost, verifier::external_body)] struct S;",
        "fn f() { #[cfg_attr(verus_keep_ghost, verus_spec(decreases 1 /* \u{e4} */))] while false {} }",
    ] {
        let left = of(line);
        assert!(!left.contains("cfg") && left.len() == line.len(), "{left}");
    }
    // The compiler reports each condition that is left.
    for line in [
        "#[cfg(verus_keep_ghost)] fn f() {}",
        "#[cfg_attr(verus_keep_ghost, verifier::external)] fn f() {}",
        "#[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)] fn f() {}",
        "#[cfg_attr(verus_keep_ghost, verus_spec(ensures true), inline)] fn f() {}",
        "#[cfg_attr(verus_keep_ghost, verifier::external_body)] mod m {}",
        "#[cfg_attr(verus_keep_ghost, verifier::external_body)] impl S {}",
        "#[cfg_attr(verus_keep_ghost, verifier::external_body)] trait T {}",
        "#[cfg_attr(tauten_reader, tauten::law)] struct S;",
        "fn f() -> bool { cfg!(verus_keep_ghost) }",
        "macro_rules! m { () => { #[cfg_attr(verus_keep_ghost, verifier::external_body)] fn f() {} } }",
    ] {
        assert_eq!(of(line), line);
    }
}

/// What Cargo hands over for a library, in its order.
fn by_cargo(more: &str) -> Vec<String> {
    let all = "rustc --crate-name k --edition=2024 k/src/lib.rs --error-format=json --crate-type lib --emit=dep-info,metadata,link -C opt-level=3 -C embed-bitcode=no -C overflow-checks=on --check-cfg cfg(feature,values()) -C metadata=1 -C extra-filename=-2 --out-dir /t/deps -C strip=debuginfo";
    format!("{all} {more}").split_whitespace().map(str::to_owned).collect()
}

#[test]
fn each_text_is_compiled_as_cargo_asks_for_it() {
    let all = asked(&by_cargo("--cfg feature=\"a\" -Ctarget-cpu=native --extern h=/t/h.rmeta")).unwrap();
    assert_eq!((all.value("--crate-name"), all.value("--edition"), all.code("extra-filename"), all.code("target-cpu"), all.root()), (Some("k"), Some("2024"), Some("-2"), Some("native"), Some("k/src/lib.rs")));
    let ways = all.ways();
    assert_eq!(ways.iter().map(|w| w.text).collect::<Vec<_>>(), [Text::Source, Text::Bare, Text::Copy]);
    for w in ways.iter().chain([&all.base()]) {
        let line = w.arguments.join(" ");
        for kept in ["-C overflow-checks=on", "-C opt-level=3", "--cfg feature=\"a\"", "-C target-cpu=native", "--extern h=/t/h.rmeta", "k/src/lib.rs"] {
            assert!(line.contains(kept), "{}: {line}", w.name);
        }
        assert!(!line.contains("--out-dir") && !line.contains("link,") && !line.contains("dep-info"), "{}: {line}", w.name);
    }
    // The conditions go to the verifier, and each flag of which nobody knows that it changes no meaning. Names and places do not.
    assert_eq!(all.for_the_verifier().join(" "), "-C opt-level=3 -C overflow-checks=on --cfg feature=\"a\" -C target-cpu=native");
    assert_eq!(asked(&by_cargo("--new x -Zsomething")).unwrap().for_the_verifier()[4..], ["--new", "x", "-Z", "something"]);
    assert!(asked(&by_cargo("@more")).unwrap_err().contains("`@more`"));
}

#[test]
fn the_verifier_has_the_conditions_of_the_build_and_its_own() {
    let build = ["panic=\"abort\"", "unix"].map(str::to_owned);
    let says = |printed: &str| conditions(&build, printed);
    assert_eq!(says("unix\nverus_only\npanic=\"abort\"\nverus_keep_ghost\nverus_keep_ghost_body\n"), Ok(()));
    assert!(says("unix\npanic=\"unwind\"\n").unwrap_err().contains("`panic=\"abort\"` holds in the build and not for the verifier, and `panic=\"unwind\"` the other way round"));
    assert!(says("").unwrap_err().contains("holds in the build and not for the verifier"));
    assert!(says("unix\npanic=\"abort\"\nnew").unwrap_err().contains("`new` holds for the verifier and not in the build"));
}

#[test]
fn only_the_conditions_of_the_verifier_and_the_reader_are_reported() {
    let of = |name: &str| reported(&serde_json::json!({"code": {"code": "unexpected_cfgs"}, "message": format!("unexpected `cfg` condition name: `{name}`"), "spans": []}).to_string());
    for name in ["verus_keep_ghost", "verus_keep_ghost_body", "verus_only", "tauten_reader"] {
        assert_eq!(of(name).len(), 1, "{name}");
    }
    for name in ["doctest", "miri", "target_os", "mine"] {
        assert!(of(name).is_empty(), "{name}");
    }
}

fn copy_of(text: &str) -> String {
    // What no law leads to has its annotations taken away, so one leads to `f`.
    let mut law = duties().laws.remove(0);
    let spot = tauten_rules::Spot { file: "src/lib.rs".into(), byte: u32::try_from(text.find("fn f(").unwrap() + 3).unwrap() };
    (law.needs, law.led, law.about) = (vec![tauten_rules::Need { printed: "f".into(), at: None, constant: false, spot: Some(spot), waived: false, rests: vec![] }], vec![], vec![]);
    prepare("src/lib.rs", &BTreeMap::from([("src/lib.rs".to_owned(), text.to_owned())]), &Duties { laws: vec![law], owes: vec![], ..duties() }, &Given::new()).unwrap().files["src/lib.rs"].clone()
}

#[test]
fn the_names_of_the_verifier_are_known_in_its_expressions_only() {
    let spec = |s: &str| copy_of(&format!("#[cfg_attr(verus_keep_ghost, verus_spec({s}))]\npub fn f(x: u32) -> bool {{ x > 3 }}\n"));
    let wrapped = |s: &str| {
        let text = spec(s);
        text.split("use ::vstd::prelude::*; (").skip(1).map(|p| p[..p.find(") })").unwrap()].to_owned()).collect::<Vec<_>>()
    };
    for (s, parts) in [
        ("r => ensures r == (x > 3)", vec!["r == (x > 3)"]),
        ("r => requires x < 9, x > 1 ensures r, x == x,", vec!["x < 9", "x > 1", "r", "x == x"]),
        ("ensures forall|a: u32, b: u32| a < b ==> b > a, true", vec!["forall|a: u32, b: u32| a < b ==> b > a", "true"]),
        ("ensures x as int < 3, f::<u32, u8>(x) || x == 1, true", vec!["x as int < 3", "f::<u32, u8>(x) || x == 1", "true"]),
        ("ensures g(|a: Map<u32, u8>, b| a == b), true no_unwind", vec!["g(|a: Map<u32, u8>, b| a == b)", "true"]),
        ("ensures w@[0] is Some, Seq::<(u8, u8)>::empty() == s@ decreases x, 1", vec!["w@[0] is Some", "Seq::<(u8, u8)>::empty() == s@", "x", "1"]),
        ("ensures x@ < y, a || b, |||a |||b, true", vec!["x@ < y", "a || b", "|||a |||b", "true"]),
        ("no_unwind", vec![]),
    ] {
        assert_eq!(wrapped(s), parts, "{s}: {}", spec(s));
    }
    // Nowhere else in a module of the author.
    let text = copies().files["src/decide.rs"].clone() + &copies().files["src/laws.rs"];
    for (n, _) in text.match_indices("use ::vstd::prelude::*") {
        assert!(text[..n].ends_with("({ #[allow(unused_imports)] "), "{}", &text[n - 60..n + 30]);
    }
    assert!(text.contains("::vstd::prelude::verus_spec(") && !text.contains(" verus_spec("));
}

#[test]
fn a_law_that_fails_shows_nothing_if_what_else_it_leads_to_is_not_known() {
    let (d, p, r) = (duties(), copies(), read(&wrote()).unwrap());
    let all = led();
    assert!(all.len() == 3 && all.values().all(Result::is_ok), "{all:?}");
    let hidden: Vec<_> = hidden().iter().map(read).collect();
    let with = |known: &BTreeMap<String, Result<(), String>>| conclude(RUN, &[Examined { duties: &d, prepared: Ok(&p), report: Ok(&r), hidden: &hidden, known }], &[]);
    assert!(matches!(judge(&with(&all)), Verdict::Green(_)));
    // What a law is about itself is not among what else it leads to.
    for source in all.keys().filter(|s| !s.ends_with("first_free")) {
        let mut less = all.clone();
        less.insert(source.clone(), Err("two answers".into()));
        let c = with(&less);
        assert!(matches!(judge(&c), Verdict::Red(_)), "{source}");
        let said: Vec<_> = c.said.iter().filter_map(|s| s.why_not.as_ref()).collect();
        assert!(said.len() == 1 && said[0].contains("whether the law depends on the answer of") && said[0].contains("two answers"), "{said:?}");
        less.remove(source);
        assert!(matches!(judge(&with(&less)), Verdict::Red(_)), "{source}");
    }
    // A function that has neither a twin nor a question that could be asked.
    let mut d2 = duties();
    d2.laws[0].led.push(tauten_rules::Led { printed: "x".into(), spot: None, source: None, unique: vec![] });
    let p2 = prepare("src/lib.rs", &files(), &d2, &Given::new()).unwrap();
    let c = conclude(RUN, &[Examined { duties: &d2, prepared: Ok(&p2), report: Ok(&r), hidden: &hidden, known: &all }], &[]);
    assert!(c.said.iter().any(|s| s.why_not.as_ref().is_some_and(|w| w.contains("which has no name that a source can write"))));
}

#[test]
fn what_is_assumed_of_the_standard_library_is_listed_for_what_is_verified() {
    let (d, p, r) = (duties(), copies(), read(&wrote()).unwrap());
    let c = concluded(&d, Ok(&p), Ok(&r));
    assert_eq!(c.library.iter().map(String::as_str).collect::<Vec<_>>(), ["<std::option::Option<T> as std::cmp::PartialEq>::eq", "core::slice::len"]);
    // In the plan too, each for the claim that rests on it.
    let of = |law: &str| c.jobs.iter().find(|j| c.names.text(&j.job.claim.statement) == law).unwrap().grant.assumes.list().iter().map(|a| c.names.text(a).to_owned()).collect::<Vec<_>>();
    assert_eq!(of("locker::laws::none_before_takes_it"), ["specified by the verifier's library: `core::slice::len`"]);
    assert!(of("locker::laws::fits_by_width").is_empty());
    // And none for a law that is not.
    let c = concluded(&d, Ok(&p), Err("stopped".into()));
    assert!(c.library.is_empty());
}

#[test]
fn the_two_tools_write_arguments_in_different_ways() {
    for (a, b) in [
        ("R::<'a>::big", "R::big"),
        ("m::G::<u32>::g", "m::G::g"),
        ("<K as std::convert::From<u8>>::from", "<K as std::convert::From>::from"),
        ("<S<fn(u8) -> u8> as T>::f", "<S as T>::f"),
        ("<H<'_> as T>::f", "<H as T>::f"),
    ] {
        assert_eq!((joined(a), joined(b)), (b.to_owned(), b.to_owned()));
    }
    assert_ne!(joined("<A as T>::f"), joined("<B as T>::f"));
}

#[test]
fn what_cannot_be_read_is_given_in_another_way_and_named() {
    let (files, d, mut given) = (files(), duties(), Given::new());
    let p = prepare("src/lib.rs", &files, &d, &given).unwrap();
    // The verifier names a place in the copy. What failed in a proof costs nothing.
    let at = p.files["src/decide.rs"].find("fn charge(").unwrap();
    let says = |what: &str| read(&changed(|a| a["verification-results"]["encountered-vir-error"] = true.into())).map(|_| Wrote { err: messages(what, &[("src/decide.rs", 56, at)]), ..changed(|a| a["verification-results"]["encountered-vir-error"] = true.into()) }).unwrap();
    assert!(blamed(&p, None, &read(&says("postcondition not satisfied")).unwrap()).is_empty());
    let r = read(&says("no such thing")).unwrap();
    assert!(!r.looked());
    for (item, (_, why)) in blamed(&p, None, &r) {
        given.insert(item, (1, why));
    }
    assert_eq!(given.len(), 1);
    let p = prepare("src/lib.rs", &files, &d, &given).unwrap();
    let silent: Vec<_> = p.silent.values().collect();
    assert!(p.unread.is_empty() && silent.len() == 1 && silent[0].contains("no such thing"), "{silent:?}");
    let w = changed(|a| entries(a).flatten().filter(|f| f["def-path"] == "laws::a_day_more_costs_a_day").for_each(|f| f["success"] = false.into()));
    let c = concluded(&d, Ok(&p), Ok(&read(&w).unwrap()));
    let said: Vec<_> = c.said.iter().filter_map(|s| s.why_not.as_ref()).collect();
    assert!(said.len() == 1 && said[0].contains("nothing is said of the answer of `decide::charge`"), "{said:?}");
    // And the last time without its body. Then no report can show its law, and the others stand.
    given.values_mut().for_each(|g| g.0 = 9);
    let p = prepare("src/lib.rs", &files, &d, &given).unwrap();
    let c = concluded(&d, Ok(&p), Ok(&read(&wrote()).unwrap()));
    let said: Vec<_> = c.said.iter().filter_map(|s| s.why_not.as_ref()).collect();
    assert!(said.len() == 1 && said[0].contains("the verifier cannot read `decide::charge`"), "{said:?}");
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
fn nothing_is_known_of_a_hidden_function() {
    let p = copies();
    // The law of `first_free` leads to `fits` too, so the two are not hidden together.
    let of = |f: &str| p.hidden.iter().filter(|h| h.subjects.contains_key(&format!("locker::decide::{f}"))).collect::<Vec<_>>();
    assert!(p.hidden.len() == 2 && !of("fits")[0].subjects.contains_key("locker::decide::first_free"), "{:?}", p.hidden.iter().map(|h| &h.subjects).collect::<Vec<_>>());
    for f in ["fits", "charge", "may_open", "next", "first_free"] {
        let [h] = of(f)[..] else { panic!("{f} is hidden in {} copies", of(f).len()) };
        let text = &h.files["src/decide.rs"];
        let line = text.lines().find(|l| l.contains(&format!("pub fn {f}("))).unwrap();
        // The verifier does not look into it, and the one thing that it hears is a name of which nothing is said.
        let head = &line[..line.find(&format!("pub fn {f}(")).unwrap()];
        assert!(head.contains("verifier::external_body") && head.matches("ensures").count() == 1 && head.contains(&format!("(tauten_answer == tauten_any_{f}(")), "{f}: {line}");
        assert!(text.contains(&format!("uninterp spec fn tauten_any_{f}(")) && text.contains(&format!("; tauten_any_{f}(")), "{f}: {text}");
        // The laws are where they were.
        assert_eq!(h.files["src/laws.rs"].lines().count(), files()["src/laws.rs"].lines().count());
        assert_eq!(text.lines().count(), files()["src/decide.rs"].lines().count());
    }
}
