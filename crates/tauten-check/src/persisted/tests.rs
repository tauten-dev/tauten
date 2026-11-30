use super::*;

const BASE: &str = r#"
/// A receipt.
#[derive(Serialize, Deserialize)]
pub struct Receipt {
    /// The id.
    pub id: u64,
    pub kind: Kind,
}

#[derive(Serialize, Deserialize)]
pub enum Kind { A, B(u8) }

pub fn helper() -> u32 { 1 }

mod inner {
    pub struct Deep { pub x: u8 }
}
"#;

fn fp(source: &str, within: Option<&str>) -> String {
    fingerprint_source(source, within).expect("fingerprint")
}

fn moved_by(edited: &str, within: Option<&str>) -> bool {
    fp(BASE, within) != fp(edited, within)
}

#[test]
fn an_edit_that_changes_the_bytes_moves_the_fingerprint() {
    let w = Some("Receipt");
    // A field added, removed, reordered, renamed, retyped.
    assert!(moved_by(
        &BASE.replace("pub kind: Kind,", "pub kind: Kind, pub extra: u8,"),
        w
    ));
    assert!(moved_by(&BASE.replace("    pub kind: Kind,\n", ""), w));
    assert!(moved_by(
        &BASE.replace(
            "pub id: u64,\n    pub kind: Kind,",
            "pub kind: Kind,\n    pub id: u64,"
        ),
        w
    ));
    assert!(moved_by(&BASE.replace("pub id: u64", "pub id: u32"), w));
    assert!(moved_by(&BASE.replace("pub id: u64", "pub ident: u64"), w));
    // A variant added or retyped.
    assert!(moved_by(
        &BASE.replace("A, B(u8)", "A, B(u8), C"),
        Some("Kind")
    ));
    assert!(moved_by(&BASE.replace("B(u8)", "B(u16)"), Some("Kind")));
    // A `serde` attribute, on a field and on the item.
    assert!(moved_by(
        &BASE.replace("pub kind: Kind,", "#[serde(default)] pub kind: Kind,"),
        w
    ));
    assert!(moved_by(
        &BASE.replace(
            "pub struct Receipt",
            "#[serde(rename_all = \"camelCase\")]\npub struct Receipt"
        ),
        w
    ));
    // The whole-file form sees a function body; a module path finds an inner item.
    assert!(moved_by(&BASE.replace("{ 1 }", "{ 2 }"), None));
    assert!(moved_by(
        &BASE.replace("pub x: u8", "pub x: u16"),
        Some("inner::Deep")
    ));
}

#[test]
fn an_edit_that_does_not_change_the_bytes_leaves_the_fingerprint() {
    let w = Some("Receipt");
    // A doc comment, on the item and on a field.
    assert!(!moved_by(
        &BASE.replace("/// A receipt.", "/// Another sentence.\n/// And more."),
        w
    ));
    assert!(!moved_by(&BASE.replace("/// The id.\n", ""), w));
    // Formatting and visibility.
    assert!(!moved_by(
        &BASE.replace(
            "pub id: u64,\n    pub kind: Kind,",
            "pub id:u64,pub kind:Kind,"
        ),
        w
    ));
    assert!(!moved_by(&BASE.replace("pub id: u64", "id: u64"), w));
    // An undeclared neighbour and a function body in the same file.
    assert!(!moved_by(&BASE.replace("A, B(u8)", "A, B(u8), C"), w));
    assert!(!moved_by(&BASE.replace("{ 1 }", "{ 2 }"), w));
    assert!(!moved_by(&BASE.replace("{ 1 }", "{ 2 }"), Some("Kind")));
}

#[test]
fn an_item_that_cannot_be_found_or_read_is_an_error() {
    assert!(fingerprint_source(BASE, Some("Missing")).is_err());
    assert!(fingerprint_source(BASE, Some("nope::Deep")).is_err());
    assert!(fingerprint_source("fn (", None).is_err());
    let twice =
        "struct A { x: u8 }\nmod m { struct A; }\n#[cfg(a)] struct B;\n#[cfg(not(a))] struct B;";
    assert!(fingerprint_source(twice, Some("A")).is_ok());
    assert!(fingerprint_source(twice, Some("m::A")).is_ok());
    let err = fingerprint_source(twice, Some("B")).expect_err("ambiguous");
    assert!(err.contains("ambiguous"), "{err}");
}

fn declared(items: &[&str], codec: &[&str]) -> Declared {
    Declared {
        name: "receipt".to_owned(),
        items: items.iter().map(|s| (*s).to_owned()).collect(),
        codec: codec.iter().map(|s| (*s).to_owned()).collect(),
    }
}

fn versions(pairs: &[(&str, &[&str])]) -> BTreeMap<String, Vec<String>> {
    pairs
        .iter()
        .map(|(n, v)| ((*n).to_owned(), v.iter().map(|s| (*s).to_owned()).collect()))
        .collect()
}

fn now(source: &str, codec_version: &str) -> Current {
    let read = |path: &str| (path == "a.rs").then(|| source.to_owned());
    compute(
        &declared(&["a.rs::Receipt", "a.rs::Kind"], &["serde"]),
        &read,
        &versions(&[("serde", &[codec_version])]),
    )
}

fn locked(c: &Current) -> Lock {
    record(&Lock::default(), std::slice::from_ref(c)).expect("record")
}

fn how<'a>(name: &'a str, d: Disposition, ev: &'a [String]) -> Acceptance<'a> {
    Acceptance {
        name,
        disposition: d,
        reason: "because",
        evidence: ev,
    }
}

#[test]
fn a_codec_version_is_an_input() {
    let c = now(BASE, "1.0.1");
    assert_eq!(
        c.inputs.get("codec:serde").map(String::as_str),
        Some("1.0.1")
    );
    let lock = locked(&c);
    assert!(status(std::slice::from_ref(&c), &lock).is_current());
    let bumped = now(BASE, "1.0.2");
    let s = status(std::slice::from_ref(&bumped), &lock);
    assert_eq!(
        s.entries[0].1,
        State::Changed(vec!["codec:serde".to_owned()])
    );
    // Absent and duplicated versions are unreadable, never clean.
    let read = |_: &str| Some(BASE.to_owned());
    let d = declared(&["a.rs::Receipt"], &["serde"]);
    for v in [versions(&[]), versions(&[("serde", &["1", "2"])])] {
        let c = compute(&d, &read, &v);
        assert!(!c.problems.is_empty());
        let s = status(std::slice::from_ref(&c), &lock);
        assert!(matches!(s.entries[0].1, State::Unreadable(_)));
        assert!(is_finding(&s.entries[0].1));
    }
}

#[test]
fn the_first_moved_input_is_named_and_accept_clears_it() {
    let c = now(BASE, "1");
    let lock = locked(&c);
    let edited = now(&BASE.replace("pub id: u64", "pub id: u32"), "1");
    let s = status(std::slice::from_ref(&edited), &lock);
    let [(name, text)] = findings(&s).try_into().expect("one finding");
    assert_eq!(name, "receipt");
    assert!(
        text.contains("first moved input: item:a.rs::Receipt"),
        "{text}"
    );
    assert!(!set_fresh(std::slice::from_ref(&edited), &lock));
    assert!(set_fresh(std::slice::from_ref(&c), &lock));
    let ev = vec!["tests/corpus.rs".to_owned()];
    let new = accept(
        &lock,
        std::slice::from_ref(&edited),
        &how("receipt", Disposition::Migrated, &ev),
    )
    .expect("accept");
    let hist = &new.entries[0].history;
    assert_eq!(hist.len(), 2);
    assert_eq!(hist[1].disposition, Disposition::Migrated);
    assert_eq!(hist[1].moved, ["item:a.rs::Receipt"]);
    assert_eq!(hist[1].evidence, ev);
    assert!(status(std::slice::from_ref(&edited), &new).is_current());
}

#[test]
fn a_disposition_cannot_be_recorded_in_advance_or_without_a_reason() {
    let c = now(BASE, "1");
    let lock = locked(&c);
    let err = accept(
        &lock,
        std::slice::from_ref(&c),
        &how("receipt", Disposition::Identical, &[]),
    )
    .expect_err("unchanged");
    assert!(err.contains("did not change"), "{err}");
    let edited = now(&BASE.replace("u64", "u32"), "1");
    let one = std::slice::from_ref(&edited);
    let silent = Acceptance {
        reason: "  ",
        ..how("receipt", Disposition::Rewritten, &[])
    };
    assert!(accept(&lock, one, &silent).is_err());
    assert!(accept(&lock, one, &how("receipt", Disposition::Initial, &[])).is_err());
    assert!(accept(&lock, one, &how("receipt", Disposition::Retired, &[])).is_err());
    assert!(accept(&lock, one, &how("other", Disposition::Rewritten, &[])).is_err());
}

#[test]
fn record_locks_new_entries_and_refuses_a_changed_one() {
    let c = now(BASE, "1");
    let lock = locked(&c);
    // Idempotent for an unchanged lock.
    assert_eq!(record(&lock, std::slice::from_ref(&c)).expect("same"), lock);
    // A second entry is added; the first keeps its history.
    let mut other = c.clone();
    other.name = "journal".to_owned();
    let both = record(&lock, &[c.clone(), other.clone()]).expect("add");
    assert_eq!(both.entries.len(), 2);
    assert_eq!(both.entries[0], lock.entries[0]);
    // A changed entry refuses everything, even alongside a new one.
    let edited = now(&BASE.replace("u64", "u32"), "1");
    let err = record(&lock, &[edited, other]).expect_err("changed");
    assert!(err.contains("`receipt` changed"), "{err}");
    // A removed declaration refuses too.
    let err = record(&lock, &[]).expect_err("removed");
    assert!(err.contains("no longer declared"), "{err}");
}

#[test]
fn a_removed_declaration_needs_retired() {
    let c = now(BASE, "1");
    let lock = locked(&c);
    let s = status(&[], &lock);
    assert_eq!(s.undeclared, ["receipt"]);
    assert_eq!(findings(&s).len(), 1);
    assert!(accept(&lock, &[], &how("receipt", Disposition::Migrated, &[])).is_err());
    let new = accept(&lock, &[], &how("receipt", Disposition::Retired, &[])).expect("retired");
    assert!(new.entries.is_empty());
    assert_eq!(new.retired[0].name, "receipt");
    assert!(status(&[], &new).is_current());
    // Still declared: not retired.
    let still = std::slice::from_ref(&c);
    assert!(accept(&lock, still, &how("receipt", Disposition::Retired, &[])).is_err());
}

#[test]
fn a_hand_replaced_fingerprint_is_inconsistent() {
    let c = now(BASE, "1");
    let mut lock = locked(&c);
    let edited = now(&BASE.replace("u64", "u32"), "1");
    // Replace the inputs by hand, without a history step.
    lock.entries[0].inputs = edited.inputs.clone();
    let one = std::slice::from_ref(&edited);
    let s = status(one, &lock);
    assert_eq!(s.entries[0].1, State::Inconsistent);
    assert_eq!(findings(&s).len(), 1);
    assert!(record(&lock, one).is_err());
    assert!(accept(&lock, one, &how("receipt", Disposition::Rewritten, &[])).is_err());
}

#[test]
fn an_unreadable_entry_is_never_clean_and_never_locked() {
    let read = |_: &str| None;
    let c = compute(&declared(&["gone.rs::T"], &[]), &read, &versions(&[]));
    assert!(!c.problems.is_empty());
    let s = status(std::slice::from_ref(&c), &Lock::default());
    assert!(is_finding(&s.entries[0].1));
    assert!(record(&Lock::default(), std::slice::from_ref(&c)).is_err());
    let parse = |_: &str| Some("fn (".to_owned());
    let c = compute(&declared(&["bad.rs"], &[]), &parse, &versions(&[]));
    assert!(
        c.problems[0].contains("cannot be parsed"),
        "{:?}",
        c.problems
    );
    let escape = compute(&declared(&["../x.rs::T"], &[]), &parse, &versions(&[]));
    assert!(escape.problems[0].contains("inside the workspace"));
}

#[test]
fn the_lock_version_is_admitted() {
    let c = now(BASE, "1");
    let lock = locked(&c);
    let text = render_lock(&lock).expect("render");
    assert_eq!(parse_lock(&text).expect("parse"), lock);
    let newer = text.replace("\"version\": 1", "\"version\": 2");
    assert!(
        parse_lock(&newer)
            .expect_err("newer")
            .contains("newer tauten")
    );
    let absent = text.replace("\"version\": 1,", "");
    assert!(
        parse_lock(&absent)
            .expect_err("absent")
            .contains("no `version`")
    );
}

#[test]
fn a_cargo_lock_gives_versions() {
    let lock = "version = 4\n[[package]]\nname = \"serde\"\nversion = \"1.0.2\"\n[[package]]\nname = \"serde\"\nversion = \"1.0.3\"\n";
    let v = lock_versions(lock).expect("parse");
    assert_eq!(v["serde"], ["1.0.2", "1.0.3"]);
}
