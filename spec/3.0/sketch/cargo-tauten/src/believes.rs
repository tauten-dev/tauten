//! What the server believes of a run of the candidate.
use crate::{Ran, controls::*, run, with_base};
use sketch_cargo_tauten::{files, ledger::{Book, Failure, Row}, manifest::*, policy::Tier, server, site::*};
use tauten::design::{Ended, verdict::*};

fn pin(files: &Files, tool: &str) -> Files { replaced(files, "tauten.toml", &format!("tauten = \"{RELEASED}\""), &format!("tauten = \"{tool}\"")) }
/// The server's number for this run, against this base.
fn number(base: Option<(&Files, &[u8])>, now: &Files, ran: &Ran, book: &Book) -> String {
    let Some((base, stored)) = base else { return "no number: the tool of a base is asked for, and there is no base".into() };
    let list = server::Released([RELEASED, "3.0.1-sketch"].iter().map(sketch_facts::hash_of).collect());
    let (base, tree) = (server::checkout(base.clone(), build("1.98.0")), server::checkout(now.clone(), build("1.98.0")));
    let served = server::served(&list, &base, &tree).unwrap();
    let (stored, book) = (server::stored(Some(stored)), server::ledger(&files::write_book(book)).unwrap());
    let found = server::records(ran.work.found.iter().map(|(f, _)| f.clone()).collect());
    let read = served.read(ran.work.header.as_ref().unwrap().run, &found, &book).unwrap();
    let said = server::said(ran.site.written("manifest.json").unwrap()).unwrap();
    match server::across(&served, &stored, &read, &said) { Comparison::Counted(all) => format!("count {}", all.len() + read.get().listed.len()), Comparison::NoBase(_) => "no base".into(), Comparison::NotComparable(why) => format!("no number: {why}") }
}
pub fn all(files: &Files) -> (String, bool) {
    let mut o = Out { text: "\n".into(), fine: true };
    let small = Small::of(files);
    let added = small.with(REMINDER);
    let unlucky = small.by(&added, 1);
    let gone = small.with("\npub fn may_remind(draft: &Draft) -> bool { draft.approved != draft.blocked }\n");
    let base = || Some((&small.base, &small.manifest[..]));
    let lost = |f: &Row| matches!(f.entry.what.failure, Failure::Refuted(_));

    o.title("a run finds an input that breaks a law, and the tree that it runs in writes the file of what was not met; what the server keeps, and its number for the next commit, which takes the law out:");
    let first = run(Tier::D, small.site(&added, &[], unlucky));
    for (what, left) in [("nothing is written", first.work.failed.clone()), ("an empty list", vec![]), ("the list without the counterexample", first.work.failed.iter().filter(|f| !lost(f)).cloned().collect())] {
        let mut site = first.site.memory.files.clone();
        site.insert("./target/tauten/failed.json".into(), files::write_book(&Book { entries: left, acks: vec![] }));
        let book = server::ledger(&site["./target/tauten/failed.json"]).unwrap();
        let next = run(Tier::D, small.site(&gone, &book.get().entries, 3));
        let (kept, n) = (entries(&book.get().entries), number(base(), &gone, &next, book.get()));
        o.line(what, format!("{kept}; {n}"), book.get().entries.iter().any(lost) && n == "count 1");
    }

    o.title("a run finds an input that breaks a law, and the run of that input alone holds; how many counterexamples are unresolved:");
    let four = small.with(FOUR);
    let unlucky = small.by(&four, 1);
    let found = run(Tier::D, small.site(&four, &[], unlucky)).work.found.iter().position(|(f, _)| matches!(f.record.evidence, Evidence::Refuted { .. })).unwrap();
    let mut site = small.site(&four, &[], unlucky);
    site.faults.says = Some((found + 1, Ended { code: Some(0), out: b"held".to_vec() }));
    let r = run(Tier::D, site);
    let (list, tree) = (server::Released(vec![sketch_facts::hash_of(&RELEASED)]), server::checkout(four.clone(), build("1.98.0")));
    let served = server::served(&list, &tree, &tree).unwrap();
    let read = served.read(r.work.header.as_ref().unwrap().run, &server::records(r.work.found.iter().map(|(f, _)| f.clone()).collect()), &server::ledger(&files::write_book(&Book::default())).unwrap()).unwrap();
    o.line("the run says", r.work.unresolved.len(), r.work.unresolved.len() == 1);
    o.line("the server reads", read.get().unresolved.len(), read.get().unresolved.len() == 1);

    o.title("the first release, where there is no base:");
    let r = run(Tier::D, Site::of(files, &Default::default(), 2));
    let n = number(None, files, &r, &Book::default());
    o.line("the server's number", &n, n == "no base, 0 relaxations");

    o.title("two releases on the tips, with two versions of tauten, and a commit that joins them:");
    let (one, two) = (files.clone(), replaced(&pin(files, "3.0.1-sketch"), "src/policy.rs", "{ draft.approved && !draft.blocked }", "{ !draft.blocked && draft.approved }"));
    let stored = [&one, &two].map(|f| run(Tier::D, Site::of(f, &Default::default(), 2)).site.written("manifest.json").unwrap().clone());
    let r = run(Tier::D, Site::of(&two, &with_base(Default::default(), &stored[1]), 3));
    let n = [(&one, &stored[0]), (&two, &stored[1])].map(|(f, m)| number(Some((f, m)), &two, &r, &Book::default()));
    o.line("the server's number, against each", n.join("; "), !n[0].starts_with("no number"));

    o.title("two modules define a type called `Four`; a counterexample of the one, and then the function takes the other:");
    let other = |f: &Files| { let mut f = f.clone(); f.insert("src/other.rs".into(), "#[derive(Clone, PartialEq)]\npub enum Four { D, C, B, A }\n".into()); f };
    let first = run(Tier::D, small.site(&four, &[], unlucky));
    let moved = { let f = other(&four); let p = &f["src/policy.rs"]; let p = p.replace("#[derive(Clone, PartialEq)]\npub enum Four { A, B, C, D }\nimpl std::fmt::Debug for Four { fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { f.write_str(\"A\") } }\n", "use crate::other::Four;\n"); let mut f = f; f.insert("src/policy.rs".into(), p); f };
    let r = run(Tier::D, small.site(&moved, &first.work.failed, 3));
    let asked = r.work.inputs.iter().filter_map(|i| i.only.clone()).collect::<Vec<_>>().join(", ");
    o.line("the input that is run on the other type", if asked.is_empty() { "none" } else { &asked }, asked.is_empty());

    o.title("a run is stopped after the engine that found an input and before the one that runs it alone:");
    let first = run(Tier::D, small.site(&four, &[], unlucky));
    let left = files::read_book(&first.site.left[found + 1]).unwrap().entries;
    let kept: Vec<Row> = left.iter().filter(|f| lost(f) || matches!(f.entry.what.failure, Failure::Unresolved(_))).cloned().collect();
    let mended = replaced(&four, "src/policy.rs", "{ matches!(x, Four::B | Four::D) }", "{ matches!(x, Four::B) }");
    let r = run(Tier::D, small.site(&mended, &kept, 3));
    o.line("what it leaves, and the count of the commit that mends the function", format!("{}; status {}, {}", entries(&kept), r.status, count(&r)), kept.len() == 1 && count(&r) == "count 1");
    (o.text, o.fine)
}
