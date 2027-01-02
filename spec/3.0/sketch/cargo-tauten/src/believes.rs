//! What the server makes of a run of the candidate, and what it takes from nobody.
use crate::{Kept, controls::*, run};
use sketch_cargo_tauten::{files, kernel::{Right, Rules}, ledger::{Book, Failure, Row}, manifest::{Entry, counted}, policy::Tier, server::*, site::*};
use tauten::design::{Ended, verdict::*};

/// The server, with the first of these commits as its baseline. All are on the main line.
pub fn server(commits: &[&Files]) -> Machine { opened(commits, Baseline::first()).merged(2) }
pub fn opened(commits: &[&Files], baseline: Baseline) -> Machine {
    Machine::open(&[RELEASED, "3.0.1-sketch"], commits.iter().map(|f| (*f).clone()).collect(), baseline)
}
trait First { fn merged(self, id: u8) -> Self; }
impl First for Machine {
    fn merged(mut self, id: u8) -> Machine { let (n, _) = went::<Right>(&mut self, 0, Tier::D, Way { id, ..Way::default() }); self.merge(n).expect("the first commit is merged"); self }
}
/// One run from its start to its end.
pub fn went<R: Rules>(m: &mut Machine, commit: usize, tier: Tier, way: Way) -> (usize, Ran) { let n = m.start(commit, tier).expect("it starts"); let ran = m.go::<R>(n, way); (n, ran) }
pub fn way(id: u8) -> Way { Way { id, ..Way::default() } }
/// What the server says of a run: how it ended there, where that is not green, and its number.
pub fn number(m: &Machine, n: usize) -> String {
    let ended = match m.state().runs[n].phase { Phase::Passed => "", Phase::Failed => "red, and ", Phase::Stopped => "stopped, and ", Phase::Running => "still running, and " };
    format!("{ended}{}", m.report(n).map_or_else(|why| format!("no number: {why}"), |r| format!("count {}", r.count())))
}
pub fn rows(m: &Machine, n: usize) -> Vec<Row> { m.state().runs[n].read.as_ref().map(|r| r.get().rows.clone()).unwrap_or_default() }
fn tried(done: Result<(), String>) -> String { done.map_or_else(|why| format!("refused, {why}"), |()| "accepted".into()) }
fn found_input(f: &Row) -> bool { matches!(f.entry.what.failure, Failure::Refuted(_) | Failure::Unresolved(_)) }

pub fn all(files: &Files) -> (String, bool) {
    let mut o = Out { text: String::new(), fine: true };
    let small = Small::of(files);
    let (added, four) = (small.with(REMINDER), small.with(FOUR));
    let (unlucky, lucky, unlucky_four) = (small.by(&added, 1), small.by(&added, 0), small.by(&four, 1));
    let gone = small.with("\npub fn may_remind(draft: &Draft) -> bool { draft.approved != draft.blocked }\n");
    let refuted = |f: &Row| matches!(f.entry.what.failure, Failure::Refuted(_));

    o.title("a run finds an input that breaks a law, and the tree that it runs in writes the file of what was not met; what the server keeps, and its number for the next commit, which takes the law out:");
    let first = run(Tier::D, small.site(&added, &[], unlucky)).work.failed;
    for (what, left) in [("nothing is written", None), ("an empty list", Some(vec![])), ("the list without the counterexample", Some(first.iter().filter(|f| !refuted(f)).cloned().collect()))] {
        let book = left.map(|entries| files::write_book(&Book { entries, acks: vec![] }));
        let mut m = server(&[&small.base, &added, &gone]);
        // Under the name that the tool of the candidate writes, and under the one that it was given.
        let writes = book.iter().flat_map(|b| ["failed.json", "ledger.json"].map(|name| (format!("target/tauten/{name}"), b.clone()))).collect();
        let (_, ran) = went::<Right>(&mut m, 1, Tier::D, Way { writes, ..way(unlucky) });
        let (kept, believed) = (m.ledger().get().entries.clone(), files::read_book(ran.site.written("failed.json").unwrap()).unwrap().entries);
        let (n, _) = went::<Right>(&mut m, 2, Tier::D, way(3));
        o.line(what, format!("{}; {}", entries(&kept), number(&m, n)), kept == first && number(&m, n) == "count 1");
        if book.is_some() { let n = count(&run(Tier::D, small.site(&gone, &believed, 3))); o.line(&format!("{what}; on a server that takes that file"), format!("{}; {n}", entries(&believed)), n == "count 0"); }
    }

    o.title("a run finds an input that breaks a law, and the run of that input alone holds; how many counterexamples are unresolved:");
    let found = run(Tier::D, small.site(&four, &[], unlucky_four)).work.found.iter().position(|(f, _)| matches!(f.record.evidence, Evidence::Refuted { .. })).unwrap();
    let says = |n: usize, code: u8, out: &[u8]| Faults { says: Some((n, Ended { code: Some(code), out: out.to_vec() })), ..Faults::default() };
    for (what, out, is) in [("it holds", Some((0, &b"held"[..])), 1), ("it fails for another input", Some((1, &b"crate::policy::Four::A"[..])), 1), ("it agrees", None, 0)] {
        let mut m = server(&[&small.base, &four]);
        let faults = out.map_or_else(Faults::default, |(code, out)| says(found + 1, code, out));
        let (n, ran) = went::<Right>(&mut m, 1, Tier::D, Way { faults, ..way(unlucky_four) });
        let of = |rows: &[Row]| rows.iter().filter(|r| matches!(r.entry.what.failure, Failure::Unresolved(_))).count();
        o.line(&format!("{what}; the run says, and the server reads"), format!("{} and {}", of(&ran.work.failed), of(&rows(&m, n))), (of(&ran.work.failed), of(&rows(&m, n))) == (is, is));
    }

    o.title("the first merge, where the baseline is the empty manifest:");
    let mut m = opened(&[files], Baseline::first());
    let (n, _) = went::<Right>(&mut m, 0, Tier::D, way(2));
    let (number_of_it, done) = (number(&m, n), tried(m.merge(n)));
    o.line("the server's number, and the act", format!("{number_of_it}, {done}; the baseline is of commit {:?}", m.state().baseline.commit), number_of_it == "count 0" && m.state().baseline.commit == Some(0));

    o.title("another version of tauten is pinned, and with it a function goes with its law and its cases; each is counted:");
    let whole = { let mut f = files.clone(); f.get_mut("src/policy.rs").unwrap().push_str(&REMINDER.replace("draft.approved != draft.blocked", "draft.approved && !draft.blocked")); f };
    let upgraded = |f: &Files| replaced(f, "tauten.toml", &format!("tauten = \"{RELEASED}\""), "tauten = \"3.0.1-sketch\"");
    let mut m = server(&[&whole, files, &upgraded(&whole), &upgraded(files)]);
    let of = |m: &mut Machine, commit| { let (n, _) = went::<Right>(m, commit, Tier::D, way(3)); (n, m.report(n).expect("a number").count()) };
    let ((_, dropped), (_, pin), (n, both)) = (of(&mut m, 1), of(&mut m, 2), of(&mut m, 3));
    o.line("the function goes; the pin moves; both", format!("count {dropped}; count {pin}; count {both}"), pin == 1 && dropped > 1 && both == dropped + pin);
    let before = tried(m.merge(n));
    let read = m.acknowledge(n).expect("a report").count();
    o.line("the merge before the owner has read that, and after", format!("{before}; {read} read, {}", tried(m.merge(n))), before.starts_with("refused") && m.state().baseline.commit == Some(3));
    let stored = m.state().baseline.manifest.clone();
    let of_another = |from: &str, to: &str| { let text = String::from_utf8(stored.clone()).unwrap(); assert!(text.contains(from)); Baseline { run: None, commit: Some(0), manifest: text.replace(from, to).into_bytes() } };
    let all = files::entries_by_name(&stored).unwrap().len();
    let floors = stored.windows(8).filter(|w| w == b"\"floor\",").count();
    for (what, baseline, is) in [("every entry, for the schema is another one", of_another("\"schema\": 1", "\"schema\": 2"), all), ("the floors, which have another name there", of_another("\"floor\",", "\"least\","), floors)] {
        let mut m = opened(&[&upgraded(files)], baseline);
        let n = of(&mut m, 0).1;
        o.line(&format!("the stored manifest has entries that this tool cannot compare: {what}"), format!("count {n}, of {all} entries"), n == is && is > 0);
    }
    let mut m = opened(&[files], Baseline { run: None, commit: Some(0), manifest: b"{}".to_vec() });
    let (n, _) = went::<Right>(&mut m, 0, Tier::D, way(3));
    o.line("the stored manifest is none", number(&m, n), number(&m, n).starts_with("no number: the store of the server"));

    o.title("two modules define a type called `Four`; a counterexample of the one, and then the function takes the other:");
    let moved = {
        let mut f = four.clone();
        let (from, to) = { let p = &f["src/policy.rs"]; (p.find("#[derive(Clone, PartialEq)]\npub enum Four").unwrap(), p.find("pub fn gate").unwrap()) };
        f.get_mut("src/policy.rs").unwrap().replace_range(from..to, "use crate::other::Four;\n");
        f.insert("src/other.rs".into(), "#[derive(Clone, PartialEq)]\npub enum Four { D, C, B, A }\n".into());
        f
    };
    let mut m = server(&[&small.base, &four, &moved]);
    went::<Right>(&mut m, 1, Tier::D, way(unlucky_four));
    let (n, r) = went::<Right>(&mut m, 2, Tier::D, way(3));
    let asked = r.work.inputs.iter().filter_map(|i| i.only.clone()).collect::<Vec<_>>().join(", ");
    let listed = m.report(n).map_or(0, |r| r.listed.len());
    o.line("the input that is run on the other type", if asked.is_empty() { format!("none, and {listed} from the ledger") } else { asked.clone() }, asked.is_empty() && listed == 1);

    o.title("a run is stopped after the engine that found an input and before the one that runs it alone:");
    let mended = replaced(&four, "src/policy.rs", "{ matches!(x, Four::B | Four::D) }", "{ matches!(x, Four::B) }");
    let mut m = server(&[&small.base, &four, &mended]);
    let (n, _) = went::<Right>(&mut m, 1, Tier::D, Way { killed: Some(found + 1), ..way(unlucky_four) });
    let kept: Vec<Row> = rows(&m, n).into_iter().filter(found_input).collect();
    let (n, _) = went::<Right>(&mut m, 2, Tier::D, way(3));
    o.line("what it leaves, and the count of the commit that mends the function", format!("{}; {}", entries(&kept), number(&m, n)), kept.len() == 1 && matches!(kept[0].entry.what.failure, Failure::Unresolved(_)) && number(&m, n) == "count 1");
    let before = tried(m.merge(n));
    m.acknowledge(n).expect("a report");
    o.line("its merge before the owner has read that, and after", format!("{before}; {}", tried(m.merge(n))), before.starts_with("refused") && m.state().baseline.commit == Some(2));

    o.title("a run away from the server, in a clone that has fetched an older baseline:");
    let mut m = server(&[files, &whole]);
    let fetched = m.base_ref().expect("there is a baseline");
    let (n, _) = went::<Right>(&mut m, 1, Tier::D, way(3));
    m.merge(n).expect("nothing is lost");
    let local = run(Tier::D, Site::of(files, &[("base.json".to_owned(), fetched)].into(), 4));
    let local_says = String::from_utf8_lossy(local.site.written("result.txt").unwrap()).lines().find(|l| l.starts_with("base: ")).unwrap_or("nothing").to_owned();
    let (held, runs) = (m.state().baseline.commit, m.state().runs.len());
    let (n, _) = went::<Right>(&mut m, 0, Tier::D, way(4));
    let at_the_server = number(&m, n);
    o.line("what it says", &local_says, local_says == "base: commit 0, count 0");
    o.line("what the server has of it", format!("its baseline is of commit {}, and it has {runs} runs", held.unwrap()), (held, runs) == (Some(1), 2));
    o.line("the same commit at the server", &at_the_server, at_the_server.strip_prefix("count ").is_some_and(|n| n != "0"));

    o.title("what the server does not accept:");
    let lost = replaced(files, "tauten.toml", "samples = 16", "samples = 8");
    let mut line = |what: &str, got: String, is: &str| o.line(what, &got, got == is);
    let mut m = server(&[files, &lost, &whole]);
    let (n, _) = went::<Right>(&mut m, 1, Tier::D, way(3));
    line("a release of a commit that was never the baseline", tried(m.release(n)), "refused, the commit was never the baseline");
    let (n, _) = went::<Right>(&mut m, 0, Tier::C, way(3));
    line("a release after a run at tier c", tried(m.release(n)), "refused, the run was not at the last tier");
    line("a merge after one, against what tier d had shown", tried(m.merge(n)), "refused, 3 things that the owner has not read");
    let (n, _) = went::<Right>(&mut m, 0, Tier::D, Way { faults: Faults { silent: Some(0), ..Faults::default() }, ..way(4) });
    line("a release after a run that was red", tried(m.release(n)), "refused, the run did not pass");
    let base = m.state().baseline.clone();
    line("a release, and then the same again", format!("{}; {}", tried(m.release(0)), tried(m.release(0))), "accepted; refused, the run was released");
    line("a merge of a run that was merged", tried(m.merge(0)), "refused, the run was merged");
    line("the baseline after a release", if m.state().baseline == base { "the same".into() } else { "another".into() }, "the same");
    let (n, _) = went::<Right>(&mut m, 1, Tier::D, way(5));
    m.acknowledge(n).expect("a report");
    let (other, _) = went::<Right>(&mut m, 2, Tier::D, way(6));
    m.merge(other).expect("nothing is lost");
    let (old, _) = went::<Right>(&mut m, 0, Tier::D, way(7));
    line("a release of an older baseline, which lacks what was added since", tried(m.release(old)), "refused, 15 things that the owner has not read");
    line("a merge whose losses were read against the baseline before", tried(m.merge(n)), "refused, 21 things that the owner has not read");
    let mut m = server(&[files, &lost, &replaced(&lost, "Cargo.toml", "version.workspace = true", "version = \"9.9.9\"")]);
    let (n, _) = went::<Right>(&mut m, 1, Tier::D, way(5));
    m.acknowledge(n).expect("a report");
    let (less, _) = went::<Right>(&mut m, 1, Tier::C, way(5));
    line("a merge after a run at tier c, whose losses were read after one at tier d", tried(m.merge(less)), "refused, 3 things that the owner has not read");
    let (n, _) = went::<Right>(&mut m, 2, Tier::D, way(5));
    line("a merge whose losses were read for another commit", tried(m.merge(n)), "refused, 6 things that the owner has not read");
    let mut m = server(&[&small.base, &added]);
    let (n, _) = went::<Right>(&mut m, 1, Tier::D, way(lucky));
    let (red, _) = went::<Right>(&mut m, 1, Tier::D, way(unlucky));
    line("a merge of a run that drew well, after another run of the commit found an input", tried(m.merge(n)), "refused, the ledger asks for an input that this run did not have");
    line("a merge of the run that found it", tried(m.merge(red)), "refused, the run did not pass");
    line("the owner reads the report of that run", tried(m.acknowledge(red).map(|_| ())), "refused, the run did not pass");

    let mended = replaced(&added, "src/policy.rs", "draft.approved != draft.blocked", "draft.approved && !draft.blocked");
    let mut m = server(&[&small.base, &added, &mended]);
    went::<Right>(&mut m, 1, Tier::D, way(unlucky));
    let (n, _) = went::<Right>(&mut m, 2, Tier::D, way(3));
    let read = m.acknowledge(n).expect("a report").count();
    let (_, next) = went::<Right>(&mut m, 2, Tier::D, way(4));
    let again = next.work.inputs.iter().filter(|i| i.only.is_some()).count();
    o.line("the owner reads a report that does not list an old input; how many are run again after it", format!("{read} read, {again} run again"), (read, again) == (0, 1));

    o.title("what the server accepts today though the owner has not read it. Lean has the same three, and they are open (#569):");
    let by_another = {
        let of = run(Tier::D, Site::of(files, &Kept::new(), 2)).site.written("manifest.json").unwrap().clone();
        let mut all = files::read_manifest(&of).unwrap();
        // The baseline has one answer shown by the kernel. Here tier d shows it by the explorer, and tier c does not show it.
        all.retain(|k, _| k.name() == "Shown answers may_publish approved");
        for e in all.values_mut() { if let Entry::Shown(all) = e { for e in all { if let Evidence::Held { base, .. } = e { *base = Base::Kernel; } } } }
        files::write_manifest(&all)
    };
    let mut m = opened(&[files], Baseline { run: None, commit: Some(0), manifest: by_another });
    let ((full, _), (less, _)) = (went::<Right>(&mut m, 0, Tier::D, way(3)), went::<Right>(&mut m, 0, Tier::C, way(4)));
    let read = m.acknowledge(full).expect("a report").looser;
    let made = |n: usize| m.state().runs[n].read.as_ref().unwrap().get().manifest.clone();
    let less_shown: Vec<String> = counted(&made(full), &made(less)).into_iter().map(|(k, _)| k.name()).collect();
    let done = tried(m.merge(less));
    o.line("the owner reads what one run shows of a claim; another run of the commit, which shows less, is merged", format!("read: {}; less than that: {}; {done}", read.join(", "), less_shown.join(", ")), read.len() == 1 && less_shown.contains(&read[0]) && done == "accepted");
    let loose = replaced(&replaced(files, "tauten.toml", "samples = 16", "samples = 1"), "tauten.toml", "d = 7200", "d = 1000000");
    let mut m = opened(&[&loose], Baseline::first());
    let (n, _) = went::<Right>(&mut m, 0, Tier::D, way(3));
    let (got, done) = (number(&m, n), tried(m.merge(n)));
    o.line("the first merge, with one draw for each law and a million seconds", format!("{got}; {done}"), got == "count 0" && done == "accepted");
    let later = replaced(files, "src/policy.rs", "//! May this draft go out?", "//! May this draft go out? It is a later commit.");
    let mut m = server(&[&whole, files, &later]);
    let (n, _) = went::<Right>(&mut m, 1, Tier::D, way(3));
    let read = m.acknowledge(n).expect("a report").count();
    m.merge(n).expect("the owner has read it");
    let (n, _) = went::<Right>(&mut m, 2, Tier::D, way(4));
    let (got, done) = (number(&m, n), tried(m.merge(n)));
    o.line("a fix of an older commit takes a law out, and the owner reads that; a later commit without the law", format!("{read} read; {got}; {done}"), read == 15 && got == "count 0" && done == "accepted");

    o.title("what the server measures itself, where the run is green or says so:");
    let mut each = |what: &str, go: &dyn Fn(&mut Machine) -> (usize, Ran), is: (u8, Phase)| {
        let mut m = server(&[&small.base]);
        let (n, ran) = go(&mut m);
        let got = (ran.status, m.state().runs[n].phase);
        o.line(what, format!("status {}, and at the server {:?}", got.0, got.1), got == is);
    };
    each("the time of the run is over, and the tool says that it is not", &|m| went::<NeverLate>(m, 0, Tier::D, Way { clock: vec![100, 7301], ..way(3) }), (0, Phase::Stopped));
    each("a run that takes all its time", &|m| went::<Right>(m, 0, Tier::D, Way { clock: vec![100, 7300], ..way(3) }), (0, Phase::Passed));
    each("an engine takes longer than its job has, and the tool waits for it", &|m| went::<TierLimit>(m, 0, Tier::D, Way { faults: Faults { slow: Some((0, 100)), ..Faults::default() }, ..way(3) }), (0, Phase::Failed));
    each("an engine takes all the time of its job", &|m| went::<Right>(m, 0, Tier::D, Way { faults: Faults { slow: Some((0, 60)), ..Faults::default() }, ..way(3) }), (0, Phase::Passed));
    each("the tree is edited during the run, and the engines answered about the commit", &|m| went::<Right>(m, 0, Tier::D, Way { faults: Faults { edited: Some(("src/extra.rs".into(), "pub fn late() {}".into())), ..Faults::default() }, ..way(3) }), (1, Phase::Failed));
    each("the server ends a run whose engines have all answered", &|m| went::<Right>(m, 0, Tier::D, Way { killed: Some(99), ..way(3) }), (0, Phase::Stopped));
    each("an engine gives no answer", &|m| went::<Right>(m, 0, Tier::D, Way { faults: Faults { silent: Some(0), ..Faults::default() }, ..way(3) }), (1, Phase::Failed));
    each("the run makes no facts", &|m| went::<Right>(m, 0, Tier::D, Way { faults: Faults { no_facts: true, ..Faults::default() }, ..way(3) }), (1, Phase::Failed));

    o.title("what the server reads of a run by itself, beside what an honest run says:");
    for (what, commit, id) in [("green", &small.base, 3), ("with a counterexample", &added, unlucky), ("with an input that cannot be written down", &small.with(WORDS), 2), ("with an engine that says something that cannot be read", &small.base, 4)] {
        let mut m = server(&[&small.base, commit]);
        let faults = if id == 4 { says(0, 0, b"no answer of an engine") } else { Faults::default() };
        let (n, ran) = went::<Right>(&mut m, 1, Tier::D, Way { faults, ..way(id) });
        let same = (rows(&m, n) == ran.work.failed, m.state().runs[n].read.as_ref().map(|r| &r.get().manifest) == ran.work.manifest.as_ref(), m.state().runs[n].read.as_ref().is_some_and(|r| r.get().green) == (ran.status == 0), m.state().runs[n].errors == ran.work.errors);
        o.line(&format!("{what}: the rows, the manifest, the colour and the {} errors", ran.work.errors.len()), format!("{same:?}"), same == (true, true, true, true) && (id == 4) == (ran.work.errors.len() == 1));
    }
    let mut m = server(&[&small.base, &added]);
    went::<Right>(&mut m, 1, Tier::D, way(unlucky));
    let (n, ran) = went::<Right>(&mut m, 1, Tier::D, way(lucky));
    let (confirmed, kept) = (m.state().runs[n].confirmed.get().len(), rows(&m, n));
    o.line("an input that the ledger asked for fails again", format!("{confirmed} confirmed; {}; the same rows: {}", entries(&kept), kept == ran.work.failed), confirmed == 1 && kept == ran.work.failed && kept.iter().any(refuted));
    let (n, _) = went::<Right>(&mut m, 0, Tier::D, Way { faults: Faults { no_facts: true, ..Faults::default() }, ..way(5) });
    let why = m.state().runs[n].errors.iter().map(|e| e.0.as_str()).collect::<Vec<_>>().join(", ");
    o.line("a run without a plan; its errors at the server", &why, why == "the run has no plan");
    (format!("\n{}", o.text), o.fine)
}
