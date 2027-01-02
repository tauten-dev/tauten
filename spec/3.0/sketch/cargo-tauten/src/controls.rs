//! What goes wrong when one part is wrong, each beside what the skeleton does; and the changes that must not count.
use crate::{Before, Kept, PRODUCTS, Product, Ran, before, literals::Literals, pinned, run, run_by, verb, with_base};
use sketch_cargo_tauten::ending::{Color, Ending, finish};
use sketch_cargo_tauten::{files, kernel::*, key, ledger::{Ack, Book, Failure, code}, manifest::*, policy::Tier, site::*};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use tauten::design::{Data, End, Invocation, Kernel, Start, verdict::*};

pub fn replaced(files: &Files, file: &str, from: &str, to: &str) -> Files {
    let mut files = files.clone();
    let text = files.get_mut(file).unwrap_or_else(|| panic!("no {file}"));
    assert_eq!(text.matches(from).count(), 1, "{file}: `{from}`");
    *text = text.replace(from, to);
    files
}

macro_rules! wrong { ($($(#[$what:meta])* $name:ident { $($body:tt)* })*) => { $($(#[$what])* #[derive(Debug, PartialEq, Eq, Hash, Data)] pub struct $name; impl Rules for $name { $($body)* })* } }
wrong! {
    ForgetsGenerator { const KEY: fn(&key::Input) -> Hash256 = key::key_without_generator; }
    /// A plan that calls a fresh draw a showing.
    FreshIsShown { const FRESH: Purpose = Purpose::Show; }
    /// The server keeps nothing of a run that did not qualify.
    NoLedger { fn book(_: Book) -> Book { Book::default() } }
    SeedFromBody { const SEED: key::Seed = key::seed_with_the_body; }
    CacheAtD { fn cache(_: Tier) -> bool { true } }
    /// A base that cannot be read is taken for an empty one.
    UnreadableIsNone { fn base(read: Stored) -> Stored { read.map(|r| Ok(r.unwrap_or_default())) } }
    NeverLate { fn finish(_: bool, color: Color) -> Ending { finish(true, color) } }
}

/// The two functions of the verdict as they stood before they were brought in line, on the types of now.
mod then {
    use super::*;
    pub fn includes(shown: &Coverage, asked: &Coverage) -> bool {
        match (shown, asked) { (Coverage::Replayed(runs), Coverage::Replayed(wanted)) => runs.is_superset(wanted), (Coverage::All, Coverage::Replayed(_)) => true, _ => shown.includes(asked) }
    }
    /// It compared the header of the run, whatever the tier, and did not look at assumptions.
    pub fn validate(plan: &Plan, found: &Found) -> Result<(), Invalid> {
        if found.run != plan.header.run.bytes() { return Err(Invalid::AnotherRun) }
        let job = plan.jobs.iter().find(|p| p.job == found.record.job).ok_or(Invalid::NoSuchJob)?;
        if job.key != found.key { return Err(Invalid::AnotherKey) }
        if let Evidence::Held { cover, base, .. } = &found.record.evidence {
            if *base != job.grant.base { return Err(Invalid::AnotherBase) }
            if !includes(&job.grant.cover, cover) { return Err(Invalid::TooMuch) }
        }
        Ok(())
    }
}

struct Out { text: String, fine: bool }
impl Out {
    fn title(&mut self, t: &str) { writeln!(self.text, "{}{t}", if self.text.is_empty() { "" } else { "\n" }).unwrap(); }
    /// One line, and whether it is as it has to be.
    fn line(&mut self, what: &str, got: impl std::fmt::Display, fine: bool) { self.fine &= fine; writeln!(self.text, "  {what}: {got}{}", if fine { "" } else { "  WRONG" }).unwrap(); }
}
fn count(ran: &Ran) -> String { match ran.work.compared.as_ref().unwrap() { Comparison::Counted(all) => format!("count {}", all.len() + ran.work.listed.len()), Comparison::NoBase(all) => format!("no base, {} relaxations", all.len()), Comparison::NotComparable(why) => format!("not comparable, {why}") } }
fn started(ran: &Ran) -> (usize, usize) { let cached = ran.work.found.iter().filter(|(_, c)| *c).count(); (ran.work.found.len() - cached, cached) }
fn law_key(ran: &Ran, name: &str) -> Hash256 {
    let c = ran.work.claims.iter().find(|c| c.name == name).unwrap();
    ran.work.plan.as_ref().unwrap().jobs.iter().find(|j| j.job.claim == c.id).unwrap().key
}

pub fn all(runs: &[(&str, Tier, Ran)], literals: &mut Literals) -> (String, bool) {
    let mut o = Out { text: String::new(), fine: true };
    let befores: Vec<Before> = PRODUCTS.iter().map(before).collect();
    let draft = (&PRODUCTS[1], &befores[1]);
    key_and_cache(&mut o, draft, literals);
    comparison_and_end(&mut o, draft, literals);
    verdict_then_and_now(&mut o, draft);
    for (product, before) in PRODUCTS.iter().zip(&befores) { manifest_follows_the_tree(&mut o, product, before, literals); }
    for (product, before) in PRODUCTS.iter().zip(&befores) { taken_away(&mut o, product, before, literals); }
    not_checked(&mut o, &befores[1].files);
    the_ledger(&mut o, &befores[1].files, literals);
    at_the_seams(&mut o, &befores[1].files);
    statuses(&mut o, runs);
    (o.text, o.fine)
}

/// The product with a generator of its own.
fn with_generator(files: &Files) -> Files {
    let end = "pub fn may_publish(draft: &Draft)";
    replaced(files, "src/policy.rs", end, &format!("#[tauten::generator(of = may_publish)]\npub fn drafts(n: u64) -> Draft {{ Draft {{ approved: n % 2 == 0, blocked: n % 3 == 0 }} }}\n{end}"))
}
fn key_and_cache(o: &mut Out, (product, before): (&Product, &Before), literals: &mut Literals) {
    o.title("a key that leaves out what makes the inputs; the generator of the draft is edited:");
    let (old, new) = (with_generator(&before.files), replaced(&with_generator(&before.files), "src/policy.rs", "approved: n % 2 == 0", "approved: false"));
    let key = |ran: &Ran| law_key(ran, product.law);
    let first = run(Tier::B, Site::of(&old, &Kept::new(), 4));
    let right = key(&first) != key(&run(Tier::B, Site::of(&new, &first.site.kept(), 5)));
    let first = run_by::<ForgetsGenerator>(Tier::B, Site::of(&old, &Kept::new(), 4));
    let second = run_by::<ForgetsGenerator>(Tier::B, Site::of(&new, &first.site.kept(), 5));
    let word = |changed| if changed { "another key" } else { "the same key" };
    o.line("the key of the input", word(right), right);
    o.line("the key without the generator", word(key(&first) != key(&second)), key(&first) == key(&second));
    // What the record says that it covers names the generator too, so the old record is not within what the job can show.
    let old_record = first.work.found.iter().find(|(f, _)| f.key == key(&first)).unwrap().0.clone();
    let mut as_this_job = old_record.clone();
    as_this_job.record.job = second.work.plan.as_ref().unwrap().jobs.iter().find(|j| j.key == key(&second)).unwrap().job.clone();
    let caught = validate(second.work.plan.as_ref().unwrap(), as_this_job).err();
    o.line("and the old record, offered to the new job", format!("{caught:?}"), caught == Some(Invalid::TooMuch));

    o.title("a tier d that reads a cache; the stale commit, with a planted record for each of its jobs:");
    let stale = (product.stale)(&before.files);
    let honest = run(Tier::D, Site::of(&stale, &Kept::new(), 6));
    let planted: Kept = honest.work.plan.as_ref().unwrap().jobs.iter().map(|j| {
        let evidence = Evidence::Held { cover: j.grant.cover.clone(), base: j.grant.base, assumes: j.grant.assumes.clone() };
        (format!("cache/{}", files::cached_as(&j.job, &j.key)), files::write_record(&Found { record: Record { job: j.job.clone(), evidence }, key: j.key, run: [9; 16] }))
    }).collect();
    let right = run(Tier::D, Site::of(&stale, &planted, 7));
    o.line("the tier as it is", format!("status {}, {} engines started, {} files of the cache read", right.status, started(&right).0, right.site.cache_reads()), (right.status, started(&right).1, right.site.cache_reads()) == (1, 0, 0));
    let wrong = run_by::<CacheAtD>(Tier::D, Site::of(&stale, &planted, 7));
    o.line("with a cache", format!("status {}, {} engines started, {} records from the cache", wrong.status, started(&wrong).0, started(&wrong).1), wrong.status == 0 && started(&wrong).1 > 0);
    literals.run("the stale commit at tier d, beside a cache of planted records", &right);
    // The wrong tool is judged by the definition too: as a run that reads a cache, it is green there as well.
    literals.run("the same, by a tool that reads a cache at tier d", &wrong);
}

fn comparison_and_end(o: &mut Out, (product, before): (&Product, &Before), literals: &mut Literals) {
    o.title("a base that this tool cannot read, because its schema is another one:");
    let later = String::from_utf8(before.manifest.clone()).unwrap().replacen("\"schema\": 1", "\"schema\": 2", 1).into_bytes();
    let site = || Site::of(&before.files, &with_base(Kept::new(), &later), 3);
    let (right, wrong) = (run(Tier::C, site()), run_by::<UnreadableIsNone>(Tier::C, site()));
    o.line("the comparison as it is", count(&right), matches!(right.work.compared, Some(Comparison::NotComparable(_))));
    o.line("one that takes it for an empty base", count(&wrong), count(&wrong) == "count 0");
    let differs = across(Ok(&Manifest::new()), right.work.manifest.as_ref().unwrap(), &before.qualified.work.manifest.clone().map(Ok), false);
    o.line("two tools that derive different manifests of one tree", if matches!(differs, Comparison::NotComparable(_)) { "not comparable" } else { "a count" }, matches!(differs, Comparison::NotComparable(_)));

    o.title("a run that takes longer than its tier allows, with everything shown:");
    let late = || { let mut s = Site::of(&before.files, &Kept::new(), 3); s.clock = vec![100, 100 + 61]; s };
    let (right, wrong) = (run(Tier::B, late()), run_by::<NeverLate>(Tier::B, late()));
    o.line("the end as it is", format!("status {}", right.status), right.status == 2);
    o.line("an end that gives the colour all the same", format!("status {}", wrong.status), wrong.status == 0);
    literals.run("a run over its budget", &right);
    let tool = &files_of("cargo-tauten");
    let wrong = run(Tier::B, Site::of(&replaced(tool, "src/ending.rs", "{ if in_time { Ending::Verdict(color) } else { Ending::OverBudget } }", "{ Ending::Verdict(color) }"), &Kept::new(), 3));
    o.line("the tool with such an end, judged by itself", format!("status {}, {}", wrong.status, wrong.work.reasons.join("; ")), wrong.status == 1);

    o.title("a record of one run in another:");
    let (one, two) = (run(Tier::B, Site::of(&before.files, &Kept::new(), 1)), run(Tier::B, Site::of(&before.files, &Kept::new(), 2)));
    let (p1, p2, owed) = (one.work.plan.as_ref().unwrap(), two.work.plan.as_ref().unwrap(), one.work.owed());
    let valid = || one.work.found.iter().map(|(f, _)| validate(p1, f.clone()).expect("the run judged it")).collect::<Vec<_>>();
    let color = |v: Verdict| match v { Verdict::Green(_) => "green".to_owned(), Verdict::Red(why) => format!("red, {} records of another run", why.iter().filter(|r| matches!(r, Reason::NotOfThisRun(_))).count()) };
    let (own, other) = (color(verdict(p1, &owed, &valid(), &[])), color(verdict(p2, &owed, &valid(), &[])));
    o.line("its valid records, in the verdict of its own run", &own, own == "green");
    o.line("the same valid records, in the verdict of the next run on the same tree", &other, other.starts_with("red, 4"));
    let qualify = before.qualified.work.plan.as_ref().unwrap();
    let job = &qualify.jobs[0];
    let found = Found { record: Record { job: job.job.clone(), evidence: one.work.found[0].0.record.evidence.clone() }, key: job.key, run: [1; 16] };
    let caught = validate(qualify, found).err();
    o.line("its file, offered to a run at tier d", format!("{caught:?}"), caught == Some(Invalid::AnotherRun));
    let _ = product;
}

fn verdict_then_and_now(o: &mut Out, (_, before): (&Product, &Before)) {
    o.title("the functions of the verdict, before they followed the definition and now:");
    let ran = run(Tier::C, Site::of(&before.files, &before.kept, 3));
    let plan = ran.work.plan.as_ref().unwrap();
    let verifier = plan.jobs.iter().find(|j| j.grant.base == Base::Verifier).unwrap();
    let record = |run, assumes| Found { record: Record { job: verifier.job.clone(), evidence: Evidence::Held { cover: Coverage::All, base: Base::Verifier, assumes } }, key: verifier.key, run };
    let word = |r: Result<(), Invalid>| r.map_or_else(|e| format!("refused, {e:?}"), |()| "admitted".into());
    let mut both = |what: &str, found: Found, was: &str, is: &str| {
        let (a, b) = (word(then::validate(plan, &found)), word(validate(plan, found).map(|_| ())));
        o.line(what, format!("{a}; now {b}"), a == was && b == is);
    };
    both("a record from the cache that the run reads", record([1; 16], verifier.grant.assumes.clone()), "refused, AnotherRun", "admitted");
    both("a record that leaves out what its job assumes", record([3; 16], Default::default()), "admitted", "refused, HidesAnAssumption");
    let (none, one) = (Coverage::Replayed(Default::default()), Coverage::Replayed([Hash256([1; 32])].into()));
    let yes = |b| if b { "a coverage" } else { "no coverage" };
    o.line("a replay of no run, asked for and shown", format!("{}; now {}", yes(then::includes(&none, &none)), yes(none.includes(&none))), then::includes(&none, &none) && !none.includes(&none) && one.includes(&one));
}

/// The file with its items in the opposite order.
fn turned(text: &str) -> String {
    let file = syn::parse_file(text).unwrap();
    file.items.iter().rev().map(|i| quote::ToTokens::to_token_stream(i).to_string() + "\n").collect()
}
fn manifest_follows_the_tree(o: &mut Out, product: &Product, before: &Before, literals: &mut Literals) {
    let source = if product.name == "tool" { "src/ending.rs" } else { "src/policy.rs" };
    let text = |f: fn(&str) -> String| { let mut files = before.files.clone(); let t = files.get_mut(source).unwrap(); *t = f(t); files };
    let base = || with_base(Kept::new(), &before.manifest);
    let qualify = |literals: &mut Literals, what: &str, files: &Files| { let r = run(Tier::D, Site::of(files, &base(), 3)); literals.run(&format!("{}: {what}", product.name), &r); r };
    let old_key = law_key(&before.qualified, product.law);
    let of = |r: &Ran| format!("{}, {}, {} tree", count(r), if law_key(r, product.law) == old_key { "the same key" } else { "another key" }, if r.work.tree == before.qualified.work.tree { "the same" } else { "another" });

    o.title(&format!("{}: commits that change nothing that is promised, qualified against the manifest before:", product.name));
    let version = replaced(&before.files, "Cargo.toml", "version.workspace = true", "version = \"9.9.9\"");
    for (what, files) in [
        ("another version of the package", version),
        ("the items in the opposite order", text(turned)),
        ("comments", text(|t| format!("//! Other words.\n{}", t.trim_start_matches(|c| c == '/' || c == '!').split_once('\n').unwrap().1).replace("\npub fn ", "\n/// More words.\npub fn "))),
        ("a new function that nothing refers to", text(|t| format!("{t}\npub fn unrelated(n: u8) -> u8 {{ n / 2 }}\n"))),
    ] {
        let r = qualify(literals, what, &files);
        let got = of(&r);
        o.line(what, format!("status {}, {got}", r.status), r.status == 0 && got == "count 0, the same key, another tree");
    }
    let body = match product.name {
        "tool" => replaced(&before.files, source, "{ if in_time { Ending::Verdict(color) } else { Ending::OverBudget } }", "{ if !in_time { return Ending::OverBudget } Ending::Verdict(color) }"),
        _ => replaced(&before.files, source, "{ draft.approved && !draft.blocked }", "{ if draft.blocked { false } else { draft.approved } }"),
    };
    let r = qualify(literals, "another body of the function, and still right", &body);
    let got = of(&r);
    o.line("another body of the function, and still right", format!("status {}, {got}", r.status), r.status == 0 && got == "count 0, another key, another tree");
    let wrong_before = run_by::<SeedFromBody>(Tier::D, Site::of(&before.files, &Kept::new(), 2));
    let wrong = run_by::<SeedFromBody>(Tier::D, Site::of(&body, &with_base(Kept::new(), wrong_before.site.written("manifest.json").unwrap()), 3));
    o.line("the same with a seed that is made from the body", format!("status {}, {}", wrong.status, count(&wrong)), wrong.status == 0 && count(&wrong) != "count 0");
    literals.run(&format!("{}: a seed that is made from the body", product.name), &wrong);

    let wrong_before = run_by::<FreshIsShown>(Tier::D, Site::of(&before.files, &Kept::new(), 2));
    let wrong = run_by::<FreshIsShown>(Tier::D, Site::of(&before.files, &with_base(Kept::new(), wrong_before.site.written("manifest.json").unwrap()), 3));
    o.line("the same tree, with the fresh draws of each run in the manifest", format!("status {}, {}", wrong.status, count(&wrong)), wrong.status == 0 && count(&wrong) != "count 0");
    literals.run(&format!("{}: fresh draws in the manifest", product.name), &wrong);

    o.title(&format!("{}: commits that change what is promised:", product.name));
    let (invariant, case) = match product.name {
        "tool" => (replaced(&before.files, source, "pub enum Color { Red, Green }", "pub enum Color { Red, Green, Blue }"), replaced(&before.files, source, "#[tauten::case(of = finish, gives = Ending::OverBudget)]\npub fn green_too_late() -> (bool, Color) { (false, Color::Green) }", "")),
        _ => (replaced(&before.files, source, "pub struct Draft { pub approved: bool,", "#[repr(C)] pub struct Draft { pub approved: bool,"), replaced(&before.files, source, "#[tauten::case(of = may_publish, gives = false)]\npub fn blocked_later() -> Draft { Draft { approved: true, blocked: true } }", "")),
    };
    for (what, files) in [("the law, the function and not the case", (product.stale)(&before.files)), ("the type of the input", invariant), ("a case less", case), ("the pin of the toolchain", pinned(&before.files)),
        ("fewer draws", replaced(&before.files, "tauten.toml", "samples = 16", "samples = 8")), ("more draws", replaced(&before.files, "tauten.toml", "samples = 16", "samples = 32"))] {
        let r = qualify(literals, what, &files);
        let why = if r.status == 0 { String::new() } else { format!(": {}", r.work.reasons.join("; ")) };
        o.line(what, format!("status {}, {}{why}", r.status, count(&r)), (count(&r) == "count 0") == (what == "more draws"));
    }
}

/// From a green run at each tier, one thing is taken away or changes under it.
fn taken_away(o: &mut Out, product: &Product, before: &Before, literals: &mut Literals) {
    o.title(&format!("{}: from a green run, one thing at a time is taken away:", product.name));
    let site = || Site::of(&before.files, &with_base(Kept::new(), &before.manifest), 3);
    for tier in [Tier::B, Tier::C, Tier::D] {
        let whole = run(tier, site());
        let jobs = whole.site.engines.len();
        let red = (0..jobs).filter(|n| { let mut s = site(); s.faults.silent = Some(*n); let r = run(tier, s); literals.run(&format!("{} {}, engine {n} gives no answer", product.name, tier.letter()), &r); r.status == 1 }).count();
        o.line(&format!("{}, the answer of one engine, each of {jobs}", verb(tier)), format!("{red} red"), whole.status == 0 && red == jobs);
    }
    let mut with = |what: &str, change: &dyn Fn(&mut Faults)| {
        let status: Vec<u8> = Tier::ALL.iter().map(|t| { let mut s = site(); change(&mut s.faults); let r = run(*t, s); literals.run(&format!("{} {}, {what}", product.name, t.letter()), &r); r.status }).collect();
        o.line(&format!("{what}, at the four tiers"), format!("status {}", status.iter().map(u8::to_string).collect::<Vec<_>>().join(" ")), status == [1; 4]);
    };
    with("the file of facts", &|f| f.no_facts = true);
    with("facts of another schema", &|f| f.facts_schema = true);
    with("the tree is edited during the run", &|f| f.edited = Some(("src/extra.rs".into(), "pub fn late() {}".into())));
    let source = if product.name == "tool" { "src/ending.rs" } else { "src/policy.rs" };
    let facts = before.qualified.work.facts.as_ref().unwrap();
    let (mut red, mut counted, mut quiet, mut total) = (0, 0, 0, 0);
    for s in facts.statements.iter().filter(|s| s.of == product.subject) {
        let text = without(&before.files[source], &s.name);
        let r = run(Tier::D, Site::of(&[before.files.clone(), BTreeMap::from([(source.to_owned(), text)])].into_iter().flatten().collect(), &with_base(Kept::new(), &before.manifest), 3));
        total += 1;
        match (r.status, count(&r).as_str()) { (1, _) => red += 1, (0, "count 0") => quiet += 1, _ => counted += 1 }
    }
    o.line(&format!("one statement, each of {total}"), format!("{red} red, {counted} green and counted, {quiet} green and not counted"), quiet == 0 && red > 0);
}
/// The file without one of its items.
fn without(text: &str, name: &str) -> String {
    let file = syn::parse_file(text).unwrap();
    file.items.iter().filter(|i| !matches!(i, syn::Item::Fn(f) if f.sig.ident == name)).map(|i| quote::ToTokens::to_token_stream(i).to_string() + "\n").collect()
}

/// From which result can a reader tell which function was left unchecked?
fn not_checked(o: &mut Out, files: &Files) {
    o.title("two commits that add a function with no statement about it, `total` and `average`:");
    let said = |name: &str| {
        let mut f = files.clone();
        f.get_mut("src/policy.rs").unwrap().push_str(&format!("\npub fn {name}(n: u8) -> u8 {{ if n > 9 {{ n / 2 }} else {{ n }} }}\n"));
        let r = run(Tier::B, Site::of(&f, &Kept::new(), 3));
        assert_eq!(r.status, 0);
        String::from_utf8(r.site.written("result.txt").unwrap().clone()).unwrap()
    };
    let (a, b) = (said("total"), said("average"));
    let named = |t: &str| t.lines().find(|l| l.starts_with("functions that owe nothing")).unwrap_or("nothing").to_owned();
    let numbers = |t: &str| t.lines().filter(|l| !l.starts_with("functions that owe nothing")).collect::<Vec<_>>().join("\n");
    o.line("the results, without the names", if numbers(&a) == numbers(&b) { "the same" } else { "different" }, numbers(&a) == numbers(&b));
    o.line("the names in the first", named(&a), named(&a).contains("total") && !named(&a).contains("average"));
    o.line("the names in the second", named(&b), named(&b).contains("average") && !named(&b).contains("total"));
}

/// A function that is wrong for a draft that is blocked and not approved, its law, and two cases that do not show it.
const REMINDER: &str = "
pub fn may_remind(draft: &Draft) -> bool { draft.approved != draft.blocked }
#[tauten::law(of = may_remind)]
pub fn reminds_of_what_goes_out(draft: &Draft, out: &bool) -> bool { *out == (draft.approved && !draft.blocked) }
#[tauten::case(of = may_remind, gives = true)]
pub fn remind_approved() -> Draft { Draft { approved: true, blocked: false } }
#[tauten::case(of = may_remind, gives = false)]
pub fn remind_waiting() -> Draft { Draft { approved: false, blocked: false } }
";
/// One refuted claim into the ledger, and back as a job of the next run.
fn the_ledger(o: &mut Out, files: &Files, literals: &mut Literals) {
    // One draw for each law, and no verifier, so that a run can miss the input.
    let base = replaced(&replaced(files, "tauten.toml", "samples = 16", "samples = 1"), "tauten.toml", "class = \"decision\"", "class = \"law\"");
    let with = |more: &str| { let mut f = base.clone(); f.get_mut("src/policy.rs").unwrap().push_str(more); f };
    let qualified = run(Tier::D, Site::of(&base, &Kept::new(), 1));
    let manifest = qualified.site.written("manifest.json").unwrap().clone();
    let kept = |book: &Book| { let mut k = with_base(Kept::new(), &manifest); k.insert("ledger.json".into(), files::write_book(book)); k };
    let none = Book::default();
    let added = with(REMINDER);
    let by = |status: u8| (2..=40).find(|n| run(Tier::D, Site::of(&added, &kept(&none), *n)).status == status).expect("one draw in four meets the input");
    let (unlucky, lucky) = (by(1), by(0));
    let first = run(Tier::D, Site::of(&added, &kept(&none), unlucky));
    let (name, id) = { let c = first.work.claims.iter().find(|c| c.id.subject == "may_remind" && c.id.kind == "law").unwrap(); (c.name.clone(), c.id.clone()) };
    let book = files::read_book(first.site.written("failed.json").unwrap()).unwrap();
    let word = |f: &Failure| match f { Failure::Refuted(x) => format!("refuted by {}", String::from_utf8_lossy(x)), Failure::Unmet => "not met".into() };
    let entries = |b: &Book| b.entries.iter().map(|e| format!("{}, {}", e.what.claim.name(), word(&e.what.failure))).collect::<Vec<_>>().join("; ");

    o.title("the ledger: a commit adds a function with a law that it breaks for one input, and a run draws one input for each law:");
    literals.run("the ledger: the run that draws the input", &first);
    o.line("the run that draws it", format!("status {}, {}", first.status, count(&first)), first.status == 1);
    o.line("what it leaves", entries(&book), book.entries.len() == 1 && matches!(book.entries[0].what.failure, Failure::Refuted(_)) && id == book.entries[0].what.claim);
    let again = |r: &Ran| r.work.plan.as_ref().unwrap().jobs.iter().filter(|j| matches!(j.job.purpose, Purpose::Replay(_))).filter_map(|j| r.work.found.iter().find(|(f, _)| f.record.job == j.job)).map(|(f, _)| match &f.record.evidence { Evidence::Refuted { .. } => "again and fails", Evidence::Held { .. } => "again and holds" }).collect::<Vec<_>>().join("; ");
    let got = |r: &Ran| { let a = again(r); format!("status {}, {}{}", r.status, count(r), if a.is_empty() { String::new() } else { format!(", the input is run {a}") }) };
    // The law under its name asks for nothing where the draft is blocked.
    let weak = replaced(&added, "src/policy.rs", "{ *out == (draft.approved && !draft.blocked) }", "{ draft.blocked || *out == draft.approved }");
    let mended = replaced(&added, "src/policy.rs", "{ draft.approved != draft.blocked }", "{ draft.approved && !draft.blocked }");
    let code_only = with("\npub fn may_remind(draft: &Draft) -> bool { draft.approved != draft.blocked }\n");
    let typed = { let t = replaced(&added, "src/policy.rs", "pub struct Draft { pub approved: bool,", "pub struct Draft { pub old: bool, pub approved: bool,"); let mut t = t; let s = t.get_mut("src/policy.rs").unwrap(); *s = s.replace("Draft { approved", "Draft { old: false, approved"); t };
    for (what, files, is) in [
        ("the same commit, and the next run draws another", &added, "status 1, count 0, the input is run again and fails"),
        ("the law is taken out and the code stays", &code_only, "status 0, count 1"),
        ("the law asks for less under its name", &weak, "status 0, count 1, the input is run again and holds"),
        ("the code is mended", &mended, "status 0, count 0, the input is run again and holds"),
    ] {
        let wrong = run_by::<NoLedger>(Tier::D, Site::of(files, &kept(&book), lucky));
        let right = run(Tier::D, Site::of(files, &kept(&book), lucky));
        literals.run(&format!("the ledger: {what}"), &right);
        literals.run(&format!("no ledger: {what}"), &wrong);
        o.line(&format!("{what}; on a server without a ledger"), got(&wrong), got(&wrong) == "status 0, count 0");
        o.line(&format!("{what}; with the ledger"), got(&right), got(&right) == is);
    }
    let r = run(Tier::D, Site::of(&typed, &kept(&book), lucky));
    literals.run("the ledger: the type of the input has another field", &r);
    o.line("the type of the input has another field, so the input cannot be run", format!("{} from the ledger{}", r.work.listed.len(), again(&r)), r.work.listed.len() == 1 && again(&r).is_empty());

    let removed = run(Tier::D, Site::of(&code_only, &kept(&book), lucky));
    let read = |files: &Files| Book { acks: vec![Ack { code: code(run(Tier::A, Site::of(files, &Kept::new(), 1)).work.facts.as_ref().unwrap(), &id).map(|h| (name.clone(), h)).into_iter().collect(), list: book.entries.clone() }], ..book.clone() };
    for (what, acks, is) in [("the owner acknowledged that list", read(&code_only), "status 0, count 0"), ("the owner acknowledged a list where the function was gone", read(&base), "status 0, count 1")] {
        let r = run(Tier::D, Site::of(&code_only, &kept(&acks), lucky));
        literals.run(&format!("the ledger: {what}"), &r);
        o.line(&format!("the law is taken out; {what}"), got(&r), got(&r) == is);
    }
    assert_eq!(removed.work.listed.len(), 1);

    o.title("a run that does not come to its end, on the commit that breaks its law:");
    let engine = first.work.found.iter().position(|(f, _)| matches!(f.record.evidence, Evidence::Refuted { .. })).unwrap();
    let left: Vec<usize> = first.site.left.iter().map(|b| files::read_book(b).unwrap().entries.len()).collect();
    o.line("what is on the disk when its first engine starts", format!("{} claims not met, of {} that need an engine", left[0], first.work.owed().iter().filter(|o| matches!(o.minimum, Minimum::Need { .. })).count()), left[0] == first.work.owed().iter().filter(|o| matches!(o.minimum, Minimum::Need { .. })).count());
    let after = first.site.left.get(engine + 1).map(|b| files::read_book(b).unwrap());
    let has = after.as_ref().is_some_and(|b| b.entries.iter().any(|e| e.what.claim == id && matches!(e.what.failure, Failure::Refuted(_))));
    o.line("and when it is killed after the one that found the input", if has { "the counterexample is there" } else { "nothing of it" }, has);
    let mut site = Site::of(&added, &kept(&none), unlucky);
    site.clock = vec![0, 7201];
    let late = run(Tier::D, site);
    literals.run("the ledger: a run over its budget", &late);
    o.line("its time is over", format!("status {}, and it leaves: {}", late.status, entries(&Book { entries: late.work.failed.clone(), acks: vec![] })), late.status == 2 && late.work.failed.len() == 1);
    let mut site = Site::of(&added, &kept(&none), lucky);
    site.faults.silent = Some(engine);
    let silent = run(Tier::D, site);
    literals.run("the ledger: an engine without an answer", &silent);
    o.line("the engine of the fresh draw gives no answer, and the other draw meets the minimum", format!("status {}, and it leaves: {}", silent.status, entries(&Book { entries: silent.work.failed.clone(), acks: vec![] })), silent.work.failed.len() == 1 && silent.work.failed[0].what.failure == Failure::Unmet);

    o.title("a run on the server that has no ledger, or one that cannot be read:");
    for (what, bytes) in [("none", None), ("with a field that is not known", Some(String::from_utf8(files::write_book(&none)).unwrap().replacen("{", "{ \"quiet\": 1,", 1)))] {
        let status: Vec<String> = [Tier::C, Tier::D].iter().map(|t| {
            let mut s = Site::of(&base, &with_base(Kept::new(), &manifest), 3);
            match &bytes { None => s.memory.files.remove("./target/tauten/ledger.json"), Some(b) => s.memory.files.insert("./target/tauten/ledger.json".into(), b.clone().into_bytes()) };
            format!("{} {}", t.letter(), run(*t, s).status)
        }).collect();
        o.line(what, status.join(", "), status[1] == "d 1");
    }
}

/// Two inputs that print the same. Only `D` breaks the law, and no case is about it.
const FOUR: &str = "
#[derive(Clone, PartialEq)]
pub enum Four { A, B, C, D }
impl std::fmt::Debug for Four { fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { f.write_str(\"A\") } }
pub fn gate(x: &Four) -> bool { matches!(x, Four::B | Four::D) }
#[tauten::law(of = gate)]
pub fn only_b(x: &Four, out: &bool) -> bool { *out == matches!(x, Four::B) }
#[tauten::case(of = gate, gives = false)]
pub fn a_stays() -> Four { Four::A }
#[tauten::case(of = gate, gives = true)]
pub fn b_goes() -> Four { Four::B }
";
/// What one part hands to the next, with values that are not the trivial ones.
fn at_the_seams(o: &mut Out, files: &Files) {
    let base = replaced(&replaced(files, "tauten.toml", "samples = 16", "samples = 1"), "tauten.toml", "class = \"decision\"", "class = \"law\"");
    let manifest = run(Tier::D, Site::of(&base, &Kept::new(), 1)).site.written("manifest.json").unwrap().clone();
    let with = |more: &str| { let mut f = base.clone(); f.get_mut("src/policy.rs").unwrap().push_str(more); f };
    let kept = |entries: Vec<_>| { let mut k = with_base(Kept::new(), &manifest); k.insert("ledger.json".into(), files::write_book(&Book { entries, acks: vec![] })); k };
    let word = |f: &Failure| match f { Failure::Refuted(x) => format!("refuted by {}", String::from_utf8_lossy(x)), Failure::Unmet => "not met".into() };

    o.title("a type whose two values print the same; a law that one of them breaks:");
    let four = with(FOUR);
    let by = |status: u8| (2..=60).find(|n| run(Tier::D, Site::of(&four, &kept(vec![]), *n)).status == status).expect("one draw in four meets the input");
    let (unlucky, lucky) = (by(1), by(0));
    let first = run(Tier::D, Site::of(&four, &kept(vec![]), unlucky));
    o.line("what the run that draws it leaves", first.work.failed.iter().map(|f| word(&f.what.failure)).collect::<Vec<_>>().join("; "), true);
    let second = run(Tier::D, Site::of(&four, &kept(first.work.failed.clone()), lucky));
    o.line("the same commit, and the next run draws another", format!("status {}, {}", second.status, count(&second)), true);

    o.title("a claim with two jobs, of which one refutes it and the other gives no answer:");
    let added = with(REMINDER);
    let refuted = |r: &Ran| r.work.found.iter().position(|(f, _)| matches!(f.record.evidence, Evidence::Refuted { .. }));
    let unlucky = (2..=40).find(|n| run(Tier::D, Site::of(&added, &kept(vec![]), *n)).status == 1).unwrap();
    let engine = refuted(&run(Tier::D, Site::of(&added, &kept(vec![]), unlucky))).unwrap();
    let mut site = Site::of(&added, &kept(vec![]), unlucky);
    site.faults.silent = Some(engine - 1);
    let r = run(Tier::D, site);
    o.line("what it leaves", r.work.failed.iter().map(|f| format!("{}, {}", f.what.claim.name(), word(&f.what.failure))).collect::<Vec<_>>().join("; "), true);

    o.title("an engine that takes 100 seconds, for a job whose limit is 60, in a run that may take 7200:");
    let mut site = Site::of(&base, &kept(vec![]), 3);
    site.faults.slow = Some((0, 100));
    let r = run(Tier::D, site);
    let limit = r.work.inputs[0].config.seconds;
    o.line("the limit in the key, and how the run ends", format!("{limit} seconds, status {}", r.status), true);
}

fn statuses(o: &mut Out, runs: &[(&str, Tier, Ran)]) {
    o.title("every run of the table:");
    let green: Vec<_> = runs.iter().filter(|(_, _, r)| r.status == 0).collect();
    let agree = runs.iter().all(|(_, _, r)| (r.status == 0) == (r.work.reasons.is_empty() && !r.work.late));
    o.line(&format!("status 0 and a green verdict, {} of {}", green.len(), runs.len()), if agree { "together in each" } else { "apart" }, agree);
    let ask = |args: &[&str]| {
        let inv = Invocation { args: args.iter().map(|a| (*a).to_owned()).collect(), vars: BTreeMap::new() };
        match <CargoTauten as Kernel>::start(&inv) { Start::Run { .. } => "a check".to_owned(), Start::End(End::Told(_)) => "told, status 0".into(), Start::End(End::Usage(_)) => "usage".into() }
    };
    let got = [vec!["tauten", "--help"], vec!["tauten", "qualify"], vec!["tauten"], vec!["tauten", "biuld"], vec!["tauten", "test"]].map(|a| ask(&a)).join("; ");
    o.line("asked for help; to qualify on no build server; for nothing; for no command; to test", &got, got == "told, status 0; usage; usage; usage; a check");
    let first = runs.iter().filter(|(_, t, _)| *t == Tier::A);
    o.line("at tier a, files of records read and engines started", first.clone().map(|(_, _, r)| r.site.cache_reads() + r.site.engines.len()).sum::<usize>(), first.clone().all(|(_, _, r)| r.site.cache_reads() + r.site.engines.len() == 0));
    let stale: Vec<String> = runs.iter().filter(|(m, _, _)| *m == "stale").map(|(_, t, r)| format!("{} {}", t.letter(), r.status)).collect();
    o.line("the stale case, by tier, for the tool and for the draft", stale.join(", "), stale == ["a 0", "b 1", "c 1", "d 1", "a 0", "b 1", "c 1", "d 1"]);
}
