//! What goes wrong when one part is wrong, each beside what the skeleton does; and the changes that must not count.
use crate::{Before, Kept, PRODUCTS, Product, before, believes::{number as at_the_server, opened, rows, server, way, went}, literals::Literals, pinned, run, run_by, with_base};
use sketch_cargo_tauten::ending::{Color, Ending, finish};
use sketch_cargo_tauten::{files, kernel::*, key, ledger::{self, Ack, Book, Failure, Row, What, code}, manifest::*, policy::{Amount, Floor, Policy, Tier}, server::*, site::*};
use sketch_facts::UnitFacts;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use tauten::design::{Data, End, Ended, Invocation, Kernel, Start, verdict::*};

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
    /// It takes an engine that found a counterexample to have said that the law holds.
    HearsNoFailure { fn heard(of: &Planned, mut f: Found) -> Found { if let Evidence::Refuted { .. } = f.record.evidence { f.record.evidence = Evidence::Held { cover: of.grant.cover.clone(), base: of.grant.base, assumes: of.grant.assumes.clone() }; } f } }
    SeedFromBody { const SEED: key::Seed = key::seed_with_the_body; }
    CacheAtD { fn cache(_: Tier) -> bool { true } }
    /// A base that cannot be read is taken for an empty one.
    UnreadableIsNone { fn base(read: Stored) -> Stored { read.map(|r| Ok(r.unwrap_or_default())) } }
    /// An engine may take all the time of the tier.
    TierLimit { const LIMITS: bool = false; }
    SaysOldPins { fn says(mut m: Manifest) -> Manifest { let old = Entry::Fixed(sketch_facts::hash_of(&"1.98.0")); m.insert(Pin::Toolchain.key(), old); m } }
    /// It says that the floors ask for the sixteen draws of the base.
    SaysOldFloors { fn says(m: Manifest) -> Manifest { m.into_iter().map(|(k, e)| (k, match e { Entry::Floor(Floor::Need { amount: Amount::Draws(8), bases }) => Entry::Floor(Floor::Need { amount: Amount::Draws(16), bases }), e => e })).collect() } }
    HidesAssumptions { fn says(m: Manifest) -> Manifest { without_assumptions(&m) } }
    /// It reads eight draws in the policy and says sixteen to itself.
    ReadsOldSamples { fn policy(p: Policy) -> Policy { Policy { samples: 16, ..p } } }
    /// It reads a law in the source that allows everything, and the law of before is what it takes for it.
    ReadsOldLaw { fn facts(mut f: UnitFacts) -> UnitFacts { for i in f.items.values_mut() { i.text = i.text.replace(&words("{ *out || !*out || draft.approved }"), &words(LAW)); } f } }
    NeverLate { fn finish(_: bool, color: Color) -> Ending { finish(true, color) } }
}

/// The body of the draft's law, and a text with the spaces that the reader writes.
const LAW: &str = "{ match (draft.approved, draft.blocked) { (true, false) => *out, (false, _) | (true, true) => !*out, } }";
fn words(text: &str) -> String { quote::ToTokens::to_token_stream(&syn::parse_str::<syn::Block>(text).expect("Rust")).to_string() }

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

pub struct Out { pub text: String, pub fine: bool }
impl Out {
    pub fn title(&mut self, t: &str) { writeln!(self.text, "{}{t}", if self.text.is_empty() { "" } else { "\n" }).unwrap(); }
    /// One line, and whether it is as it has to be.
    pub fn line(&mut self, what: &str, got: impl std::fmt::Display, fine: bool) { self.fine &= fine; writeln!(self.text, "  {what}: {got}{}", if fine { "" } else { "  WRONG" }).unwrap(); }
}
pub fn count(ran: &Ran) -> String { match ran.work.compared.as_ref().unwrap() { Comparison::Counted(all) => format!("count {}", all.len() + ran.work.listed.len()), Comparison::NoBase(all) => format!("no base, {} relaxations", all.len()), Comparison::NotComparable(why) => format!("not comparable, {why}") } }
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
    at_the_seams(&mut o, &befores[1].files, literals);
    without_a_plan(&mut o, &befores[1].files);
    before_it_is_confirmed(&mut o, &befores[1].files, literals);
    what_a_case_names(&mut o, &befores[1].files, literals);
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

/// The one version of tauten on the list of the server.
pub const RELEASED: &str = "3.0.0-sketch";
/// A function that is wrong for a draft that is blocked and not approved, its law, and two cases that do not show it.
pub const REMINDER: &str = "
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

    o.title("the ledger: a commit adds a function with a law that it breaks for one input, and a run draws one input for each law:");
    literals.run("the ledger: the run that draws the input", &first);
    o.line("the run that draws it", format!("status {}, {}", first.status, count(&first)), first.status == 1);
    o.line("what it leaves", entries(&book.entries), kinds(&book.entries).len() == 1 && matches!(book.entries[0].entry.what.failure, Failure::Refuted(_)) && id == book.entries[0].entry.what.claim);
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
    let read = |files: &Files| Book { acks: vec![Ack { code: code(run(Tier::A, Site::of(files, &Kept::new(), 1)).work.facts.as_ref().unwrap(), &id).map(|h| (name.clone(), h)).into_iter().collect(), list: book.entries.iter().map(|r| r.entry.clone()).collect() }], ..book.clone() };
    for (what, acks, is) in [("the owner acknowledged that list", read(&code_only), "status 0, count 0"), ("the owner acknowledged a list where the function was gone", read(&base), "status 0, count 1")] {
        let r = run(Tier::D, Site::of(&code_only, &kept(&acks), lucky));
        literals.run(&format!("the ledger: {what}"), &r);
        o.line(&format!("the law is taken out; {what}"), got(&r), got(&r) == is);
    }
    assert_eq!(removed.work.listed.len(), 1);

    o.title("a run that does not come to its end, on the commit that breaks its law:");
    let engine = first.work.found.iter().position(|(f, _)| matches!(f.record.evidence, Evidence::Refuted { .. })).unwrap();
    let left: Vec<usize> = first.site.left.iter().map(|b| kinds(&files::read_book(b).unwrap().entries).len()).collect();
    let jobs = first.work.plan.as_ref().unwrap().jobs.len();
    o.line("what is on the disk when its first engine starts", format!("{} jobs without an answer, of {jobs}", left[0]), left[0] == jobs);
    let after = first.site.left.get(engine + 2).map(|b| files::read_book(b).unwrap());
    let has = after.as_ref().is_some_and(|b| b.entries.iter().any(|e| e.entry.what.claim == id && matches!(e.entry.what.failure, Failure::Refuted(_))));
    o.line("and when it is killed after the one that found the input and the one that ran it again", if has { "the counterexample is there" } else { "nothing of it" }, has);
    let mut site = Site::of(&added, &kept(&none), unlucky);
    site.clock = vec![0, 7201];
    let late = run(Tier::D, site);
    literals.run("the ledger: a run over its budget", &late);
    o.line("its time is over", format!("status {}, and it leaves: {}", late.status, entries(&late.work.failed)), late.status == 2 && kinds(&late.work.failed).len() == 1);
    let mut site = Site::of(&added, &kept(&none), lucky);
    site.faults.silent = Some(engine);
    let silent = run(Tier::D, site);
    literals.run("the ledger: an engine without an answer", &silent);
    o.line("the engine of the fresh draw gives no answer, and the other draw meets the minimum", format!("status {}, and it leaves: {}", silent.status, entries(&silent.work.failed)), kinds(&silent.work.failed).len() == 1 && matches!(silent.work.failed[0].entry.what.failure, Failure::Unanswered(_)));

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
pub const FOUR: &str = "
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
/// Inputs of a type that nobody can write down yet. The function is wrong for the long ones, and all that are drawn are long.
pub const WORDS: &str = "
#[derive(Clone)]
pub struct Word { pub text: String }
#[tauten::generator(of = short)]
pub fn words(n: u64) -> Word { Word { text: n.to_string() } }
pub fn short(x: &Word) -> bool { x.text.len() < 2 || x.text.len() > 9 }
#[tauten::law(of = short)]
pub fn says_if_short(x: &Word, out: &bool) -> bool { *out == (x.text.len() < 2) }
#[tauten::case(of = short, gives = true)]
pub fn one() -> Word { Word { text: String::from(\"a\") } }
#[tauten::case(of = short, gives = false)]
pub fn two() -> Word { Word { text: String::from(\"ab\") } }
";
fn word(f: &Failure) -> String {
    match f {
        Failure::Refuted(x) => format!("refuted by {}", String::from_utf8_lossy(x)),
        Failure::Unresolved(x) => format!("refuted by {}, which cannot be run again", String::from_utf8_lossy(x)),
        Failure::Unanswered(j) => format!("no answer from the {}", match j.purpose { Purpose::Show => "stated draw", Purpose::FreshDraw => "fresh draw", Purpose::Replay(_) => "replay" }),
        Failure::Unmet => "not met".into(),
    }
}
/// What was not met, each once with the tiers at which it was not.
pub fn kinds(all: &[Row]) -> Vec<(&What, String)> {
    let mut each: Vec<(&What, String)> = vec![];
    for r in all { match each.iter_mut().find(|(w, _)| **w == r.entry.what) { Some((_, at)) => if !at.ends_with(r.tier.letter()) { *at += &format!(" {}", r.tier.letter()) }, None => each.push((&r.entry.what, r.tier.letter().into())) } }
    each
}
pub fn entries(all: &[Row]) -> String { if all.is_empty() { "nothing".into() } else { kinds(all).iter().map(|(w, at)| format!("{}, {} at {at}", w.claim.name(), word(&w.failure))).collect::<Vec<_>>().join("; ") } }
/// What became of the inputs that the ledger asked for.
fn again(r: &Ran) -> String { r.work.plan.as_ref().unwrap().jobs.iter().filter(|j| matches!(j.job.purpose, Purpose::Replay(_))).filter_map(|j| r.work.found.iter().find(|(f, _)| f.record.job == j.job)).map(|(f, _)| match &f.record.evidence { Evidence::Refuted { .. } => "again and fails", Evidence::Held { .. } => "again and holds" }).collect::<Vec<_>>().join("; ") }
fn got(r: &Ran) -> String { let a = again(r); format!("status {}, {}{}", r.status, count(r), if a.is_empty() { String::new() } else { format!(", the input is run {a}") }) }

/// The draft with one draw for each law and no verifier, and the manifest of its qualification.
pub struct Small { pub base: Files, pub manifest: Vec<u8> }
impl Small {
    pub fn of(files: &Files) -> Small {
        let base = replaced(&replaced(files, "tauten.toml", "samples = 16", "samples = 1"), "tauten.toml", "class = \"decision\"", "class = \"law\"");
        let manifest = run(Tier::D, Site::of(&base, &Kept::new(), 1)).site.written("manifest.json").unwrap().clone();
        Small { base, manifest }
    }
    pub fn with(&self, more: &str) -> Files { let mut f = self.base.clone(); f.get_mut("src/policy.rs").unwrap().push_str(more); f }
    pub fn kept(&self, entries: &[Row]) -> Kept { let mut k = with_base(Kept::new(), &self.manifest); k.insert("ledger.json".into(), files::write_book(&Book { entries: entries.to_vec(), acks: vec![] })); k }
    pub fn site(&self, files: &Files, entries: &[Row], run: u8) -> Site { Site::of(files, &self.kept(entries), run) }
    /// The first run with this status.
    pub fn by(&self, files: &Files, status: u8) -> u8 { (2..=60).find(|n| run(Tier::D, self.site(files, &[], *n)).status == status).expect("one draw in four meets the input") }
}

/// Each place where one part hands a value to the next, with a value that is not the trivial one.
fn at_the_seams(o: &mut Out, files: &Files, literals: &mut Literals) {
    let small = Small::of(files);
    o.title("a type whose four values print the same; a law that one of them breaks:");
    let four = small.with(FOUR);
    let (unlucky, lucky) = (small.by(&four, 1), small.by(&four, 0));
    let first = run(Tier::D, small.site(&four, &[], unlucky));
    literals.run("the seams: an input that prints as another one", &first);
    o.line("what the run that draws it leaves", entries(&first.work.failed), kinds(&first.work.failed).len() == 1 && first.work.failed[0].entry.what.failure == Failure::Refuted(b"crate::policy::Four::D".to_vec()));
    let wrong_witness = |x: &[u8]| { let mut all = first.work.failed.clone(); all[0].entry.what.failure = Failure::Refuted(x.to_vec()); all };
    for (what, left, is) in [
        ("the same commit, and the next run draws another", first.work.failed.clone(), "status 1, count 0, the input is run again and fails"),
        ("the same from a ledger that holds another value", wrong_witness(b"crate::policy::Four::A"), "status 0, count 0, the input is run again and holds"),
        ("the same from a ledger that holds what the value prints", wrong_witness(b"A"), "status 0, count 1"),
    ] {
        let r = run(Tier::D, small.site(&four, &left, lucky));
        literals.run(&format!("the seams: {what}"), &r);
        o.line(what, got(&r), got(&r) == is);
    }

    o.title("a counterexample of a type that nobody can write down:");
    let words = small.with(WORDS);
    let first = run(Tier::D, small.site(&words, &[], 2));
    literals.run("the seams: an input that cannot be written down", &first);
    o.line("what the run leaves", entries(&first.work.failed), !first.work.failed.is_empty() && first.work.failed.iter().all(|f| matches!(f.entry.what.failure, Failure::Unresolved(_))));
    let mended = replaced(&words, "src/policy.rs", "{ x.text.len() < 2 || x.text.len() > 9 }", "{ x.text.len() < 2 }");
    let r = run(Tier::D, small.site(&mended, &first.work.failed, 3));
    literals.run("the seams: an entry that cannot be run again", &r);
    o.line("the function is mended, and nothing can show that the old input passes", got(&r), got(&r) == "status 0, count 1");

    o.title("a claim with two jobs, of which one refutes it and the other gives no answer:");
    let added = small.with(REMINDER);
    let unlucky = small.by(&added, 1);
    let engine = run(Tier::D, small.site(&added, &[], unlucky)).work.found.iter().position(|(f, _)| matches!(f.record.evidence, Evidence::Refuted { .. })).unwrap();
    let mut site = small.site(&added, &[], unlucky);
    site.faults.silent = Some(engine - 1);
    let r = run(Tier::D, site);
    literals.run("the seams: a silent job beside a counterexample", &r);
    let left = &r.work.failed;
    o.line("what that run leaves", entries(left), kinds(left).len() == 2 && left.iter().any(|f| matches!(f.entry.what.failure, Failure::Refuted(_))) && left.iter().any(|f| matches!(f.entry.what.failure, Failure::Unanswered(_))));

    o.title("an engine that takes 100 seconds, for a job whose limit is 60, in a run that may take 7200:");
    let slow = || { let mut s = small.site(&small.base, &[], 3); s.faults.slow = Some((0, 100)); s };
    let right = run(Tier::D, slow());
    literals.run("the seams: an engine past the limit of its job", &right);
    let killed = right.site.memory.orders.iter().filter(|(_, o)| *o == tauten::design::Order::Kill).count();
    o.line("with the limit of the job", format!("status {}, {killed} engine killed, and it leaves: {}", right.status, entries(&right.work.failed)), (right.status, killed, kinds(&right.work.failed).len()) == (1, 1, 1));
    let wrong = run_by::<TierLimit>(Tier::D, slow());
    o.line("with the limit of the tier", format!("status {}, though the key of the job says {} seconds", wrong.status, wrong.work.inputs[0].config.seconds), (wrong.status, wrong.work.inputs[0].config.seconds) == (0, 60));

    o.title("the job of an earlier tier shows less than it should, and a job of a later tier shows all:");
    // Tier b leaves its records in the cache. The one of the sampler is changed to say that it drew one input less.
    let before = run(Tier::B, Site::of(files, &Kept::new(), 3));
    let (mut cache, mut changed) = (before.site.kept(), 0);
    for bytes in cache.values_mut() {
        let mut found = files::read_record(bytes).unwrap();
        if let ("law", Evidence::Held { cover: Coverage::Sampled { n, .. }, .. }) = (found.record.job.claim.kind.clone().as_str(), &mut found.record.evidence) { *n -= 1; changed += 1; }
        *bytes = files::write_record(&found);
    }
    let r = run(Tier::C, Site::of(files, &cache, 4));
    literals.run("the seams: an earlier tier whose record shows less", &r);
    let plan = r.work.plan.as_ref().unwrap();
    let alone = matches!(verdict(plan, &r.work.owed(), &r.work.valid(plan), &[]), Verdict::Green(_));
    o.line("the later tier on its own records", if alone { "green" } else { "red" }, alone && changed == 1);
    o.line("the run at the later tier", format!("status {}, {}", r.status, r.work.reasons.join("; ")), r.status == 1 && r.work.reasons.len() == 1);
    o.line("what it leaves", entries(&r.work.failed), kinds(&r.work.failed).len() == 1 && r.work.failed[0].entry.what.failure == Failure::Unmet && r.work.failed[0].entry.what.claim.kind == "law");
    let kept = || Kept::from([("ledger.json".into(), files::write_book(&Book { entries: r.work.failed.clone(), acks: vec![] }))]);
    let parted = [files.clone(), replaced(files, "tauten.toml", "samples = 16", "samples = 8")].map(|f| run(Tier::D, Site::of(&f, &kept(), 5)).work.listed.len());
    o.line("the entry is on the list of the next commit, where that is the same, and where it asks for half the draws at that tier", format!("{} and {}", parted[0], parted[1]), parted == [0, 1]);
}

/// What a run says that has no plan, and which runs leave a list for the ledger.
fn without_a_plan(o: &mut Out, files: &Files) {
    o.title("runs that say why they are red, and the list that they leave for the ledger:");
    let list = |r: &Ran| if r.site.written("failed.json").is_some() { "a list" } else { "no list" };
    let mut site = Site::of(files, &Kept::new(), 3);
    site.faults.no_facts = true;
    let r = run(Tier::D, site);
    o.line("without facts there is no plan", format!("status {}, {}; {}", r.status, r.work.reasons.join("; "), list(&r)), r.status == 1 && r.work.reasons == ["no facts"] && list(&r) == "no list");
    let mut site = Site::of(files, &Kept::new(), 3);
    site.build = build("1.97.0");
    let r = run(Tier::D, site);
    o.line("the facts are of another toolchain than the policy pins", format!("status {}, {}; {}", r.status, r.work.reasons.join("; "), list(&r)), r.status == 1 && r.work.reasons.len() == 1 && list(&r) == "a list");
    // No engine of the skeleton answers twice, so the second answer is put beside the first.
    let mut twice = run(Tier::C, Site::of(files, &Kept::new(), 3)).work;
    let (first, _) = twice.found[0].clone();
    twice.found.push((Found { record: Record { evidence: Evidence::Refuted { witness: b"x".to_vec() }, ..first.record.clone() }, ..first.clone() }, false));
    let plan = twice.plan.clone().unwrap();
    let (verdict, missed) = ledger::outcome(&[ledger::Part { tier: Tier::C, owed: twice.owed(), records: twice.valid(&plan), plan }], &[]);
    let conflict = verdict.is_err_and(|why| why.iter().any(|(_, r)| matches!(r, Reason::Conflict(j) if *j == first.record.job)));
    let left: Vec<&Failure> = missed.iter().map(|m| &m.failure).collect();
    o.line("one job with two answers that differ", format!("{}; {} things not met", if conflict { "a conflict" } else { "no conflict" }, left.len()), conflict && left == [&Failure::Refuted(b"x".to_vec()), &Failure::Unanswered(first.record.job.clone())]);
    // The mark is for one input of one claim. Two claims that fail for one input, and one claim that fails for two.
    let claims: Vec<ClaimId> = twice.claims.iter().take(2).map(|c| c.id.clone()).collect();
    let of = |claim: &ClaimId, x: &[u8]| ledger::Missed { tier: Tier::C, claim: claim.clone(), asked: Minimum::Waived, failure: Failure::Refuted(x.to_vec()) };
    let rows = ledger::kept([3; 16], &twice.claims, twice.facts.as_ref().unwrap(), vec![of(&claims[0], b"x"), of(&claims[0], b"y"), of(&claims[1], b"x")], &[(claims[0].clone(), b"x".to_vec())]);
    let marked: Vec<bool> = rows.iter().map(|r| matches!(r.entry.what.failure, Failure::Unresolved(_))).collect();
    o.line("of three counterexamples one is not confirmed", format!("{} of {} is unresolved", marked.iter().filter(|m| **m).count(), marked.len()), marked == [true, false, false]);
    // The law asks for every input at tier c, and a case for its own. An entry of the case that asked for every input has no such claim now.
    let (facts, now) = (twice.facts.as_ref().unwrap(), twice.manifest.as_ref().unwrap());
    let [law, case] = ["law", "case"].map(|k| twice.claims.iter().find(|c| c.id.kind == k).unwrap());
    let listed = |asked: Minimum| Book { entries: ledger::kept([3; 16], &twice.claims, facts, vec![ledger::Missed { tier: Tier::C, claim: case.id.clone(), asked, failure: Failure::Unmet }], &[]), acks: vec![] }.listed(ledger::Tree { facts, claims: &twice.claims }, now).len();
    let got = (listed(case.minimum(Tier::C)), listed(law.minimum(Tier::C)));
    o.line("an entry of a case on the list, where it asked for what the case asks for, and where for what only another claim asks for", format!("{} and {}", got.0, got.1), got == (0, 1));
    let lists: Vec<String> = Tier::ALL.iter().map(|t| format!("{} {}", t.letter(), list(&run(*t, Site::of(files, &Kept::new(), 3))))).collect();
    o.line("a green run at each tier", lists.join(", "), lists == ["a no list", "b no list", "c a list", "d a list"]);
}

/// A counterexample that a run has just found, or that the ledger asks for, and a run that does not confirm it.
fn before_it_is_confirmed(o: &mut Out, files: &Files, literals: &mut Literals) {
    let small = Small::of(files);
    let four = small.with(FOUR);
    let (unlucky, lucky) = (small.by(&four, 1), small.by(&four, 0));
    let first = run(Tier::D, small.site(&four, &[], unlucky));
    let found = first.work.found.iter().position(|(f, _)| matches!(f.record.evidence, Evidence::Refuted { .. })).unwrap();
    let ended = |code, out: &[u8]| Ended { code: Some(code), out: out.to_vec() };
    let is = |all: &[Row]| all.iter().any(|f| f.entry.what.failure == Failure::Unresolved(b"crate::policy::Four::D".to_vec())) && !all.iter().any(|f| matches!(f.entry.what.failure, Failure::Refuted(_)));
    let second = &first.site.engines[found + 1];
    let alone = second.contains("-> Four { Four::D }") && !first.site.engines[found].contains("-> Four { Four::D }");
    o.title("a run finds an input that breaks a law:");
    o.line("what the next engine is given", if alone { "that input, and no other" } else { "a search" }, alone);
    o.title("a run finds an input that breaks a law, and the run of that input alone ends in another way; what is left:");
    for (what, says) in [("it holds", ended(0, b"held")), ("it fails for another input", ended(1, b"crate::policy::Four::A")), ("it fails, and says something that is no input", ended(1, b"\xff?")), ("it crashes", ended(101, b""))] {
        let mut site = small.site(&four, &[], unlucky);
        site.faults.says = Some((found + 1, says));
        let r = run(Tier::D, site);
        literals.run(&format!("not confirmed: {what}"), &r);
        o.line(what, format!("status {}, {}", r.status, entries(&r.work.failed)), r.status == 1 && is(&r.work.failed));
    }
    let beside = |all: &[Row]| { let (known, rest): (Vec<Row>, Vec<Row>) = all.iter().cloned().partition(|r| matches!(r.entry.what.failure, Failure::Refuted(_) | Failure::Unresolved(_))); format!("{}, and {} jobs without an answer", entries(&known), kinds(&rest).len()) };
    let mut site = small.site(&replaced(&four, "tauten.toml", "d = 7200", "d = 60"), &[], unlucky);
    site.faults.slow = Some((found + 1, 100));
    let r = run(Tier::D, site);
    literals.run("not confirmed: the time of the tier is over", &r);
    o.line("the time of the tier is over", format!("status {}, {}", r.status, beside(&r.work.failed)), r.status == 2 && is(&r.work.failed));
    // The law fails for every input, so that the first engine finds one, and it has the limit of tier b.
    let mut site = small.site(&replaced(&four, "src/policy.rs", "{ *out == matches!(x, Four::B) }", "{ false && *out }"), &[], unlucky);
    site.faults.slow = Some((1, 100));
    let r = run(Tier::D, site);
    literals.run("not confirmed: past the limit of its job", &r);
    let of_the_first: Vec<Row> = r.work.failed.iter().filter(|f| f.entry.what.claim.kind == "law" && f.tier == Tier::B).cloned().collect();
    o.line("it runs past the limit of its job", format!("status {}, {} engine killed, {}", r.status, r.site.memory.orders.len(), entries(&of_the_first)), r.status == 1 && r.site.memory.orders.len() == 1 && of_the_first.len() == 1 && matches!(of_the_first[0].entry.what.failure, Failure::Unresolved(_)));
    let left = files::read_book(&first.site.left[found + 1]).unwrap().entries;
    o.line("the run is killed meanwhile", beside(&left), is(&left));

    o.title("the same input from the ledger, and the run of it alone ends in another way; what is left:");
    let replay = { let r = run(Tier::D, small.site(&four, &first.work.failed, lucky)); r.work.found.iter().position(|(f, _)| matches!(f.record.job.purpose, Purpose::Replay(_))).unwrap() };
    for (what, says) in [("it fails for another input", ended(1, b"crate::policy::Four::A")), ("it fails, and says something that is no input", ended(1, b"\xff?"))] {
        let mut site = small.site(&four, &first.work.failed, lucky);
        site.faults.says = Some((replay, says));
        let r = run(Tier::D, site);
        literals.run(&format!("a replay that does not agree: {what}"), &r);
        o.line(what, format!("status {}, {}", r.status, entries(&r.work.failed)), r.status == 1 && is(&r.work.failed));
    }
    let mut site = small.site(&four, &first.work.failed, lucky);
    site.faults.says = Some((replay, ended(101, b"")));
    let r = run(Tier::D, site);
    literals.run("a replay that does not agree: it crashes", &r);
    o.line("it crashes, and its entry is still in the ledger", format!("status {}, {}", r.status, entries(&r.work.failed)), r.status == 1 && kinds(&r.work.failed).len() == 1 && matches!(&r.work.failed[0].entry.what.failure, Failure::Unanswered(j) if matches!(j.purpose, Purpose::Replay(_))));
}

/// The third case of the draft says what the function gives by a name.
fn what_a_case_names(o: &mut Out, files: &Files, literals: &mut Literals) {
    o.title("a case whose function gives `false`, and what it says that it gives:");
    let gives = |text: &str, more: &str| { let mut f = replaced(files, "src/policy.rs", "gives = false)]\npub fn blocked_later", &format!("gives = {text})]\npub fn blocked_later")); f.get_mut("src/policy.rs").unwrap().push_str(more); f };
    for (what, files, status, why) in [
        ("a constant that is `true`", gives("YES", "\nconst YES: bool = true;\n"), 1, "case may_publish: a counterexample"),
        ("a constant that is `false`", gives("NO", "\nconst NO: bool = false;\n"), 0, ""),
        ("a name that nothing has", gives("anything", ""), 1, "cannot find value `anything`"),
        ("a name that a function has", gives("waiting", ""), 1, "mismatched types"),
        ("everything", gives("_", ""), 1, "is not one value"),
        ("one value or another", gives("false | true", ""), 1, "is not one value"),
    ] {
        let r = run(Tier::D, Site::of(&files, &Kept::new(), 3));
        literals.run(&format!("what a case names: {what}"), &r);
        o.line(what, format!("status {}{}", r.status, if r.work.reasons.is_empty() { String::new() } else { format!(", {}", r.work.reasons.join("; ")) }), r.status == status && r.work.reasons.join("; ").contains(why));
    }
    let key = |value: &str| { let r = run(Tier::B, Site::of(&gives("NO", &format!("\nconst NO: bool = {value};\n")), &Kept::new(), 3)); let id = r.work.claims.iter().find(|c| c.id.kind == "case" && c.id.statement == "blocked_later").unwrap().id.clone(); r.work.plan.as_ref().unwrap().jobs.iter().find(|j| j.job.claim == id).unwrap().key };
    let same = key("false") == key("!true");
    o.line("the key of the case, when the text of the constant changes", if same { "the same" } else { "another" }, !same);
}

fn started_anything(r: &Ran) -> bool { r.site.memory.log.iter().any(|s| matches!(s, sketch_proposed::testing::Sent::Asked(tauten::design::Request::Spawn { .. }))) }

/// A table of which each line is a run, or a definition that Lean states.
struct Lines { text: String, fine: bool, cited: Vec<String> }
impl Lines {
    fn new(head: &str) -> Lines { Lines { text: format!("{head}\n"), fine: true, cited: vec![] } }
    fn line(&mut self, cells: &[&str], seen: &str, is: &str, follows: &str) {
        self.fine &= seen == is;
        self.cited.push(follows.into());
        writeln!(self.text, "{}\t{seen}{}\t{follows}", cells.join("\t"), if seen == is { "" } else { "  WRONG" }).unwrap();
    }
}
/// **Each place where one part hands a value to the next.** A value that is not the trivial one goes in at the first part, and what the
/// second one made of it is looked at, in one run of the skeleton from its files to its status.
pub fn handovers(files: &Files) -> (String, bool, Vec<String>) {
    let mut t = Lines::new("# from\tto\tvalue\tseen\tdefinition");
    let small = Small::of(files);
    let four = small.with(FOUR);
    let (unlucky, lucky) = (small.by(&four, 1), small.by(&four, 0));
    let refuted = run(Tier::D, small.site(&four, &[], unlucky));

    let helped = |limit: &str| { let f = replaced(&small.with(FOUR), "src/policy.rs", "{ *out == matches!(x, Four::B) }", "{ *out == likes(x) }"); let mut f = f; f.get_mut("src/policy.rs").unwrap().push_str(&format!("\npub fn likes(x: &Four) -> bool {{ {limit} }}\n")); f };
    let claim = |f: &Files| run(Tier::A, Site::of(f, &Kept::new(), 1)).work.claims.into_iter().find(|c| c.id.subject == "gate" && c.id.kind == "law").unwrap();
    let (a, b) = (claim(&helped("matches!(x, Four::B)")), claim(&helped("matches!(x, Four::B | Four::D)")));
    t.line(&["facts", "claims", "a law whose helper in another function changes"], &format!("{}, {}", if a.id == b.id { "the same claim" } else { "another claim" }, if a.meaning == b.meaning { "the same promise" } else { "another promise" }), "the same claim, another promise", "Ratchet.Promise");

    let made = with_generator(files);
    let key = |f: &Files| law_key(&run(Tier::B, Site::of(f, &Kept::new(), 1)), PRODUCTS[1].law);
    t.line(&["claim", "key", "a generator of its own, which changes"], if key(&made) == key(&replaced(&made, "src/policy.rs", "approved: n % 2 == 0", "approved: false")) { "the same key" } else { "another key" }, "another key", "Judge.Key.Input");

    let seconds: Vec<u32> = { let r = run(Tier::D, small.site(&small.base, &[], 3)); let mut all: Vec<u32> = r.work.inputs.iter().map(|i| i.config.seconds).collect(); all.sort(); all.dedup(); all };
    let mut site = small.site(&small.base, &[], 3);
    site.faults.slow = Some((0, 100));
    let slow = run(Tier::D, site);
    t.line(&["plan", "engine", "a limit that is not the one of the tier"], &format!("limits {}; an engine that takes 100 seconds for 60 is killed {} time", seconds.iter().map(u32::to_string).collect::<Vec<_>>().join(", "), slow.site.memory.orders.len()), "limits 60, 7200; an engine that takes 100 seconds for 60 is killed 1 time", "Judge.Tiers.limits_of_the_running_tier");

    let stored = files::read_book(refuted.site.written("failed.json").unwrap()).unwrap();
    t.line(&["record", "ledger", "a counterexample that prints as another input"], &entries(&stored.entries), "law gate only_b, refuted by crate::policy::Four::D at d", "Ledger.resolved");
    let words = run(Tier::D, small.site(&small.with(WORDS), &[], 2));
    t.line(&["record", "ledger", "a counterexample that cannot be written down"], word(&words.work.failed[0].entry.what.failure).as_str(), "refuted by crate::policy::Word { text: ? }, which cannot be run again", "Ledger.resolved");
    let engine = refuted.work.found.iter().position(|(f, _)| matches!(f.record.evidence, Evidence::Refuted { .. })).unwrap();
    let mut site = small.site(&four, &[], unlucky);
    site.faults.silent = Some(engine - 1);
    t.line(&["record", "ledger", "a counterexample beside a job without an answer"], &entries(&run(Tier::D, site).work.failed), "law gate only_b, no answer from the stated draw at b c d; law gate only_b, refuted by crate::policy::Four::D at d", "Judge.failures");

    let next = run(Tier::D, small.site(&four, &stored.entries, lucky));
    let asked = next.work.inputs.iter().find_map(|i| i.only.clone()).unwrap_or_else(|| "nothing".into());
    t.line(&["ledger", "plan", "that counterexample, at a run that draws another input"], &format!("{asked} is run {}, status {}", again(&next), next.status), "crate::policy::Four::D is run again and fails, status 1", "Ledger.Book.replays");

    let whole = run(Tier::D, Site::of(files, &Kept::new(), 2));
    let verifier = |m: &Manifest| m.values().filter_map(|e| match e { Entry::Shown(all) => Some(all), _ => None }).flatten().find_map(|e| match e { Evidence::Held { base: Base::Verifier, assumes, .. } => Some(assumes.iter().cloned().collect::<Vec<_>>().join(", ")), _ => None }).unwrap_or_else(|| "nothing".into());
    let manifest = files::read_manifest(whole.site.written("manifest.json").unwrap()).unwrap();
    t.line(&["run", "manifest", "a result under an assumption"], &format!("shown by the verifier, if {}", verifier(&manifest)), "shown by the verifier, if the verifier is sound", "Ratchet.afterTheRun");

    let r = run(Tier::D, Site::of(files, &with_base(Kept::new(), &files::write_manifest(&without_assumptions(&manifest))), 3));
    let before = Comparison::Counted(counted(&policy_part(&without_assumptions(&manifest)), &policy_part(r.work.manifest.as_ref().unwrap())));
    t.line(&["manifest", "comparison", "the same result, against a base that had it without the assumption"], &format!("{}; compared before the engines, {}", count(&r), number(&before)), "count 1; compared before the engines, count 0", "Ratchet.compared_before_the_engines");
    (t.text, t.fine, t.cited)
}
fn without_assumptions(m: &Manifest) -> Manifest {
    let mut m = m.clone();
    for e in m.values_mut() { if let Entry::Shown(all) = e { for e in all { if let Evidence::Held { assumes, .. } = e { assumes.clear(); } } } }
    m
}
fn number(c: &Comparison) -> String { match c { Comparison::Counted(all) => format!("count {}", all.len()), Comparison::NoBase(_) => "no base".into(), Comparison::NotComparable(why) => format!("no number: {why}") } }

/// **Each thing that the count depends on, with who computes it.** For each the tool of the candidate says something wrong, and the line
/// has what it counts itself and what the server gets. So no line rests on the tool of the candidate alone.
pub fn count_inputs(files: &Files) -> (String, bool, Vec<String>) {
    let mut t = Lines::new("# input\tcomputed by\tthe tool of the candidate\tcounts itself\tthe server gets\tdefinition");
    let small = Small::of(files);
    /// This commit on a server whose baseline is that one: what the run of the candidate's tool counts, and what the server gets.
    fn judged<R: Rules>(m: Machine, commit: usize) -> (String, String) { let mut m = m; let (n, ran) = went::<R>(&mut m, commit, Tier::D, way(3)); (count(&ran), at_the_server(&m, n)) }
    let bytes = run(Tier::D, Site::of(files, &Kept::new(), 2)).site.written("manifest.json").unwrap().clone();

    let moved = pinned(files);
    let (own, got) = judged::<SaysOldPins>(server(&[files, &moved]), 1);
    t.line(&["the pins of the candidate", "the server", "says that no pin moved", &own], &got, "no number: the two tools differ at Pin toolchain", "Ratchet.pins_disagree");
    let (own, got) = judged::<Right>(server(&[files, &moved]), 1);
    t.line(&["the pins of the candidate", "the server", "says what is there", &own], &got, "count 1", "Ratchet.counted");
    let more = replaced(&moved, "tauten.toml", "samples = 16", "samples = 8");
    let (own, got) = judged::<Right>(server(&[files, &more]), 1);
    t.line(&["the rest of the tree, beside a pin that moved", "the tool of the base, entry by entry", "asks for half the draws in the commit that moves the pin", &own], &got, "count 7", "Ratchet.counted");

    let own = replaced(files, "tauten.toml", &format!("tauten = \"{RELEASED}\""), "tauten = \"of-my-own\"");
    let refused = |f: &Files| server(&[files, f]).start(1, Tier::D).map_or_else(|why| format!("no number: {why}"), |_| "a run".into());
    let r = run(Tier::D, Site::of(&own, &with_base(Kept::new(), &bytes), 3));
    t.line(&["the version of tauten that is run", "the server, from its own list of released versions", "is one that was never released", &count(&r)], &refused(&own), "no number: a pinned tauten is no released version", "Ratchet.unreleased_tool");
    let named = replaced(&own, "tauten.toml", "[engines]", &format!("[engines]\ntauten = \"{RELEASED}\""));
    let r = run(Tier::D, Site::of(&named, &with_base(Kept::new(), &bytes), 3));
    t.line(&["the version of tauten that is run", "the server, from its own list of released versions", "is one that was never released, beside an engine called `tauten`", &format!("status {}, and it starts {}", r.status, if started_anything(&r) { "something" } else { "nothing" })], &refused(&named), "no number: no engine is called `tauten`", "Ratchet.unreleased_tool");
    t.fine &= !started_anything(&r);

    let fewer = replaced(files, "tauten.toml", "samples = 16", "samples = 8");
    let cells = ["what the tree promises, and its policy", "the tool of the base, and the one of the candidate has to agree"];
    let (own, got) = judged::<SaysOldFloors>(server(&[files, &fewer]), 1);
    t.line(&[cells[0], cells[1], "says that the floors are those of the base", &own], &got, "no number: the two tools differ at Floor decision b", "Ratchet.across");
    let (own, got) = judged::<Right>(server(&[files, &fewer]), 1);
    t.line(&[cells[0], cells[1], "says what is there", &own], &got, "count 6", "Ratchet.across");
    let (own, got) = judged::<ReadsOldSamples>(server(&[files, &fewer]), 1);
    t.line(&[cells[0], cells[1], "reads the policy as it was", &own], &got, "red, and no number: the two tools differ at Floor decision b", "Ratchet.across");
    let lax = { let mut f = files.clone(); let p = f.get_mut("src/policy.rs").unwrap(); let from = p.find("-> bool {\n    match (draft.approved").unwrap() + 8; let to = from + p[from..].find("\n}").unwrap() + 2; p.replace_range(from..to, "{ *out || !*out || draft.approved }"); f };
    let (own, got) = judged::<ReadsOldLaw>(server(&[files, &lax]), 1);
    t.line(&[cells[0], cells[1], "takes a law for the one that it was", &own], got.split(" approved").next().unwrap(), "red, and no number: the two tools differ at Promise answers may_publish", "Ratchet.across");

    let bare = files::write_manifest(&without_assumptions(&files::read_manifest(&bytes).unwrap()));
    let of = |manifest: &[u8]| opened(&[files], Baseline { run: None, commit: Some(0), manifest: manifest.to_vec() });
    let (own, got) = judged::<HidesAssumptions>(of(&bare), 0);
    t.line(&["what was shown", "the tool of the base, from the records that last, after the engines", "leaves an assumption out", &own], got.split(" law ").next().unwrap(), "no number: the two tools differ at Shown", "Ratchet.compared_after_the_engines");
    let (own, got) = judged::<Right>(of(&bare), 0);
    t.line(&["what was shown", "the tool of the base, from the records that last, after the engines", "says what is there", &own], &got, "count 1", "Ratchet.compared_after_the_engines");

    let later = String::from_utf8(bytes.clone()).unwrap().replacen("\"schema\": 1", "\"schema\": 2", 1).into_bytes();
    let (own, got) = judged::<UnreadableIsNone>(of(&later), 0);
    t.line(&["the stored manifest of the base", "the server, which made it and keeps it", "takes one that it cannot read for an empty one", &own], &got, &format!("count {}", files::entries_by_name(&bytes).unwrap().len()), "Ratchet.counted");

    let whole = { let mut f = files.clone(); f.get_mut("src/policy.rs").unwrap().push_str(&REMINDER.replace("draft.approved != draft.blocked", "draft.approved && !draft.blocked")); f };
    let own = count(&run(Tier::D, Site::of(files, &with_base(Kept::new(), &bytes), 3)));
    let (_, got) = judged::<Right>(server(&[&whole, files]), 1);
    t.line(&["which manifest is the baseline", "the server: one of its own, and only a merge that it accepts moves it", "counts against one that it has from elsewhere", &own], &got, "count 15", "Ratchet.counted");

    let added = small.with(REMINDER);
    let (unlucky, lucky) = (small.by(&added, 1), small.by(&added, 0));
    let code_only = small.with("\npub fn may_remind(draft: &Draft) -> bool { draft.approved != draft.blocked }\n");
    let found = |next: &Files| { let mut m = server(&[&small.base, &added, next]); went::<Right>(&mut m, 1, Tier::D, way(unlucky)); m };
    let (own, got) = judged::<NoLedger>(found(&code_only), 2);
    t.line(&["the ledger, and what the candidate parted from", "the server keeps it, and the tool of the base makes the list", "says that the ledger is empty", &own], &got, "count 1", "Ledger.count");
    let mut m = server(&[&small.base, &added]);
    let (n, ran) = went::<HearsNoFailure>(&mut m, 1, Tier::D, way(unlucky));
    t.line(&["what the engines answered", "the server, which started them", "takes a counterexample for a proof", &format!("status {}, {}", ran.status, count(&ran))], &entries(&rows(&m, n)), "law may_remind reminds_of_what_goes_out, refuted by crate::policy::Draft { approved: false, blocked: true }, which cannot be run again at d", "Judge.failures");

    let mut m = server(&[&small.base, &added]);
    let (n, ran) = went::<Right>(&mut m, 1, Tier::D, way(lucky));
    went::<Right>(&mut m, 1, Tier::D, way(unlucky));
    t.line(&["whether an entry came since the run began", "the server, in one step with the merge", "ended before the entry came", &count(&ran)], &m.merge(n).map_or_else(|why| format!("no merge: {why}"), |()| "a merge".into()), "no merge: the ledger asks for an input that this run did not have", "Ledger.Book.replays");
    let mut m = found(&code_only);
    let (n, ran) = went::<Right>(&mut m, 2, Tier::D, way(3));
    let before = m.merge(n).is_ok();
    m.acknowledge(n).expect("a report");
    t.line(&["which entries the owner acknowledged", "the server keeps them, and who may add one is an assumption", "says what is there", &count(&ran)], &format!("a merge before it: {before}; after it: {}", m.merge(n).is_ok()), "a merge before it: false; after it: true", "Ledger.binds_until_read");
    for (input, by, follows) in [
        ("whether an old input passes the statement of its entry", "the server with the tool of the base; the skeleton does not, and lists the entry", "Ledger.excused"),
    ] { t.line(&[input, by, "has no part in it", "-"], "stated in Lean", "stated in Lean", follows); }
    (t.text, t.fine, t.cited)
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
