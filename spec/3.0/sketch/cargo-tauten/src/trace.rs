//! The seam trace. One claim of this tool and one of the walkthrough's product, each followed through facts, obligation,
//! plan, key, record, verdict, manifest and comparison, at every tier and in every mode. Every cell is what a run of the
//! skeleton had, and names the definitions that it uses.
//!
//!   sketch-trace DIR   writes `trace.tsv`, `controls.txt` and `Trace.lean` there; `spec/3.0/trace/check.sh` compares
mod cited;
mod controls;
mod believes;
mod literals;

use controls::replaced;
use sketch_cargo_tauten::{claims::Claim, files, kernel::*, ledger::Failure, manifest::{self, *}, policy::Tier, site::*};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use tauten::design::verdict::{Base, Coverage, Evidence, Minimum, Purpose};
use tauten::design::{explore::{Rest, follow}, *};

pub type Kept = BTreeMap<String, Vec<u8>>;
/// A run from its first argument to its status, with all that it knew at the end.
pub struct Ran { pub status: u8, pub site: Site, pub work: Work }

/// Nothing: the trace reads the state, and not the history.
#[derive(Debug, PartialEq, Eq, Hash, Data)]
struct Nothing;
impl<K: Kernel> History<K> for Nothing {
    fn begin() -> Self { Nothing }
    fn told(self, _: &Input<K::Command, K::Event>, _: &Action<K::Pass>) -> Self { self }
}
pub fn verb(tier: Tier) -> &'static str { ["build", "test", "merge", "qualify"][tier as usize] }
pub fn run_by<R: Rules>(tier: Tier, mut site: Site) -> Ran {
    let inv = Invocation { args: vec!["tauten".into(), verb(tier).into()], vars: [(SERVER, "1".into())].into() };
    let mut work = None;
    let status = match follow::<CargoTauten<R>, _, Nothing>(&inv, &mut site, |c, _| work = Some(c.state.work.clone())) {
        Ok(status) => status.number(),
        Err(Rest::Broken) => 70,
        Err(other) => panic!("{other:?}"),
    };
    Ran { status, site, work: *work.expect("a run has a state") }
}
pub fn run(tier: Tier, site: Site) -> Ran { run_by::<Right>(tier, site) }

/// A product of the trace: its files, its traced claim, and a commit that changes the law with the function and leaves
/// one case as it was.
pub struct Product { pub name: &'static str, pub member: &'static str, pub subject: &'static str, pub law: &'static str, pub stale: fn(&Files) -> Files }
pub const PRODUCTS: [Product; 2] = [
    Product { name: "tool", member: "cargo-tauten", subject: "finish", law: "law finish only_a_run_in_time_has_a_verdict", stale: |f| {
        let f = replaced(f, "src/ending.rs", "else { Ending::OverBudget } }", "else { Ending::Verdict(Color::Red) } }");
        replaced(&f, "src/ending.rs", "(false, Ending::OverBudget) => true", "(false, Ending::Verdict(Color::Red)) => true")
    } },
    Product { name: "draft", member: "draft", subject: "may_publish", law: "law may_publish goes_out_when_approved_and_not_blocked", stale: |f| {
        let f = replaced(f, "src/policy.rs", "{ draft.approved && !draft.blocked }", "{ draft.approved }");
        replaced(&f, "src/policy.rs", "(true, false) => *out,\n        (false, _) | (true, true) => !*out,", "(true, _) => *out,\n        (false, _) => !*out,")
    } },
];
pub fn pinned(files: &Files) -> Files { replaced(files, "tauten.toml", "toolchain = \"1.98.0\"", "toolchain = \"1.98.1\"") }

/// The commit before: qualified, and its records in the cache of the working copy.
pub struct Before { pub files: Files, pub kept: Kept, pub manifest: Vec<u8>, pub qualified: Ran }
pub fn before(product: &Product) -> Before {
    let files = files_of(product.member);
    let merged = run(Tier::C, Site::of(&files, &Kept::new(), 1));
    let qualified = run(Tier::D, Site::of(&files, &Kept::new(), 2));
    assert_eq!((merged.status, qualified.status), (0, 0), "{}", qualified.site.memory.out);
    Before { files, kept: merged.site.kept(), manifest: qualified.site.written("manifest.json").unwrap().clone(), qualified }
}
pub fn with_base(mut kept: Kept, manifest: &[u8]) -> Kept { kept.insert("base.json".into(), manifest.to_vec()); kept }

const MODES: [(&str, &str); 5] = [
    ("clean", "a clean checkout of the qualified commit, and its manifest as the base"),
    ("again", "the same tree after a run at tier c, whose records are in the cache"),
    ("stale", "a commit that changes the law with the function and leaves a case as it was"),
    ("no-base", "a clean checkout, and no base"),
    ("pin", "a commit that changes the pin of the toolchain and nothing else, with the records of the commit before"),
];
fn site(product: &Product, before: &Before, mode: &str) -> Site {
    let base = |kept| with_base(kept, &before.manifest);
    let (files, kept) = match mode {
        "clean" => (before.files.clone(), base(Kept::new())),
        "again" => (before.files.clone(), base(before.kept.clone())),
        "stale" => ((product.stale)(&before.files), base(before.kept.clone())),
        "no-base" => (before.files.clone(), Kept::new()),
        "pin" => (pinned(&before.files), base(before.kept.clone())),
        _ => unreachable!(),
    };
    Site::of(&files, &kept, 3)
}

/// Each step, with the item of the sketch that makes it and the definition that it has to follow.
const STEPS: [(&str, &str, &str); 9] = [
    ("facts", "sketch/facts/src/lib.rs#read", "Judge.Key.Cone"),
    ("obligation", "sketch/cargo-tauten/src/policy.rs#default_min", "Judge.Tiers.defaultMin"),
    ("plan", "sketch/cargo-tauten/src/plan.rs#plan", "Judge.Tiers.planAt"),
    ("key", "sketch/cargo-tauten/src/key.rs#Input", "Judge.Key.Input"),
    ("record", "sketch/iface/src/design/verdict.rs#validate", "Judge.Run.valid"),
    ("verdict", "sketch/iface/src/design/verdict.rs#verdict", "Judge.judge"),
    ("ledger", "sketch/cargo-tauten/src/ledger.rs#kept", "Server.Going.rows"),
    ("manifest", "sketch/cargo-tauten/src/manifest.rs#manifest", "Ratchet.Entry"),
    ("comparison", "sketch/cargo-tauten/src/manifest.rs#compare", "Ratchet.counted"),
];
const FINISH: (&str, &str) = ("sketch/cargo-tauten/src/ending.rs#finish", "Judge.finish");

fn base_name(b: Base) -> &'static str { match b { Base::Rule => "rule", Base::Sampler => "sampler", Base::Explorer => "explorer", Base::Replayer => "replayer", Base::Verifier => "verifier", Base::Kernel => "kernel" } }
fn cover(c: &Coverage) -> String { match c { Coverage::Sampled { n, .. } => format!("{n} draws"), Coverage::All => "all inputs".into(), other => format!("{other:?}") } }
fn minimum(m: &Minimum) -> String {
    match m {
        Minimum::Waived => "waived".into(),
        Minimum::Structural => "structural".into(),
        Minimum::Need { cover: c, bases, .. } => format!("{} by {}", cover(c), bases.iter().map(|b| base_name(*b)).collect::<Vec<_>>().join(" or ")),
    }
}
/// The fields of the input that are not those of the same job at the commit before.
fn changed(work: &Work, old: &Work, claim: &Claim) -> String {
    let inputs = |w: &Work, name: &str| -> BTreeMap<String, serde_json::Value> {
        let Some(c) = w.claims.iter().find(|c| c.name == name) else { return BTreeMap::new() };
        let plan = w.plan.as_ref().unwrap();
        plan.jobs.iter().zip(&w.inputs).filter(|(j, _)| j.job.claim == c.id && j.job.purpose != Purpose::FreshDraw).map(|(_, i)| (i.engine.0.name().to_owned(), serde_json::to_value(i).unwrap())).collect()
    };
    let (new, old) = (inputs(work, &claim.name), inputs(old, &claim.name));
    if new.is_empty() { return "no key".into() }
    let mut fields: Vec<String> = vec![];
    for (engine, input) in &new {
        for (field, value) in input.as_object().unwrap() { if old[engine][field] != *value && !fields.contains(field) { fields.push(field.clone()); } }
    }
    if fields.is_empty() { "as at the base".into() } else { format!("not as at the base: {}", fields.join(", ")) }
}
/// One claim through one run.
fn cells(product: &Product, before: &Before, ran: &Ran) -> Vec<String> {
    let w = &ran.work;
    let claim = w.claims.iter().find(|c| c.name == product.law).expect("the traced claim is derived");
    let facts = w.facts.as_ref().unwrap();
    let of = |role| facts.statements.iter().filter(|s| s.of == product.subject && s.role == role).count();
    let plan = w.plan.as_ref().unwrap();
    let jobs: Vec<_> = plan.jobs.iter().filter(|j| j.job.claim == claim.id).collect();
    let word = |j: &verdict::Planned| format!("{}{}", base_name(j.grant.base), if j.job.purpose == Purpose::FreshDraw { " with a fresh draw" } else { "" });
    let records: Vec<String> = jobs.iter().filter_map(|j| w.found.iter().find(|(f, _)| f.record.job == j.job).map(|(f, cached)| {
        let found = match &f.record.evidence { Evidence::Held { cover: c, .. } => format!("held on {}", cover(c)), Evidence::Refuted { .. } => "a counterexample".into() };
        format!("{}: {found}, {}", word(j), if *cached { "from the cache" } else { "made in this run" })
    })).collect();
    let (now, key) = (w.manifest.as_ref().unwrap(), EntryKey { about: About::Promise, subject: claim.name.clone() });
    let entry = match &w.base { Some(Ok(base)) => format!("the promise is {}", match mark(base.get(&key), now.get(&key)) { Mark::Same => "the same", Mark::Tighter => "tighter", Mark::Looser => "looser", Mark::Incomparable => "another one" }), None => "a promise".into(), Some(Err(why)) => why.clone() };
    let shown = now.get(&EntryKey { about: About::Shown, subject: claim.name.clone() }).map_or(0, |e| match e { manifest::Entry::Shown(all) => all.len(), _ => 0 });
    let list = |all: Vec<String>, none: &str| if all.is_empty() { none.to_owned() } else { all.join("; ") };
    vec![
        format!("{} law, {} cases", of(sketch_facts::Role::Law), of(sketch_facts::Role::Case)),
        minimum(&claim.minimum(w.tier)),
        list(jobs.iter().map(|j| word(j)).collect(), "no job"),
        changed(w, &before.qualified.work, claim),
        list(records, if ran.site.cache_reads() == 0 { "none, and no file of records was read" } else { "none" }),
        match ran.status { 0 => "green, status 0".into(), s => format!("red, status {s}: {}", w.reasons.join("; ")) },
        match w.failed.iter().map(|r| &r.entry).filter(|f| f.what.claim == claim.id).map(|f| match f.what.failure { Failure::Refuted(_) => "a counterexample is kept", Failure::Unresolved(_) => "a counterexample is kept as unresolved", Failure::Unanswered(_) => "kept as a job without an answer", Failure::Unmet => "kept as not met" }).next() {
            _ if !w.tier.has_a_ledger() => "no ledger".into(),
            kept => kept.unwrap_or("nothing is kept").to_owned(),
        },
        format!("{entry}; {shown} shown"),
        match w.compared.as_ref().unwrap() {
            Comparison::NoBase(all) => format!("no base; relaxations: {}", all.len()),
            Comparison::Counted(all) => {
                let mut about: BTreeMap<String, usize> = BTreeMap::new();
                if !w.listed.is_empty() { about.insert("from the ledger".into(), w.listed.len()); }
                for (k, _) in all { *about.entry(match k.about { About::Pin(pin) => format!("pin {}", pin.name()), a => format!("{a:?}").to_lowercase() }).or_default() += 1; }
                format!("count {}{}", all.len() + w.listed.len(), if about.is_empty() { String::new() } else { format!(": {}", about.iter().map(|(a, n)| format!("{n} {a}")).collect::<Vec<_>>().join(", ")) })
            }
            Comparison::NotComparable(why) => format!("not comparable: {why}"),
        },
    ]
}

fn main() {
    let out = std::path::PathBuf::from(std::env::args().nth(1).expect("usage: sketch-trace DIR"));
    let mut table = String::from("# One claim of the tool and one of a product, from the facts to the comparison. Written by `sketch-trace`; `check.sh` compares it.\n");
    table += "# The sampler draws and runs the law. The engines called verifier and kernel stand in: they try every value of a small type, and prove nothing.\n";
    for (mode, what) in MODES { writeln!(table, "# {mode}: {what}").unwrap(); }
    table += "# claim\tmode\ttier\tstep\tobserved\titem\tdefinition\n";
    let (mut literals, mut all) = (literals::Literals::default(), vec![]);
    for product in &PRODUCTS {
        let before = before(product);
        for (mode, _) in MODES {
            for tier in Tier::ALL {
                let ran = run(tier, site(product, &before, mode));
                assert!(ran.work.manifest.is_some() && files::read_manifest(ran.site.written("manifest.json").unwrap()).as_ref() == Ok(ran.work.manifest.as_ref().unwrap()));
                for ((step, item, definition), cell) in STEPS.iter().zip(cells(product, &before, &ran)) {
                    writeln!(table, "{}\t{mode}\t{}\t{step}\t{cell}\t{item}\t{definition}", product.name, tier.letter()).unwrap();
                }
                writeln!(table, "{}\t{mode}\t{}\tend\tstatus {}\t{}\t{}", product.name, tier.letter(), ran.status, FINISH.0, FINISH.1).unwrap();
                literals.run(&format!("{} {mode} {}", product.name, tier.letter()), &ran);
                all.push((mode, tier, ran));
            }
        }
    }
    std::fs::create_dir_all(&out).unwrap();
    std::fs::write(out.join("trace.tsv"), table).unwrap();
    let (mut text, mut fine) = controls::all(&all, &mut literals);
    let files = files_of("draft");
    let (handovers, inputs) = (controls::handovers(&files), controls::count_inputs(&files));
    fine &= handovers.1 && inputs.1;
    std::fs::write(out.join("handovers.tsv"), &handovers.0).unwrap();
    std::fs::write(out.join("count-inputs.tsv"), &inputs.0).unwrap();
    let follows: Vec<&str> = handovers.2.iter().chain(&inputs.2).map(String::as_str).collect();
    let (more, believed) = believes::all(&files);
    (text, fine) = (text + &more, fine && believed);
    let (names, there) = cited::check(&follows, &STEPS.iter().map(|(_, i, d)| (*i, *d)).chain([FINISH]).collect::<Vec<_>>());
    (text, fine) = (text + &names, fine && there);
    std::fs::write(out.join("controls.txt"), text).unwrap();
    std::fs::write(out.join("Trace.lean"), literals.file()).unwrap();
    sweep();
    std::process::exit(i32::from(!fine));
}
