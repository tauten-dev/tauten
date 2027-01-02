//! The cases of the sketch's judge (`spec/3.0/sketch/iface/src/design/verdict.rs`), and what the constructors refuse. The types have no
//! `Debug`, so the values are compared with `==`.
use tauten_verdict::coverage::{Coverage, Points};
use tauten_verdict::hashes::{Hash256, Hashes, Name};
use tauten_verdict::run::RunId;
use tauten_verdict::verdict::*;

fn hash(n: u8) -> Hash256 { Hash256([n; 32]) }
fn name(text: &str) -> Name {
    let mut b = [0; 32];
    b[..text.len()].copy_from_slice(text.as_bytes());
    Hash256(b)
}
fn set(list: &[Hash256]) -> Hashes {
    let mut list = list.to_vec();
    list.sort_by_key(|h| h.0);
    Hashes::checked(list).expect("sorted, and no member twice")
}
fn of(subject: &str) -> ClaimId { ClaimId { kind: name("law"), subject: name(subject), statement: name("l") } }
fn claim() -> ClaimId { of("f") }
fn build() -> Build {
    Build { toolchain: name("t"), target: name("x"), features: vec![], cfg: vec![], overflow_checks: true, panic: Panic::Abort, profile: name("dev"), env: vec![] }
}
fn header(run: u8) -> Header { Header { schema: 1, tree: hash(1), build: build(), run: RunId::drawn([run; 16]) } }
fn cover(points: Points) -> Coverage { Coverage::checked(points).expect("it covers something") }
fn draws(n: u64) -> Points { Points::Sampled { n, generator: hash(2), seed: 7 } }
fn sampled(n: u64) -> Coverage { cover(draws(n)) }
fn held(n: u64) -> Evidence { Evidence::Held { cover: sampled(n), base: Base::Sampler, assumes: set(&[]) } }
fn planned(draw: u32) -> Planned {
    let job = Job { claim: claim(), issuer: Issuer::Engine(hash(9)), draw, configuration: hash(3), purpose: Purpose::Show };
    Planned { job, key: hash(4), grant: Grant { cover: sampled(1000), base: Base::Sampler, assumes: set(&[]) } }
}
fn plan_of(cache: bool, jobs: Vec<Planned>) -> Plan { Plan::checked(header(1), cache, jobs).expect("no job is there twice") }
fn plan(draws: u32) -> Plan { plan_of(false, (0..draws).map(planned).collect()) }
fn need(n: u64) -> Vec<Obligation> {
    vec![Obligation { claim: claim(), minimum: Minimum::Need { cover: sampled(n), bases: vec![Base::Sampler], assumes: set(&[]) } }]
}
fn record(draw: u32, evidence: Evidence) -> Found {
    let p = planned(draw);
    Found { record: Record { job: p.job, evidence }, key: p.key, run: [1; 16] }
}
fn judge(draws: u32, owed: &[Obligation], found: Vec<Found>) -> Verdict { verdict(&plan(draws), owed, &found, &[]) }
fn is_green(v: &Verdict) -> bool { matches!(v, Verdict::Green(_)) }

#[test]
fn green_when_every_job_ended_and_everything_owed_is_shown() {
    let Verdict::Green(green) = judge(1, &need(1000), vec![record(0, held(1000))]) else { panic!("red") };
    assert!(green.run() == RunId::drawn([1; 16]) && green.tree() == hash(1));
    assert!(judge(1, &need(1000), vec![record(0, held(999))]) == Verdict::Red(vec![Reason::NotShown(claim())]));
    let refuted = Evidence::Refuted { witness: vec![1] };
    assert!(judge(2, &need(10), vec![record(0, held(1000)), record(1, refuted.clone())]) == Verdict::Red(vec![Reason::Refuted(claim())]));
    let two = judge(1, &need(10), vec![record(0, held(1000)), record(0, refuted)]);
    assert!(two == Verdict::Red(vec![Reason::Conflict(planned(0).job), Reason::Refuted(claim())]));
}
/// Two draws of one sampler are two jobs, so the one that did not run is missed.
#[test]
fn a_second_draw_is_a_job_of_its_own() {
    assert!(judge(2, &need(10), vec![record(0, held(1000))]) == Verdict::Red(vec![Reason::NotConcluded(planned(1).job)]));
}
#[test]
fn nothing_asked_for_is_red() {
    for owed in [vec![], vec![Obligation { claim: claim(), minimum: Minimum::Waived }]] {
        assert!(judge(0, &owed, vec![]) == Verdict::Red(vec![Reason::NothingAskedFor]));
    }
    assert!(is_green(&judge(0, &[Obligation { claim: claim(), minimum: Minimum::Structural }], vec![])));
}
#[test]
fn an_error_is_red() {
    let owed = [Obligation { claim: claim(), minimum: Minimum::Structural }];
    assert!(verdict(&plan(0), &owed, &[], &[RunError(name("crash"))]) == Verdict::Red(vec![Reason::Error(RunError(name("crash")))]));
}
#[test]
fn a_record_has_to_fit_its_job() {
    let with = |change: fn(&mut Found)| {
        let mut r = record(0, held(10));
        change(&mut r);
        validate(&plan(1), &r).err()
    };
    assert!(with(|_| {}).is_none());
    assert!(with(|r| r.run = [2; 16]) == Some(Invalid::AnotherRun));
    assert!(with(|r| r.record.job.draw = 5) == Some(Invalid::NoSuchJob));
    assert!(with(|r| r.key = hash(5)) == Some(Invalid::AnotherKey));
    assert!(with(|r| r.record.evidence = Evidence::Held { cover: sampled(10), base: Base::Kernel, assumes: set(&[]) }) == Some(Invalid::AnotherBase));
    assert!(with(|r| r.record.evidence = held(1001)) == Some(Invalid::TooMuch));
    // The verdict leaves out what does not fit, so the job has no conclusion.
    let of_another = Found { run: [2; 16], ..record(0, held(1000)) };
    assert!(judge(1, &need(10), vec![of_another]) == Verdict::Red(vec![Reason::NotConcluded(planned(0).job), Reason::NotShown(claim())]));
}
#[test]
fn what_was_covered_and_not_how_much() {
    let bounded = |size, domain| cover(Points::Bounded { size, domain: hash(domain) });
    assert!(bounded(4, 1).includes(&bounded(3, 1)) && !bounded(4, 1).includes(&bounded(1, 2)));
    let runs = |n: &[u8]| cover(Points::Replayed(set(&n.iter().map(|n| hash(*n)).collect::<Vec<_>>())));
    assert!(runs(&[1, 2]).includes(&runs(&[2])) && !runs(&[1, 2, 3]).includes(&runs(&[4])));
    assert!(cover(Points::All).includes(&sampled(9)) && !sampled(9).includes(&cover(Points::All)));
}
/// A cache that this run reads gives a record of an earlier run. A fresh draw is never read from one, and nor is a replay.
#[test]
fn a_cached_record_counts_where_the_tier_reads_a_cache() {
    let earlier = || Found { run: [7; 16], ..record(0, held(1000)) };
    let cached = plan_of(true, vec![planned(0)]);
    assert!(validate(&plan(1), &earlier()).err() == Some(Invalid::AnotherRun));
    let Verdict::Green(green) = verdict(&cached, &need(1000), &[earlier()], &[]) else { panic!("red") };
    let [lasting] = green.lasting() else { panic!("one record lasts") };
    assert!(*lasting.claim() == claim() && *lasting.evidence() == held(1000));
    for purpose in [Purpose::FreshDraw, Purpose::Replay(hash(8))] {
        let mut job = planned(0);
        job.job.purpose = purpose;
        let plan = plan_of(true, vec![job]);
        let mut found = earlier();
        found.record.job.purpose = purpose;
        assert!(validate(&plan, &found).err() == Some(Invalid::AnotherRun));
        let Verdict::Green(green) = verdict(&plan, &need(1000), &[Found { run: [1; 16], ..found }], &[]) else { panic!("red") };
        assert!(green.lasting().is_empty());
    }
}
/// What the job's result rests on in any case cannot be left out by its record.
#[test]
fn a_record_says_what_its_job_assumes() {
    let mut job = planned(0);
    job.grant.assumes = set(&[name("solver")]);
    let plan = plan_of(false, vec![job]);
    assert!(validate(&plan, &record(0, held(10))).err() == Some(Invalid::HidesAnAssumption));
    let assumes = |all: &[&str]| Evidence::Held { cover: sampled(10), base: Base::Sampler, assumes: set(&all.iter().map(|a| name(a)).collect::<Vec<_>>()) };
    assert!(validate(&plan, &record(0, assumes(&["solver"]))).is_ok());
    assert!(validate(&plan, &record(0, assumes(&["solver", "clock"]))).is_ok());
}
/// A replay of no run shows nothing, and no minimum can ask for it. The control of #558: nobody can write either down.
#[test]
fn no_run_replayed_is_no_coverage() {
    for nothing in [Points::Replayed(set(&[])), draws(0)] {
        assert!(Coverage::checked(nothing).is_none());
    }
    for something in [Points::Replayed(set(&[hash(1)])), draws(1), Points::Bounded { size: 0, domain: hash(1) }, Points::All] {
        assert!(Coverage::checked(something.clone()).is_some_and(|c| *c.points() == something));
    }
}
#[test]
fn a_set_rises() {
    let made = |l: &[u8]| Hashes::checked(l.iter().map(|n| hash(*n)).collect()).is_some();
    assert!(made(&[]) && made(&[1]) && made(&[1, 2, 9]) && !made(&[1, 1]) && !made(&[2, 1]) && !made(&[1, 3, 2]) && !made(&[1, 2, 2]));
    // The first byte that differs decides, wherever it is.
    for i in 0..32 {
        let (mut low, mut high) = ([5; 32], [5; 32]);
        (low[i], high[i]) = (1, 2);
        if i < 31 { (low[31], high[31]) = (9, 0) }
        assert!(Hashes::checked(vec![Hash256(low), Hash256(high)]).is_some() && Hashes::checked(vec![Hash256(high), Hash256(low)]).is_none());
    }
}
/// A function with a waived claim alone owes nothing, and one with another claim beside it does.
#[test]
fn what_owes_nothing_is_named() {
    let owe = |f, minimum| Obligation { claim: of(f), minimum };
    let owed = [owe("waived", Minimum::Waived), owe("both", Minimum::Waived), owe("both", Minimum::Structural), owe("form", Minimum::Structural)];
    let all = [name("none"), name("both"), name("waived"), name("form")];
    assert!(unchecked(&all, &owed) == [name("none"), name("waived")]);
}
/// The fourth condition of the theorem: a slice has at most `isize::MAX` bytes, so four lists of values of 16 bytes or more have together
/// fewer members than `usize::MAX`. `InMemory` in `v3/stage0/proof/Statement.lean`.
#[test]
fn no_list_is_too_long() {
    for bytes in [size_of::<RunError>(), size_of::<Planned>(), size_of::<Obligation>()] {
        assert!(bytes >= 16, "a member of a list of the verdict has {bytes} bytes");
    }
}

// Four programs that once got a green, or something that lasts, which the definition does not give. What they did with a value that was
// changed or carried along is in the documentation of the crate, as code that does not compile.

/// A record that one plan admits is held against the plan that it is judged by, and no other.
#[test]
fn a_record_is_judged_by_the_plan_at_hand() {
    let all = Evidence::Held { cover: cover(Points::All), base: Base::Kernel, assumes: set(&[]) };
    let mut lax = planned(0);
    lax.grant = Grant { cover: cover(Points::All), base: Base::Kernel, assumes: set(&[]) };
    let found = Found { run: [7; 16], ..record(0, all) };
    let owed = [Obligation { claim: claim(), minimum: Minimum::Need { cover: cover(Points::All), bases: vec![Base::Kernel], assumes: set(&[]) } }];
    assert!(is_green(&verdict(&plan_of(true, vec![lax]), &owed, std::slice::from_ref(&found), &[])));
    let red = [Reason::NotConcluded(planned(0).job), Reason::NotShown(claim())];
    for cache in [false, true] {
        let strict = plan_of(cache, vec![planned(0)]);
        assert!(verdict(&strict, &owed, std::slice::from_ref(&found), &[]) == Verdict::Red(red.to_vec()));
    }
}
/// Two entries for one job would give it two keys, or two grants.
#[test]
fn a_job_has_one_entry() {
    let (mut key, mut grant) = (planned(0), planned(0));
    key.key = hash(5);
    grant.grant.cover = cover(Points::All);
    for second in [planned(0), key, grant] {
        assert!(Plan::checked(header(1), false, vec![planned(0), second.clone()]).is_none());
        assert!(Plan::checked(header(1), false, vec![planned(1), second.clone(), planned(2), planned(0)]).is_none());
        assert!(Plan::checked(header(1), false, vec![planned(1), second]).is_some());
    }
}
/// A counterexample against a claim that nobody owes: no obligation would ask for it, so the job itself is the reason.
#[test]
fn a_job_about_what_nobody_owes_is_red() {
    let mut job = planned(0);
    job.job.purpose = Purpose::Replay(hash(8));
    let found = Found { record: Record { job: job.job.clone(), evidence: Evidence::Refuted { witness: vec![1] } }, key: job.key, run: [1; 16] };
    let owed = [Obligation { claim: of("g"), minimum: Minimum::Structural }];
    assert!(verdict(&plan_of(false, vec![job.clone()]), &owed, std::slice::from_ref(&found), &[]) == Verdict::Red(vec![Reason::NotOwed(job.job.clone())]));
    let both = [owed[0].clone(), Obligation { claim: claim(), minimum: Minimum::Waived }];
    assert!(verdict(&plan_of(false, vec![job]), &both, &[found], &[]) == Verdict::Red(vec![Reason::Refuted(claim())]));
}
/// Only a green lends what lasts: for a red run there is nothing to ask, and what was refuted makes the run red.
#[test]
fn what_lasts_is_of_a_green() {
    let refuted = Evidence::Refuted { witness: vec![1] };
    assert!(!is_green(&judge(1, &need(10), vec![record(0, refuted)])) && !is_green(&judge(2, &need(10), vec![record(0, held(1000))])));
    let Verdict::Green(green) = judge(2, &need(10), vec![record(0, held(1000)), record(1, held(10))]) else { panic!("red") };
    assert!(green.lasting().iter().map(Lasting::evidence).eq([&held(1000), &held(10)]));
}
