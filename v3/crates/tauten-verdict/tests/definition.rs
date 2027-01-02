//! The crate against a direct reading of the definitions of `spec/3.0/lean/Spec3/P06Interface.lean`, on generated inputs: sets are sets, a
//! coverage is the set of its points, and nothing is shared with the crate but its types. The equality for all inputs is shown in
//! `v3/stage0`; this runs the code that is compiled. The inputs are the same in each run.
use std::collections::BTreeSet;
use tauten_verdict::coverage::{Coverage, Points};
use tauten_verdict::hashes::{Hash256, Hashes, Name};
use tauten_verdict::run::RunId;
use tauten_verdict::verdict::*;

const CASES: u32 = 200_000;

// The definitions.

type Set = BTreeSet<[u8; 32]>;
#[derive(PartialEq, Eq, PartialOrd, Ord, Clone)]
enum Point { Draw([u8; 32], u64, u64), Value([u8; 32], u64), Run([u8; 32]) }
/// `Judge.Cov`: some points, or all.
#[derive(PartialEq, Clone)]
enum Cov { Only(BTreeSet<Point>), All }
fn set(s: &Hashes) -> Set { s.list().iter().map(|h| h.0).collect() }
fn points(c: &Points) -> Cov {
    match c {
        Points::Sampled { n, generator, seed } => Cov::Only((0..*n).map(|i| Point::Draw(generator.0, *seed, i)).collect()),
        Points::Bounded { size, domain } => Cov::Only((0..=*size).map(|i| Point::Value(domain.0, i)).collect()),
        Points::Replayed(runs) => Cov::Only(set(runs).into_iter().map(Point::Run).collect()),
        Points::All => Cov::All,
    }
}
fn cov(c: &Coverage) -> Cov { points(c.points()) }
/// `covLe a b`.
fn cov_le(a: &Coverage, b: &Coverage) -> bool {
    match (cov(a), cov(b)) { (_, Cov::All) => true, (Cov::All, _) => false, (Cov::Only(a), Cov::Only(b)) => a.is_subset(&b) }
}
fn same_evidence(a: &Evidence, b: &Evidence) -> bool {
    match (a, b) {
        (Evidence::Refuted { witness: a }, Evidence::Refuted { witness: b }) => a == b,
        (Evidence::Held { cover: c, base: b, assumes: a }, Evidence::Held { cover: d, base: e, assumes: f }) => cov(c) == cov(d) && b == e && set(a) == set(f),
        _ => false,
    }
}
fn enough(e: &Evidence, m: &Minimum) -> bool {
    match (e, m) {
        (Evidence::Held { cover, base, assumes }, Minimum::Need { cover: wanted, bases, assumes: allowed }) =>
            cov_le(wanted, cover) && bases.contains(base) && set(assumes).is_subset(&set(allowed)),
        _ => false,
    }
}
/// `Run.valid`. The key and the grant of a job are those of its one entry.
fn is_valid(plan: &Plan, f: &Found) -> bool {
    let Some(p) = plan.jobs().iter().find(|p| p.job == f.record.job) else { return false };
    p.key == f.key
        && (f.run == plan.header().run.bytes() || (plan.cache() && f.record.job.purpose == Purpose::Show))
        && match &f.record.evidence {
            Evidence::Refuted { .. } => true,
            Evidence::Held { cover, base, assumes } => cov_le(cover, &p.grant.cover) && *base == p.grant.base && set(&p.grant.assumes).is_subset(&set(assumes)),
        }
}
fn refutes(rs: &[Record], c: &ClaimId) -> bool { rs.iter().any(|r| r.job.claim == *c && matches!(r.evidence, Evidence::Refuted { .. })) }
fn meets_one(rs: &[Record], o: &Obligation) -> bool { rs.iter().any(|r| r.job.claim == o.claim && enough(&r.evidence, &o.minimum)) }
fn owes(owed: &[Obligation], p: &Planned) -> bool { owed.iter().any(|o| o.claim == p.job.claim) }
fn needs(o: &Obligation) -> bool { matches!(o.minimum, Minimum::Need { .. }) }
/// `Judge.judge` of the records that are admitted, and each job is owed.
fn is_green(plan: &Plan, owed: &[Obligation], rs: &[Record], errors: &[RunError]) -> bool {
    let concluded = plan.jobs().iter().all(|p| rs.iter().any(|r| r.job == p.job));
    let agree = rs.iter().all(|a| rs.iter().all(|b| a.job != b.job || same_evidence(&a.evidence, &b.evidence)));
    let asked = owed.iter().any(|o| o.minimum != Minimum::Waived);
    plan.jobs().iter().all(|p| owes(owed, p)) && errors.is_empty() && concluded && agree && asked
        && owed.iter().all(|o| !refutes(rs, &o.claim) && (!needs(o) || meets_one(rs, o)))
}
/// Each reason that is true of the inputs. `Says` in `v3/stage0/proof/Statement.lean`.
fn why(plan: &Plan, owed: &[Obligation], rs: &[Record], errors: &[RunError]) -> Vec<Reason> {
    let mut all: Vec<Reason> = errors.iter().cloned().map(Reason::Error).collect();
    all.extend(plan.jobs().iter().filter(|p| !owes(owed, p)).map(|p| Reason::NotOwed(p.job.clone())));
    for p in plan.jobs() {
        let of: Vec<_> = rs.iter().filter(|r| r.job == p.job).map(|r| &r.evidence).collect();
        if of.is_empty() { all.push(Reason::NotConcluded(p.job.clone())) }
        if of.iter().any(|a| of.iter().any(|b| !same_evidence(a, b))) { all.push(Reason::Conflict(p.job.clone())) }
    }
    if owed.iter().all(|o| o.minimum == Minimum::Waived) { all.push(Reason::NothingAskedFor) }
    all.extend(owed.iter().filter(|o| refutes(rs, &o.claim)).map(|o| Reason::Refuted(o.claim.clone())));
    all.extend(owed.iter().filter(|o| !refutes(rs, &o.claim) && needs(o) && !meets_one(rs, o)).map(|o| Reason::NotShown(o.claim.clone())));
    all
}

// The inputs.

struct Draw(u64);
impl Draw {
    /// splitmix64
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
    fn one_in(&mut self, n: u64) -> bool { self.below(n) == 0 }
    fn hash(&mut self, n: u64) -> Hash256 { Hash256([self.below(n) as u8; 32]) }
    fn many<T>(&mut self, most: u64, mut one: impl FnMut(&mut Draw) -> T) -> Vec<T> { (0..self.below(most + 1)).map(|_| one(self)).collect() }
    /// A list as it comes, sorted or not, goes through the constructor; what it refuses is then sorted.
    fn set(&mut self, seen: &mut Seen) -> Hashes {
        let list = self.many(3, |d| d.hash(3));
        let sorted: Vec<Hash256> = list.iter().map(|h| h.0).collect::<Set>().into_iter().map(Hash256).collect();
        let made = Hashes::checked(list.clone());
        assert!(made.is_some() == (list == sorted), "a set from a list that does not rise, or none from one that does");
        seen.refused_sets += u32::from(made.is_none());
        made.unwrap_or_else(|| Hashes::checked(sorted).expect("sorted, and no member twice"))
    }
    fn cover(&mut self, seen: &mut Seen) -> Coverage {
        let of = match self.below(6) {
            0 => Points::Sampled { n: self.below(4), generator: self.hash(2), seed: self.below(2) },
            1 => Points::Bounded { size: self.below(3), domain: self.hash(2) },
            2 => Points::Replayed(self.set(seen)),
            _ => Points::All,
        };
        let made = Coverage::checked(of.clone());
        assert!(made.is_none() == (points(&of) == Cov::Only(BTreeSet::new())), "a coverage of nothing, or none of something");
        seen.refused_covers += u32::from(made.is_none());
        made.unwrap_or_else(|| Coverage::checked(Points::All).expect("all is something"))
    }
    fn base(&mut self) -> Base { [Base::Rule, Base::Sampler, Base::Explorer, Base::Replayer, Base::Verifier, Base::Kernel][self.below(6) as usize] }
    fn claim(&mut self) -> ClaimId { ClaimId { kind: self.hash(1), subject: self.hash(2), statement: self.hash(2) } }
    fn job(&mut self) -> Job {
        let purpose = match self.below(5) { 0 => Purpose::FreshDraw, 1 => Purpose::Replay(self.hash(2)), _ => Purpose::Show };
        let issuer = if self.one_in(2) { Issuer::Tool } else { Issuer::Engine(self.hash(2)) };
        Job { claim: self.claim(), issuer, draw: self.below(2) as u32, configuration: self.hash(1), purpose }
    }
    fn plan(&mut self, seen: &mut Seen) -> Plan {
        let build = Build { toolchain: self.hash(1), target: self.hash(1), features: vec![], cfg: vec![], overflow_checks: true, panic: Panic::Abort, profile: self.hash(1), env: vec![] };
        let header = Header { schema: 1, tree: self.hash(9), build, run: RunId::drawn([self.below(2) as u8; 16]) };
        let mut jobs = self.many(3, |d| Planned { job: d.job(), key: d.hash(2), grant: Grant { cover: d.cover(seen), base: d.base(), assumes: d.set(seen) } });
        if let Some(first) = jobs.first().cloned() && self.one_in(8) { jobs.push(Planned { key: self.hash(2), ..first }) }
        let twice = (0..jobs.len()).any(|i| jobs[..i].iter().any(|p| p.job == jobs[i].job));
        let cache = self.one_in(2);
        let made = Plan::checked(header.clone(), cache, jobs.clone());
        assert!(made.is_none() == twice, "a plan with a job twice, or none with each once");
        seen.refused_plans += u32::from(twice);
        made.unwrap_or_else(|| {
            let once = (0..jobs.len()).filter(|i| jobs[..*i].iter().all(|p| p.job != jobs[*i].job)).map(|i| jobs[i].clone()).collect();
            Plan::checked(header, cache, once).expect("each job once")
        })
    }
    /// An answer to a job of the plan, often the best that the job can show.
    fn found(&mut self, plan: &Plan, seen: &mut Seen) -> Found {
        let (job, key, grant) = match plan.jobs().get(self.below(plan.jobs().len() as u64 + 1) as usize) {
            Some(p) => (p.job.clone(), p.key, p.grant.clone()),
            None => (self.job(), self.hash(2), Grant { cover: self.cover(seen), base: self.base(), assumes: self.set(seen) }),
        };
        let evidence = match self.below(8) {
            0 => Evidence::Refuted { witness: vec![self.below(2) as u8] },
            1 => Evidence::Held { cover: self.cover(seen), base: self.base(), assumes: self.set(seen) },
            2 => Evidence::Held { cover: self.cover(seen), base: grant.base, assumes: self.set(seen) },
            _ => Evidence::Held { cover: grant.cover, base: grant.base, assumes: grant.assumes },
        };
        let run = if self.one_in(8) { [self.below(3) as u8; 16] } else { plan.header().run.bytes() };
        Found { record: Record { job, evidence }, key: if self.one_in(8) { self.hash(2) } else { key }, run }
    }
    fn owed(&mut self, plan: &Plan, seen: &mut Seen) -> Obligation {
        let about = plan.jobs().get(self.below(plan.jobs().len() as u64 + 1) as usize);
        let claim = about.map_or_else(|| self.claim(), |p| p.job.claim.clone());
        let minimum = match self.below(6) {
            0 => Minimum::Waived,
            1 => Minimum::Structural,
            _ => {
                let cover = match about { Some(p) if !self.one_in(4) => p.grant.cover.clone(), _ => self.cover(seen) };
                let all = Hashes::checked((0..3).map(|n| Hash256([n; 32])).collect()).expect("they rise");
                let assumes = if self.one_in(3) { self.set(seen) } else { all };
                let mut bases = self.many(2, Draw::base);
                if let Some(p) = about && !self.one_in(4) { bases.push(p.grant.base) }
                Minimum::Need { cover, bases, assumes }
            }
        };
        Obligation { claim, minimum }
    }
}
/// How often each thing came up. A case that never does shows nothing.
#[derive(Default, Debug)]
struct Seen { refused_sets: u32, refused_covers: u32, refused_plans: u32, lasting: u32, green: u32, red: u32, valid: u32, invalid: u32, foreign: u32, unchecked: u32, reasons: [u32; 7], invalids: [u32; 6] }

/// What was read, and the records of it that are valid.
fn records(d: &mut Draw, plan: &Plan, seen: &mut Seen) -> (Vec<Found>, Vec<Record>) {
    let (mut all, mut admitted) = (vec![], vec![]);
    for i in 0..d.below(2 * plan.jobs().len() as u64 + 2) {
        // Now and then it answers a plan with other keys, grants or another run, that has the same jobs.
        let (mut run, mut entries) = (plan.header().run.bytes(), plan.jobs().to_vec());
        if d.one_in(12) {
            if d.one_in(2) { run = [7; 16] } else { for p in &mut entries { (p.key, p.grant.base) = (d.hash(2), d.base()) } }
            seen.foreign += 1;
        }
        let other = Plan::checked(Header { run: RunId::drawn(run), ..plan.header().clone() }, plan.cache(), entries).expect("each job once");
        let mut found = d.found(&other, seen);
        // The first answers go to the jobs in their order, so that many runs have them all.
        if let Some(p) = other.jobs().get(i as usize) && !d.one_in(6) {
            found = Found { record: Record { job: p.job.clone(), evidence: Evidence::Held { cover: p.grant.cover.clone(), base: p.grant.base, assumes: p.grant.assumes.clone() } }, key: p.key, run };
        }
        match (validate(plan, &found), is_valid(plan, &found)) {
            (Ok(()), true) => {
                seen.valid += 1;
                admitted.push(found.record.clone());
            }
            (Err(e), false) => {
                seen.invalid += 1;
                seen.invalids[e as usize] += 1;
            }
            (_, right) => panic!("validate says another thing than {right}"),
        }
        all.push(found);
    }
    (all, admitted)
}

#[test]
fn the_crate_is_its_definition() {
    let (mut d, mut seen) = (Draw(20_270_102), Seen::default());
    for case in 0..CASES {
        let plan = d.plan(&mut seen);
        let (found, given) = records(&mut d, &plan, &mut seen);
        let mut owed = d.many(3, |d| d.owed(&plan, &mut seen));
        if !d.one_in(6) { for p in plan.jobs() { if !owes(&owed, p) { owed.push(Obligation { claim: p.job.claim.clone(), minimum: if d.one_in(2) { Minimum::Structural } else { Minimum::Waived } }) } } }
        if owed.is_empty() && !d.one_in(4) { owed.push(d.owed(&plan, &mut seen)) }
        let errors = if d.one_in(8) { d.many(2, |d| RunError(d.hash(3))) } else { vec![] };

        let (right, reasons) = (is_green(&plan, &owed, &given, &errors), why(&plan, &owed, &given, &errors));
        assert!(right == reasons.is_empty(), "case {case}: the two readings of the definition part");
        match verdict(&plan, &owed, &found, &errors) {
            Verdict::Green(g) => {
                assert!(right, "case {case}: green, and the definition is red");
                assert!(g.run() == plan.header().run && g.tree() == plan.header().tree, "case {case}: a green of another run or tree");
                let lasting: Vec<&Record> = given.iter().filter(|r| r.job.purpose == Purpose::Show).collect();
                assert!(g.lasting().iter().map(|l| (l.claim(), l.evidence())).eq(lasting.iter().map(|r| (&r.job.claim, &r.evidence))), "case {case}: what lasts");
                assert!(lasting.iter().all(|r| matches!(r.evidence, Evidence::Held { .. })), "case {case}: a counterexample lasts");
                seen.lasting += u32::from(!lasting.is_empty());
                seen.green += 1;
            }
            Verdict::Red(said) => {
                assert!(!right, "case {case}: red, and the definition is green");
                assert!(said.iter().all(|r| reasons.contains(r)), "case {case}: a reason that is not true");
                assert!(reasons.iter().all(|r| said.contains(r)), "case {case}: a reason is left out");
                seen.red += 1;
                for r in &said {
                    seen.reasons[match r {
                        Reason::Error(_) => 0,
                        Reason::NothingAskedFor => 1,
                        Reason::NotOwed(_) => 2,
                        Reason::NotConcluded(_) => 3,
                        Reason::Conflict(_) => 4,
                        Reason::Refuted(_) => 5,
                        Reason::NotShown(_) => 6,
                    }] += 1;
                }
            }
        }
        for o in &owed {
            for r in &given { assert!(meets(&r.evidence, &o.minimum) == enough(&r.evidence, &o.minimum), "case {case}: meets") }
        }
        let functions: Vec<Name> = (0..4).map(|n| Hash256([n; 32])).collect();
        let free: Vec<Name> = functions.iter().copied().filter(|f| owed.iter().all(|o| o.claim.subject != *f || o.minimum == Minimum::Waived)).collect();
        assert!(unchecked(&functions, &owed) == free, "case {case}: what owes nothing");
        seen.unchecked += u32::from(free.len() < functions.len());
    }
    println!("{seen:?}");
    let rare = [seen.refused_sets, seen.refused_covers, seen.refused_plans, seen.lasting, seen.green, seen.red, seen.valid, seen.invalid, seen.foreign, seen.unchecked];
    assert!(rare.iter().chain(&seen.reasons).chain(&seen.invalids).all(|n| *n >= CASES / 200), "something hardly ever came up: {seen:?}");
}
