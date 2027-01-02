/// `judge`, with the reasons for red.
pub fn verdict(plan: &Plan, owed: &[Obligation], records: &[ValidRecord], errors: &[RunError]) -> Verdict {
    let mut red: Vec<Reason> = Vec::new();
    for e in errors { red.push(Reason::Error(e.clone())); }
    for r in records { if r.by != plan.header.run || !planned(&plan.jobs, r) { red.push(Reason::NotOfThisRun(r.found.record.job.clone())); } }
    for p in &plan.jobs {
        match first_of(records, &p.job) {
            None => red.push(Reason::NotConcluded(p.job.clone())),
            Some(first) => if differs(records, &p.job, first) { red.push(Reason::Conflict(p.job.clone())) },
        }
    }
    if nothing_asked(owed) { red.push(Reason::NothingAskedFor); }
    for o in owed {
        let mut refuted = false;
        for r in records { if r.found.record.job.claim == o.claim && matches!(r.found.record.evidence, Evidence::Refuted { .. }) { refuted = true } }
        if refuted { red.push(Reason::Refuted(o.claim.clone())); }
        else if !matches!(o.minimum, Minimum::Waived | Minimum::Structural) && !shown(records, o) { red.push(Reason::NotShown(o.claim.clone())); }
    }
    if red.is_empty() { Verdict::Green(Green { run: plan.header.run, tree: plan.header.tree }) } else { Verdict::Red(red) }
}
fn planned(jobs: &[Planned], r: &ValidRecord) -> bool {
    for p in jobs { if p.job == r.found.record.job && p.key == r.found.key { return true } }
    false
}
fn first_of<'a>(records: &'a [ValidRecord], job: &Job) -> Option<&'a Record> {
    for r in records { if r.found.record.job == *job { return Some(&r.found.record) } }
    None
}
fn differs(records: &[ValidRecord], job: &Job, first: &Record) -> bool {
    for r in records { if r.found.record.job == *job && r.found.record != *first { return true } }
    false
}
fn nothing_asked(owed: &[Obligation]) -> bool {
    for o in owed { if o.minimum != Minimum::Waived { return false } }
    true
}
fn refuted(records: &[ValidRecord], claim: &ClaimId) -> bool {
    for r in records { if r.found.record.job.claim == *claim && matches!(r.found.record.evidence, Evidence::Refuted { .. }) { return true } }
    false
}
fn shown(records: &[ValidRecord], o: &Obligation) -> bool {
    for r in records { if r.found.record.job.claim == o.claim && meets(&r.found.record.evidence, &o.minimum) { return true } }
    false
}
pub fn meets(shown: &Evidence, asked: &Minimum) -> bool {
    match (shown, asked) {
        (Evidence::Held { cover, base, assumes }, Minimum::Need { cover: wanted, bases, assumes: allowed }) => cover.includes(wanted) && bases.contains(base) && assumes.is_subset(allowed),
        _ => false,
    }
}
