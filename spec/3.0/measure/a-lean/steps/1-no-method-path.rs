/// `judge`, with the reasons for red.
pub fn verdict(plan: &Plan, owed: &[Obligation], records: &[ValidRecord], errors: &[RunError]) -> Verdict {
    let mut red: Vec<Reason> = errors.iter().cloned().map(Reason::Error).collect();
    red.extend(records.iter().filter(|r| r.by != plan.header.run || !plan.jobs.iter().any(|p| p.job == r.record().job && p.key == r.found.key)).map(|r| Reason::NotOfThisRun(r.record().job.clone())));
    for p in &plan.jobs {
        let mut of = records.iter().filter(|r| r.record().job == p.job);
        match of.next() {
            None => red.push(Reason::NotConcluded(p.job.clone())),
            Some(first) => if of.any(|other| other.record() != first.record()) { red.push(Reason::Conflict(p.job.clone())) },
        }
    }
    if owed.iter().all(|o| o.minimum == Minimum::Waived) { red.push(Reason::NothingAskedFor); }
    for o in owed {
        if records.iter().any(|r| r.record().job.claim == o.claim && matches!(r.record().evidence, Evidence::Refuted { .. })) { red.push(Reason::Refuted(o.claim.clone())); }
        else if !matches!(o.minimum, Minimum::Waived | Minimum::Structural) && !records.iter().any(|r| r.record().job.claim == o.claim && meets(&r.record().evidence, &o.minimum)) { red.push(Reason::NotShown(o.claim.clone())); }
    }
    if red.is_empty() { Verdict::Green(Green { run: plan.header.run, tree: plan.header.tree }) } else { Verdict::Red(red) }
}
pub fn meets(shown: &Evidence, asked: &Minimum) -> bool {
    match (shown, asked) {
        (Evidence::Held { cover, base, assumes }, Minimum::Need { cover: wanted, bases, assumes: allowed }) => cover.includes(wanted) && bases.contains(base) && assumes.is_subset(allowed),
        _ => false,
    }
}
