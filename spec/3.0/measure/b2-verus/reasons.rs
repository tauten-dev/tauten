/// What a reason says of the inputs, when the first `a` errors, `b` records, `c` jobs and `e` obligations were looked at, and, with `d`,
/// whether anything was asked for.
pub closed spec fn told(plan: Plan, owed: Seq<Obligation>, rs: Seq<ValidRecord>, errors: Seq<RunError>, x: Reason, a: int, b: int, c: int, d: bool, e: int) -> bool {
    match x {
        Reason::Error(r) => exists|i: int| 0 <= i < a && #[trigger] errors[i] == r,
        Reason::NotOfThisRun(j) => exists|i: int| 0 <= i < b && job(#[trigger] rs[i]) == j && !of_run(plan, rs[i]),
        Reason::NotConcluded(j) => (exists|i: int| 0 <= i < c && (#[trigger] plan.jobs@[i]).job == j) && silent(rs, j),
        Reason::Conflict(j) => (exists|i: int| 0 <= i < c && (#[trigger] plan.jobs@[i]).job == j) && two(rs, j),
        Reason::NothingAskedFor => d && forall|i: int| 0 <= i < owed.len() ==> (#[trigger] owed[i]).minimum is Waived,
        Reason::Refuted(k) => (exists|i: int| 0 <= i < e && (#[trigger] owed[i]).claim == k) && is_refuted(rs, k),
        Reason::NotShown(k) => !is_refuted(rs, k) && exists|i: int| 0 <= i < e && (#[trigger] owed[i]).claim == k && !satisfied(rs, owed[i]),
    }
}
/// **What each reason says**: `told`, when everything was looked at.
pub closed spec fn says(plan: Plan, owed: Seq<Obligation>, rs: Seq<ValidRecord>, errors: Seq<RunError>, x: Reason) -> bool {
    told(plan, owed, rs, errors, x, errors.len() as int, rs.len() as int, plan.jobs@.len() as int, true, owed.len() as int)
}
pub closed spec fn silent(rs: Seq<ValidRecord>, j: Job) -> bool { forall|i: int| 0 <= i < rs.len() ==> job(#[trigger] rs[i]) != j }
pub closed spec fn two(rs: Seq<ValidRecord>, j: Job) -> bool {
    exists|i: int, k: int| 0 <= i < rs.len() && 0 <= k < rs.len() && job(#[trigger] rs[i]) == j && job(#[trigger] rs[k]) == j && !alike(ev(rs[i]), ev(rs[k]))
}
pub closed spec fn is_refuted(rs: Seq<ValidRecord>, k: ClaimId) -> bool { exists|i: int| 0 <= i < rs.len() && refutes(#[trigger] rs[i], k) }
proof fn lemma_pushed(red: Seq<Reason>, y: Reason)
    ensures forall|x: Reason| #[trigger] red.push(y).contains(x) <==> red.contains(x) || x == y
{
    assert forall|x: Reason| #[trigger] red.push(y).contains(x) <==> red.contains(x) || x == y by {
        if red.contains(x) { let i = choose|i: int| 0 <= i < red.len() && red[i] == x; assert(red.push(y)[i] == x); }
        if x == y { assert(red.push(y)[red.len() as int] == x); }
    }
}
