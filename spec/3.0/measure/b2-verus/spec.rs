// Nothing here is taken on trust: no `assume`, no `external_body`, no axiom, no `assume_specification`.
/// These follow from the library of the verifier.
pub mod lemmas {
use super::*;
use vstd::std_specs::cmp::PartialEqSpec;
pub broadcast proof fn equal_arrays<const N: usize>(a: [u8; N], b: [u8; N])
    ensures #[trigger] <[u8; N] as PartialEqSpec>::eq_spec(&a, &b) == (a == b)
{ if <[u8; N] as PartialEqSpec>::eq_spec(&a, &b) { assert(a =~= b); } }
/// Two lists are compared by their members. That they are then one value is nowhere needed.
pub broadcast proof fn equal_lists<T: PartialEq>(a: Vec<T>, b: Vec<T>)
    requires T::obeys_eq_spec(), forall|x: T, y: T| #[trigger] x.eq_spec(&y) == (x == y)
    ensures #[trigger] <Vec<T> as PartialEqSpec>::eq_spec(&a, &b) == (a@ == b@)
{ if <Vec<T> as PartialEqSpec>::eq_spec(&a, &b) { assert(a@ =~= b@); } }
}
broadcast use {lemmas::equal_arrays, lemmas::equal_lists};

// What the derived equalities are to mean. The verifier proves it of each.
macro_rules! equality { ($($t:ty)*) => { verus! { $(
impl vstd::std_specs::cmp::PartialEqSpecImpl for $t {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &$t) -> bool { *self == *other }
}
)* } } }
equality! { RunId Hash256 ClaimId Issuer Base Job Purpose }
macro_rules! equality_by { ($($t:ty: $f:ident)*) => { verus! { $(
impl vstd::std_specs::cmp::PartialEqSpecImpl for $t {
    closed spec fn obeys_eq_spec() -> bool { true }
    closed spec fn eq_spec(&self, other: &$t) -> bool { $f(*self, *other) }
}
)* } } }
equality_by! { Hashes: same_hashes Coverage: same_coverage Evidence: same_evidence Minimum: same_minimum Record: same_record }
pub closed spec fn list(h: Hashes) -> Seq<Hash256> { h.0@ }
pub open spec fn same_hashes(a: Hashes, b: Hashes) -> bool { list(a) == list(b) }
pub open spec fn same_coverage(a: Coverage, b: Coverage) -> bool {
    match (a, b) { (Coverage::Replayed(x), Coverage::Replayed(y)) => same_hashes(x, y), (Coverage::Replayed(_), _) | (_, Coverage::Replayed(_)) => false, _ => a == b }
}
pub open spec fn same_evidence(a: Evidence, b: Evidence) -> bool {
    match (a, b) {
        (Evidence::Refuted { witness: x }, Evidence::Refuted { witness: y }) => x@ == y@,
        (Evidence::Held { cover, base, assumes }, Evidence::Held { cover: c, base: b, assumes: a }) => same_coverage(cover, c) && base == b && same_hashes(assumes, a),
        _ => false,
    }
}
pub open spec fn same_minimum(a: Minimum, b: Minimum) -> bool {
    match (a, b) {
        (Minimum::Waived, Minimum::Waived) | (Minimum::Structural, Minimum::Structural) => true,
        (Minimum::Need { cover, bases, assumes }, Minimum::Need { cover: c, bases: b, assumes: a }) => same_coverage(cover, c) && bases@ == b@ && same_hashes(assumes, a),
        _ => false,
    }
}
pub open spec fn same_record(a: Record, b: Record) -> bool { a.job == b.job && same_evidence(a.evidence, b.evidence) }

// The statement: `Spec3.Judge`, over the types of the Rust.
pub enum Point { Draw(Hash256, u64, int), Value(Hash256, int), Run(Hash256) }
pub open spec fn has(c: Coverage, p: Point) -> bool {
    match c {
        Coverage::Sampled { n, generator, seed } => p matches Point::Draw(g, s, i) && g == generator && s == seed && 0 <= i < n,
        Coverage::Bounded { size, domain } => p matches Point::Value(d, i) && d == domain && 0 <= i <= size,
        Coverage::Replayed(runs) => p matches Point::Run(r) && list(runs).contains(r),
        Coverage::All => true,
    }
}
pub open spec fn covers(a: Coverage, b: Coverage) -> bool { forall|p: Point| has(b, p) ==> has(a, p) }
pub open spec fn something(c: Coverage) -> bool { exists|p: Point| has(c, p) }
pub open spec fn meeting(e: Evidence, m: Minimum) -> bool {
    match (e, m) {
        (Evidence::Held { cover, base, assumes }, Minimum::Need { cover: wanted, bases, assumes: allowed }) =>
            covers(cover, wanted) && bases@.contains(base) && subset(list(assumes), list(allowed)),
        _ => false,
    }
}
pub open spec fn subset(a: Seq<Hash256>, b: Seq<Hash256>) -> bool { forall|x: Hash256| a.contains(x) ==> b.contains(x) }
/// The first byte that differs decides.
pub open spec fn earlier(a: Hash256, b: Hash256) -> bool { exists|i: int| differ_at(a, b, i) && #[trigger] a.0@[i] < b.0@[i] }
pub open spec fn differ_at(a: Hash256, b: Hash256, i: int) -> bool { 0 <= i < 32 && forall|j: int| 0 <= j < i ==> #[trigger] a.0@[j] == b.0@[j] }
/// Sorted, no duplicates.
pub open spec fn rises(l: Seq<Hash256>) -> bool { forall|i: int, j: int| 0 <= i < j < l.len() ==> earlier(#[trigger] l[i], #[trigger] l[j]) }
pub open spec fn sorted(e: Evidence) -> bool {
    e matches Evidence::Held { cover, assumes, .. } ==> rises(list(assumes)) && (cover matches Coverage::Replayed(runs) ==> rises(list(runs)))
}
/// One conclusion: the same counterexample, or the same points, base and assumptions. As sets, and not as lists.
pub open spec fn alike(a: Evidence, b: Evidence) -> bool {
    match (a, b) {
        (Evidence::Refuted { witness: x }, Evidence::Refuted { witness: y }) => x@ == y@,
        (Evidence::Held { cover, base, assumes }, Evidence::Held { cover: c, base: b, assumes: a }) =>
            covers(cover, c) && covers(c, cover) && base == b && subset(list(assumes), list(a)) && subset(list(a), list(assumes)),
        _ => false,
    }
}
pub closed spec fn job(r: ValidRecord) -> Job { r.found.record.job }
pub closed spec fn ev(r: ValidRecord) -> Evidence { r.found.record.evidence }
pub closed spec fn found_in(r: ValidRecord) -> Found { r.found }
pub open spec fn refutes(r: ValidRecord, c: ClaimId) -> bool { job(r).claim == c && ev(r) is Refuted }
pub open spec fn satisfied(rs: Seq<ValidRecord>, o: Obligation) -> bool {
    &&& forall|i: int| 0 <= i < rs.len() ==> !refutes(#[trigger] rs[i], o.claim)
    &&& o.minimum is Waived || o.minimum is Structural
        || exists|i: int| 0 <= i < rs.len() && job(#[trigger] rs[i]).claim == o.claim && meeting(ev(rs[i]), o.minimum)
}
pub open spec fn judge(owed: Seq<Obligation>, jobs: Seq<Planned>, rs: Seq<ValidRecord>, errors: Seq<RunError>) -> bool {
    &&& errors.len() == 0
    &&& forall|j: int| 0 <= j < jobs.len() ==> exists|i: int| 0 <= i < rs.len() && job(#[trigger] rs[i]) == (#[trigger] jobs[j]).job
    &&& forall|i: int, k: int| 0 <= i < rs.len() && 0 <= k < rs.len() && job(#[trigger] rs[i]) == job(#[trigger] rs[k]) ==> alike(ev(rs[i]), ev(rs[k]))
    &&& exists|o: int| 0 <= o < owed.len() && !((#[trigger] owed[o]).minimum is Waived)
    &&& forall|o: int| 0 <= o < owed.len() ==> satisfied(rs, #[trigger] owed[o])
}
/// The record is of this run: what `Run.admit` sees to in the definition.
pub closed spec fn of_run(plan: Plan, r: ValidRecord) -> bool { r.by == plan.header.run && is_planned(plan.jobs@, r) }
pub closed spec fn is_planned(jobs: Seq<Planned>, r: ValidRecord) -> bool {
    exists|i: int| 0 <= i < jobs.len() && (#[trigger] jobs[i]).job == job(r) && jobs[i].key == r.found.key
}
pub closed spec fn all_of_run(plan: Plan, rs: Seq<ValidRecord>) -> bool { forall|i: int| 0 <= i < rs.len() ==> of_run(plan, #[trigger] rs[i]) }
pub closed spec fn named(g: Green, plan: Plan) -> bool { g.run == plan.header.run && g.tree == plan.header.tree }
/// Nothing is owed about the function, or only what is waived.
pub open spec fn owes_nothing_by(owed: Seq<Obligation>, f: Name) -> bool {
    forall|i: int| 0 <= i < owed.len() ==> ((#[trigger] owed[i]).claim.subject == f ==> owed[i].minimum is Waived)
}
// What one job and one obligation lack.
spec fn concluded(rs: Seq<ValidRecord>, j: Job) -> bool {
    &&& exists|i: int| 0 <= i < rs.len() && job(#[trigger] rs[i]) == j
    &&& forall|i: int, k: int| 0 <= i < rs.len() && 0 <= k < rs.len() && job(#[trigger] rs[i]) == j && job(#[trigger] rs[k]) == j ==> same_evidence(ev(rs[i]), ev(rs[k]))
}
pub open spec fn about(e: Evidence) -> bool { e matches Evidence::Held { cover, .. } ==> something(cover) }
pub open spec fn asks(m: Minimum) -> bool { m matches Minimum::Need { cover, .. } ==> something(cover) }
proof fn lemma_something(c: Coverage)
    ensures something(c) == match c { Coverage::Sampled { n, .. } => n > 0, Coverage::Replayed(runs) => list(runs).len() > 0, _ => true }
{
    match c {
        Coverage::Sampled { n, generator, seed } => if n > 0 { assert(has(c, Point::Draw(generator, seed, 0))); },
        Coverage::Bounded { size, domain } => assert(has(c, Point::Value(domain, 0))),
        Coverage::Replayed(runs) => if list(runs).len() > 0 { assert(has(c, Point::Run(list(runs)[0]))); },
        Coverage::All => assert(has(c, Point::Value(arbitrary(), 0))),
    }
}
proof fn lemma_covers(a: Coverage, b: Coverage)
    requires something(a), something(b)
    ensures covers(a, b) == match (a, b) {
        (Coverage::All, _) => true,
        (Coverage::Sampled { n, generator, seed }, Coverage::Sampled { n: m, generator: g, seed: s }) => generator == g && seed == s && n >= m,
        (Coverage::Bounded { size, domain }, Coverage::Bounded { size: s, domain: d }) => domain == d && size >= s,
        (Coverage::Replayed(runs), Coverage::Replayed(wanted)) => subset(list(wanted), list(runs)),
        _ => false,
    }
{
    lemma_something(a); lemma_something(b);
    match b {
        Coverage::Sampled { n, generator, seed } => { assert(has(b, Point::Draw(generator, seed, 0))); assert(has(b, Point::Draw(generator, seed, n - 1))); },
        Coverage::Bounded { size, domain } => { assert(has(b, Point::Value(domain, 0))); assert(has(b, Point::Value(domain, size as int))); },
        Coverage::Replayed(runs) => {
            assert(has(b, Point::Run(list(runs)[0])));
            assert(forall|r: Hash256| #[trigger] list(runs).contains(r) ==> has(b, Point::Run(r)));
        },
        Coverage::All => { let d: Hash256 = arbitrary(); assert(has(b, Point::Value(d, 0))); assert(has(b, Point::Draw(d, 0, 0))); },
    }
}
proof fn lemma_earlier(a: Hash256, b: Hash256)
    requires earlier(a, b)
    ensures !earlier(b, a), a != b
{
    let i = choose|i: int| differ_at(a, b, i) && #[trigger] a.0@[i] < b.0@[i];
    if earlier(b, a) {
        let k = choose|k: int| differ_at(b, a, k) && #[trigger] b.0@[k] < a.0@[k];
        if i < k { assert(b.0@[i] == a.0@[i]); } else if k < i { assert(a.0@[k] == b.0@[k]); }
    }
}
proof fn lemma_earlier_goes_on(a: Hash256, b: Hash256, c: Hash256)
    requires earlier(a, b), earlier(b, c)
    ensures earlier(a, c)
{
    let i = choose|i: int| differ_at(a, b, i) && #[trigger] a.0@[i] < b.0@[i];
    let k = choose|k: int| differ_at(b, c, k) && #[trigger] b.0@[k] < c.0@[k];
    let m = if i < k { i } else { k };
    assert(b.0@[m] <= c.0@[m] && a.0@[m] <= b.0@[m]);
    assert forall|j: int| 0 <= j < m implies #[trigger] a.0@[j] == c.0@[j] by { assert(b.0@[j] == c.0@[j]); }
    assert(differ_at(a, c, m));
}
/// Two sorted lists with the same members are one list.
proof fn lemma_one_list(a: Seq<Hash256>, b: Seq<Hash256>)
    requires rises(a), rises(b), subset(a, b), subset(b, a)
    ensures a == b
    decreases a.len()
{
    if a.len() == 0 { if b.len() > 0 { assert(b.contains(b[0])); } assert(a =~= b); }
    else {
        let (x, y) = (a.last(), b.last());
        assert(a.contains(x)); let i = choose|i: int| 0 <= i < b.len() && b[i] == x;
        assert(b.contains(y)); let k = choose|k: int| 0 <= k < a.len() && a[k] == y;
        if i < b.len() - 1 { lemma_earlier(x, y); if k < a.len() - 1 { lemma_earlier(y, x); } }
        assert(x == y);
        let (a1, b1) = (a.drop_last(), b.drop_last());
        assert forall|z: Hash256| a1.contains(z) implies b1.contains(z) by {
            let n = choose|n: int| 0 <= n < a1.len() && a1[n] == z; assert(a[n] == z); lemma_earlier(z, x); assert(a.contains(z));
            let m = choose|m: int| 0 <= m < b.len() && b[m] == z; assert(b1[m] == z);
        }
        assert forall|z: Hash256| b1.contains(z) implies a1.contains(z) by {
            let n = choose|n: int| 0 <= n < b1.len() && b1[n] == z; assert(b[n] == z); lemma_earlier(z, x); assert(b.contains(z));
            let m = choose|m: int| 0 <= m < a.len() && a[m] == z; assert(a1[m] == z);
        }
        lemma_one_list(a1, b1);
        assert(a =~= a1.push(x)); assert(b =~= b1.push(x));
    }
}
/// For sorted lists, the comparison of lists is the comparison of what they say.
proof fn lemma_alike(a: Evidence, b: Evidence)
    requires about(a), about(b), sorted(a), sorted(b)
    ensures alike(a, b) == same_evidence(a, b)
{
    if let (Evidence::Held { cover: c, assumes: x, .. }, Evidence::Held { cover: d, assumes: y, .. }) = (a, b) {
        lemma_covers(c, d); lemma_covers(d, c);
        if alike(a, b) {
            lemma_one_list(list(x), list(y));
            if let (Coverage::Replayed(r), Coverage::Replayed(s)) = (c, d) { lemma_one_list(list(r), list(s)); }
        }
    }
}
