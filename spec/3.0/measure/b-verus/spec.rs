// What is taken on trust: nothing checks these against the standard library.
pub mod trust {
use super::*;
use vstd::std_specs::cmp::PartialEqSpec;
/// A text, or a list of bytes, is its members. The library of the verifier speaks of the members only.
pub broadcast axiom fn text_is_its_characters(a: String, b: String)
    ensures #[trigger] a@ == #[trigger] b@ ==> a == b;
pub broadcast axiom fn list_is_its_bytes(a: Vec<u8>, b: Vec<u8>)
    ensures #[trigger] a@ == #[trigger] b@ ==> a == b;
/// The equality of sets, of which the library of the verifier says nothing.
pub broadcast axiom fn equal_sets<T: PartialEq>(a: BTreeSet<T>, b: BTreeSet<T>)
    requires T::obeys_eq_spec(), forall|x: T, y: T| #[trigger] x.eq_spec(&y) == (x == y)
    ensures #[trigger] <BTreeSet<T> as PartialEqSpec>::eq_spec(&a, &b) == (a == b);
pub broadcast axiom fn sets_have_an_equality<T: PartialEq>()
    requires T::obeys_eq_spec()
    ensures #[trigger] <BTreeSet<T> as PartialEqSpec>::obeys_eq_spec();
/// Every set is one that its own functions made. The library of the verifier says it of a set that it saw being made.
pub axiom fn made_by_its_functions<T: Ord>(s: &BTreeSet<T>)
    requires vstd::std_specs::btree::key_obeys_cmp_spec::<T>()
    ensures vstd::std_specs::btree::btree_set_inv(s);
pub assume_specification<T: Ord, A: std::alloc::AllocatorClone>[ BTreeSet::<T, A>::is_subset ](a: &BTreeSet<T, A>, b: &BTreeSet<T, A>) -> (r: bool)
    ensures r == a@.subset_of(b@);
pub assume_specification<T: Ord, A: std::alloc::AllocatorClone>[ BTreeSet::<T, A>::is_superset ](a: &BTreeSet<T, A>, b: &BTreeSet<T, A>) -> (r: bool)
    ensures r == b@.subset_of(a@);
}
/// These follow from the library of the verifier, and from the line above about lists.
pub mod lemmas {
use super::*;
use vstd::std_specs::cmp::PartialEqSpec;
pub broadcast proof fn equal_arrays<const N: usize>(a: [u8; N], b: [u8; N])
    ensures #[trigger] <[u8; N] as PartialEqSpec>::eq_spec(&a, &b) == (a == b)
{ if <[u8; N] as PartialEqSpec>::eq_spec(&a, &b) { assert(a =~= b); } }
pub broadcast proof fn equal_lists(a: Vec<u8>, b: Vec<u8>)
    ensures #[trigger] <Vec<u8> as PartialEqSpec>::eq_spec(&a, &b) == (a == b)
{ broadcast use super::trust::list_is_its_bytes; if <Vec<u8> as PartialEqSpec>::eq_spec(&a, &b) { assert(a@ =~= b@); } }
}
broadcast use {trust::text_is_its_characters, trust::equal_sets, trust::sets_have_an_equality, lemmas::equal_arrays, lemmas::equal_lists};

// What the derived equalities are to mean. The verifier proves it of each.
macro_rules! equality { ($($t:ty)*) => { verus! { $(
impl vstd::std_specs::cmp::PartialEqSpecImpl for $t {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &$t) -> bool { *self == *other }
}
)* } } }
equality! { RunId Hash256 ClaimId Issuer Base Coverage Evidence Minimum Job Purpose Record }

// The statement: `Spec3.Judge`, over the types of the Rust.
pub enum Point { Draw(Hash256, u64, int), Value(Hash256, int), Run(Hash256) }
pub open spec fn has(c: Coverage, p: Point) -> bool {
    match c {
        Coverage::Sampled { n, generator, seed } => p matches Point::Draw(g, s, i) && g == generator && s == seed && 0 <= i < n,
        Coverage::Bounded { size, domain } => p matches Point::Value(d, i) && d == domain && 0 <= i <= size,
        Coverage::Replayed(runs) => p matches Point::Run(r) && runs@.contains(r),
        Coverage::All => true,
    }
}
pub open spec fn covers(a: Coverage, b: Coverage) -> bool { forall|p: Point| has(b, p) ==> has(a, p) }
pub open spec fn something(c: Coverage) -> bool { exists|p: Point| has(c, p) }
pub open spec fn meeting(e: Evidence, m: Minimum) -> bool {
    match (e, m) {
        (Evidence::Held { cover, base, assumes }, Minimum::Need { cover: wanted, bases, assumes: allowed }) =>
            covers(cover, wanted) && bases@.contains(base) && assumes@.subset_of(allowed@),
        _ => false,
    }
}
pub closed spec fn job(r: ValidRecord) -> Job { r.found.record.job }
pub closed spec fn ev(r: ValidRecord) -> Evidence { r.found.record.evidence }
pub open spec fn refutes(r: ValidRecord, c: ClaimId) -> bool { job(r).claim == c && ev(r) is Refuted }
pub open spec fn satisfied(rs: Seq<ValidRecord>, o: Obligation) -> bool {
    &&& forall|i: int| 0 <= i < rs.len() ==> !refutes(#[trigger] rs[i], o.claim)
    &&& o.minimum is Waived || o.minimum is Structural
        || exists|i: int| 0 <= i < rs.len() && job(#[trigger] rs[i]).claim == o.claim && meeting(ev(rs[i]), o.minimum)
}
pub open spec fn judge(owed: Seq<Obligation>, jobs: Seq<Planned>, rs: Seq<ValidRecord>, errors: Seq<RunError>) -> bool {
    &&& errors.len() == 0
    &&& forall|j: int| 0 <= j < jobs.len() ==> exists|i: int| 0 <= i < rs.len() && job(#[trigger] rs[i]) == (#[trigger] jobs[j]).job
    &&& forall|i: int, k: int| 0 <= i < rs.len() && 0 <= k < rs.len() && job(#[trigger] rs[i]) == job(#[trigger] rs[k]) ==> ev(rs[i]) == ev(rs[k])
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
// What one job and one obligation lack.
spec fn concluded(rs: Seq<ValidRecord>, j: Job) -> bool {
    &&& exists|i: int| 0 <= i < rs.len() && job(#[trigger] rs[i]) == j
    &&& forall|i: int, k: int| 0 <= i < rs.len() && 0 <= k < rs.len() && job(#[trigger] rs[i]) == j && job(#[trigger] rs[k]) == j ==> ev(rs[i]) == ev(rs[k])
}
pub open spec fn about(e: Evidence) -> bool { e matches Evidence::Held { cover, .. } ==> something(cover) }
pub open spec fn asks(m: Minimum) -> bool { m matches Minimum::Need { cover, .. } ==> something(cover) }
proof fn lemma_something(c: Coverage)
    ensures something(c) == match c { Coverage::Sampled { n, .. } => n > 0, Coverage::Replayed(runs) => runs@.len() > 0, _ => true }
{
    match c {
        Coverage::Sampled { n, generator, seed } => if n > 0 { assert(has(c, Point::Draw(generator, seed, 0))); },
        Coverage::Bounded { size, domain } => assert(has(c, Point::Value(domain, 0))),
        Coverage::Replayed(runs) => if runs@.len() > 0 { assert(has(c, Point::Run(runs@.choose()))); } else { assert(runs@ =~= Set::empty()); },
        Coverage::All => assert(has(c, Point::Value(arbitrary(), 0))),
    }
}
proof fn lemma_covers(a: Coverage, b: Coverage)
    requires something(a), something(b)
    ensures covers(a, b) == match (a, b) {
        (Coverage::All, _) => true,
        (Coverage::Sampled { n, generator, seed }, Coverage::Sampled { n: m, generator: g, seed: s }) => generator == g && seed == s && n >= m,
        (Coverage::Bounded { size, domain }, Coverage::Bounded { size: s, domain: d }) => domain == d && size >= s,
        (Coverage::Replayed(runs), Coverage::Replayed(wanted)) => wanted@.subset_of(runs@),
        _ => false,
    }
{
    lemma_something(a); lemma_something(b);
    match b {
        Coverage::Sampled { n, generator, seed } => { assert(has(b, Point::Draw(generator, seed, 0))); assert(has(b, Point::Draw(generator, seed, n - 1))); },
        Coverage::Bounded { size, domain } => { assert(has(b, Point::Value(domain, 0))); assert(has(b, Point::Value(domain, size as int))); },
        Coverage::Replayed(runs) => {
            assert(has(b, Point::Run(runs@.choose())));
            assert(forall|r: Hash256| #[trigger] runs@.contains(r) ==> has(b, Point::Run(r)));
        },
        Coverage::All => { let d: Hash256 = arbitrary(); assert(has(b, Point::Value(d, 0))); assert(has(b, Point::Draw(d, 0, 0))); },
    }
}
// The derived order of the bases. The verifier proves the derived functions equal to it, and that it is an order.
pub open spec fn rank(b: Base) -> int {
    match b { Base::Rule => 0, Base::Sampler => 1, Base::Explorer => 2, Base::Replayer => 3, Base::Verifier => 4, Base::Kernel => 5 }
}
pub open spec fn order(a: Base, b: Base) -> core::cmp::Ordering {
    if rank(a) < rank(b) { core::cmp::Ordering::Less } else if rank(a) == rank(b) { core::cmp::Ordering::Equal } else { core::cmp::Ordering::Greater }
}
impl vstd::std_specs::cmp::PartialOrdSpecImpl for Base {
    open spec fn obeys_partial_cmp_spec() -> bool { true }
    open spec fn partial_cmp_spec(&self, other: &Base) -> Option<core::cmp::Ordering> { Some(order(*self, *other)) }
}
impl vstd::std_specs::cmp::OrdSpecImpl for Base {
    open spec fn obeys_cmp_spec() -> bool { true }
    open spec fn cmp_spec(&self, other: &Base) -> core::cmp::Ordering { order(*self, *other) }
}
/// What the library asks of the members of a set.
proof fn lemma_ordered()
    ensures vstd::std_specs::btree::key_obeys_cmp_spec::<Base>(), vstd::std_specs::btree::borrowed_key_ordering_matches::<Base, Base>(),
        vstd::laws_cmp::obeys_cmp_concrete_eq::<Base>(), vstd::laws_cmp::obeys_cmp::<Base>()
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    reveal(vstd::laws_cmp::obeys_cmp_ord); reveal(vstd::laws_cmp::obeys_cmp_partial_ord); reveal(vstd::laws_cmp::obeys_partial_cmp_spec_properties);
    reveal(vstd::laws_eq::obeys_eq_spec_properties); reveal(vstd::laws_cmp::obeys_cmp_concrete_eq);
    assert(vstd::laws_cmp::obeys_cmp::<Base>());
}
