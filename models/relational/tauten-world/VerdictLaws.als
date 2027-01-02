/*
 * V1 to V6 and Q1 of the 3.0 architecture, as it words them, about the function of Verdict.als; and,
 * for each law that fails as worded, the nearest wording that has no counterexample here.
 * `Try` is one call of the function: any obligations, records and errors.
 */
module VerdictLaws
open Verdict

sig Kind, Subject, Err {}
one sig Policy { le: Ev -> Ev } { policyOrder[le] }
sig Try {
  ob: Kind -> Subject -> Ev, ref: Kind -> Subject, shown: Kind -> Subject -> Ev, errs: set Err
} { Subject.(Kind.shown) in Ev - Refuted - Unchecked }

pred isGreen[t: Try] { verdictGreen[t.ob, t.ref, t.shown, t.errs, Policy.le] }
/* "the same claims with minimums higher": every claim of the one has a minimum in the other that is
 * at least as high, and the other way round. */
pred raised[a, b: Try] {
  (a.ob).Ev = (b.ob).Ev
  all k: Kind, s: Subject, m: s.(k.(a.ob)), n: s.(k.(b.ob)) | m -> n in Policy.le
}
pred askable[t: Try] { no (t.ob).Refuted }

assert V1 { all a, b: Try | {
  a.ob = b.ob and a.errs = b.errs and a.ref = b.ref
  all k: Kind, s: Subject, e: s.(k.(a.shown)) | some f: s.(k.(b.shown)) | e -> f in Policy.le
} implies (isGreen[a] implies isGreen[b]) }
assert V2_more_owed { all a, b: Try | {
  a.ob in b.ob and a.ref = b.ref and a.shown = b.shown and a.errs = b.errs
} implies (isGreen[b] implies isGreen[a]) }
assert V2_higher_minimum { all a, b: Try | {
  raised[a, b] and a.ref = b.ref and a.shown = b.shown and a.errs = b.errs
} implies (isGreen[b] implies isGreen[a]) }
assert V2_more_owed_something_owed { all a, b: Try | {
  some a.ob and a.ob in b.ob and a.ref = b.ref and a.shown = b.shown and a.errs = b.errs
} implies (isGreen[b] implies isGreen[a]) }
assert V2_higher_minimum_askable { all a, b: Try | {
  askable[a] and raised[a, b] and a.ref = b.ref and a.shown = b.shown and a.errs = b.errs
} implies (isGreen[b] implies isGreen[a]) }
assert V3 { all t: Try | no t.ob implies not isGreen[t] }
assert V4 { all t: Try, k: Kind, s: Subject | {
  some s.(k.(t.ob)) - Unchecked
  k -> s not in t.ref and no s.(k.(t.shown))
} implies not isGreen[t] }
assert V5 { all a, b: Try, k: Kind, s: Subject | {
  some s.(k.(a.ob)) and b.ob = a.ob and b.ref = a.ref + k -> s and b.shown = a.shown and b.errs = a.errs
} implies not isGreen[b] }
assert V6 { all a, b: Try | {
  a.ob = b.ob and a.ref = b.ref and a.shown = b.shown and a.errs in b.errs
} implies ((isGreen[b] implies isGreen[a]) and (some b.errs implies not isGreen[b])) }
/* Q1: one tree, one set of records, green at a later tier, so green at an earlier one. */
assert Q1 { all low, high: Try | {
  raised[low, high] and low.ref = high.ref and low.shown = high.shown and low.errs = high.errs
} implies (isGreen[high] implies isGreen[low]) }

/* Do the six laws say which function it is? Two other functions, against the laws in the wording
 * that has no counterexample above. `soft` accepts any record that says something good, whatever
 * strength is owed. (A function
 * that is never green keeps all six at sight: each says only when the verdict is not green, or
 * starts from a green.) */
pred soft[t: Try] { no t.errs and some t.ob and no (t.ob).Ev & t.ref
  all k: Kind, s: Subject | some s.(k.(t.ob)) - Unchecked implies some s.(k.(t.shown)) }
assert Soft_keeps_V1 { all a, b: Try | {
  a.ob = b.ob and a.errs = b.errs and a.ref = b.ref
  all k: Kind, s: Subject, e: s.(k.(a.shown)) | some f: s.(k.(b.shown)) | e -> f in Policy.le
} implies (soft[a] implies soft[b]) }
assert Soft_keeps_V2 { all a, b: Try | {
  some a.ob and a.ob in b.ob or askable[a] and raised[a, b]
  a.ref = b.ref and a.shown = b.shown and a.errs = b.errs
} implies (soft[b] implies soft[a]) }
assert Soft_keeps_V3_to_V6 { all t: Try {
  (no t.ob or some t.errs or some (t.ob).Ev & t.ref) implies not soft[t]
  all k: Kind, s: Subject | (some s.(k.(t.ob)) - Unchecked and no s.(k.(t.shown))) implies not soft[t]
} }
assert Q1_askable { all low, high: Try | {
  askable[low] and raised[low, high]
  low.ref = high.ref and low.shown = high.shown and low.errs = high.errs
} implies (isGreen[high] implies isGreen[low]) }

/* Page 4.2: the policy's order on evidence that held for all inputs, each piece with the set of
 * assumptions it was held under. Fewer assumptions is stronger, and the policy ranks one pair:
 * the verifier's set below the proof kernel's. Least preorder with both. */
sig Trusted {}
sig HeldAll { under: set Trusted }
one sig Verifier, ProofKernel extends HeldAll {}
fun orderedAll: HeldAll -> HeldAll {
  *({ a, b: HeldAll | b.under in a.under } + Verifier -> ProofKernel) }
/* The ranking is meant to say: proved stands above verified. Also when both used one more. */
assert Ranking_with_a_shared_assumption { all a, b: HeldAll, x: Trusted | {
  x not in Verifier.under + ProofKernel.under
  a.under = Verifier.under + x and b.under = ProofKernel.under + x
} implies a -> b in orderedAll }

check V1 for 4
check V2_more_owed for 4
check V2_higher_minimum for 4
check V2_more_owed_something_owed for 4
check V2_higher_minimum_askable for 4
check V3 for 4
check V4 for 4
check V5 for 4
check V6 for 4
check Q1 for 4
run Green_possible { some t: Try | isGreen[t] and some t.ob.Proved and some t.ob.Unchecked } for 4
run Waived_but_refuted { some t: Try, k: Kind, s: Subject |
  s.(k.(t.ob)) = Unchecked and k -> s in t.ref and no t.errs and not isGreen[t] } for 4
run Order_is_partial { some disj e, f: held | e -> f not in Policy.le and f -> e not in Policy.le } for 4
check Soft_keeps_V1 for 4
check Soft_keeps_V2 for 4
check Soft_keeps_V3_to_V6 for 4
check Q1_askable for 4
check Ranking_with_a_shared_assumption for 4
run Soft_is_another_function { some t: Try | soft[t] and not isGreen[t] and some t.ob.Proved
  and (Subject.(Kind.(t.shown))) = Stated } for 4
