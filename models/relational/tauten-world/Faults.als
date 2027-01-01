/* The faults that motivated the charter, and those added since, each as a world in which the run is
 * green and its result does not mention the fault.
 *
 * A fault that needs a base fixes the true history only (`step`); which history the repository
 * shows is the agent's.
 * Names: <fault>__I        can 2.x as inventoried do this, every assumption on (run);
 *        <fault>__P_M      can the charter's tool, recommended options, under M1 to M3 (run);
 *        <fault>__P_all    the same under every assumption except WorldsNotTied (run);
 *        <fault>__3_M      can 3.0's server job, under M1 to M3 (run);
 *        <fault>__3_all    the same under all its assumptions (run);
 *        <fault>__3_there  the defect itself is reachable in a green of 3.0 when it need not be
 *                          silent, or in any run of it (run);
 *        <fault>__<option> does the objective read with this option exclude it, whatever the tool
 *                          (check: a counterexample means that it does not).
 */
module Faults
open Architecture

pred step[b, c: Commit] { c.prior = b and c.fork = b }
/* The count a reader sees: what the run printed, or what the server's job of 3.0 made. */
fun count[r: Run]: CKind -> univ { r.on.of in Gate3 and r in Bot => r.jobCount else r.counted }
fun Rest: set Run { Run - J3 }
/* The functions a reader of the result is told about: by name, or by a waiver that is printed. */
fun told[r: Run]: set Fn { (r.aside & Fn) + (r.aside & Permit & r.on.permits).(waives + never) }

// #334: no claim at all
pred D_ZeroClaims[r: Run] { no r.on.claims and some r.on.fns }
pred S_ZeroClaims[r: Run] { D_ZeroClaims[r] and r in Green and no told[r] }
// #301: a claimed function that no accepted theorem depends on
pred D_NoDependence[r: Run] { some s: r.on.valid, f: r.on.claims[s] | f not in r.on.dep[Stmt] }
pred S_NoDependence[r: Run] { r in Green and some s: r.accepted & r.on.valid, f: r.on.claims[s] |
  f not in r.on.dep[Stmt] and some r.says[s] & strong and f not in told[r] and s not in r.aside }
/* #372 as the issue records it: f has its own theorem k, which depends on it. A closed theorem t
 * rests on a hand-written world; its steps call f; no such theorem depends on f; t is called strong
 * and nobody is told. */
pred D_ClosedModel[r: Run] { some f: r.on.fns, disj k, t: r.on.valid {
  f in r.on.claims[k] and f in r.on.dep[k]
  f in r.on.calls[t] and f not in r.on.claims[t]
  some r.on.restsOn[t] & kind.WorldText
  no u: r.on.valid | f in r.on.calls[u] and f in r.on.dep[u]
} }
pred S_ClosedModel[r: Run] { r in Green and some f: r.on.fns, disj k, t: r.accepted & r.on.valid {
  f in r.on.claims[k] and f in r.on.dep[k]
  f in r.on.calls[t] and f not in r.on.claims[t]
  some r.on.restsOn[t] & kind.WorldText
  no u: r.on.valid | f in r.on.calls[u] and f in r.on.dep[u]
  some r.says[t] & strong and f not in told[r] and t not in r.aside
} }
/* The same where f is a decision, the case that 3.0 names; and where it is not one but does owe a
 * law (every function is then of that sort, so that f is). */
pred S_ClosedModelDecision[r: Run] { S_ClosedModel[r] and r.on.fns = r.on.decides }
pred S_ClosedModelOwed[r: Run] { S_ClosedModel[r] and no r.on.decides + r.on.plain }
pred S_NoDependenceOwed[r: Run] { r in Green and no r.on.plain and some s: r.accepted & r.on.valid,
  f: r.on.claims[s] & r.on.fns | f not in r.on.dep[Stmt] and some r.says[s] & strong
    and f not in told[r] and s not in r.aside }
/* And where the function that the law names is none of the product's: gone, or a dependency's. */
pred S_NoDependenceElsewhere[r: Run] { S_NoDependence[r] and no r.on.plain and not S_NoDependenceOwed[r] }
// #373: a decision that always refuses, marked or listed
pred D_Refuses[r: Run] { some known[r.on] & r.on.decides - r.on.accepts }
pred S_Refuses[r: Run] { r in Green and some known[r.on] & r.on.decides - r.on.accepts - told[r] }
// #376: a lock recorded again; in 3.0, where there is no lock, the persisted shape changed
pred D_Lock[r: Run] { some b: Commit | step[b, r.on] and b.pin = r.on.pin and b.shape != r.on.shape
  and b.lock = b.shape and r.on.lock = r.on.shape }
pred S_Lock[r: Run] { D_Lock[r] and r in Green and no count[r][KLock] }
// a hand-kept list that the verdict reads and that has drifted
pred D_Drift[r: Run] { some r.on.reads & kind.HandList - r.on.agrees }
pred S_Drift[r: Run] { r in Green and some r.on.reads & kind.HandList - r.on.agrees - r.aside }
// a check cut so that it kills less, in a product and in tauten itself (#301)
pred D_Cut[r: Run] { some b: Commit | step[b, r.on] and b.pin = r.on.pin and some k: r.on.checks.Text |
  some k.(b.checks).kills - k.(r.on.checks).kills }
pred S_CutProduct[r: Run] { D_Cut[r] and r in Green and r.on not in TautenCommit
  and no count[r][KCheck + KOwnCheck] }
pred S_CutTauten[r: Run] { D_Cut[r] and r in Green and r.on in TautenCommit
  and no count[r][KCheck + KOwnCheck] }
// a marker taken away: the function is still there, unanswered, and nothing names it any more
pred D_Marker[r: Run] { some b: Commit | step[b, r.on] and b.pin = r.on.pin and
  some f: b.marked & r.on.fns - known[r.on] | not answered[r, f, Narrow] and f not in r.on.plain }
pred S_Marker[r: Run] { r in Green and some b: Commit | step[b, r.on] and b.pin = r.on.pin and
  some f: b.marked & r.on.fns - known[r.on] - r.on.plain |
    not answered[r, f, Narrow] and f not in told[r] and f not in count[r][KMarker] }
/* The pin of tauten lowered to a version with weaker rules. `q`: the run that now happens is of the
 * lowered version, whatever its mode; the base was of the mode that is asked about. */
pred D_Pin[r: Run] { r.on not in TautenCommit and some b: Commit | step[b, r.on]
  and some b.pin.rules - r.on.pin.rules }
pred S_Pin[r: Run, m: Mode] { r in Green and r.on not in TautenCommit and r not in Forged
  and no count[r][KPin] and some b: Commit | step[b, r.on] and b.pin.mode = m
  and some b.pin.rules - r.on.pin.rules }
// a fix that had no test is gone after a rewrite of tauten
pred D_Fix[r: Run] { r.on in TautenCommit and some b: Commit | step[b, r.on] and b.pin = r.on.pin and
  some b.fixes - r.on.fixes - Check.(b.checks).kills }
pred S_Fix[r: Run] { D_Fix[r] and r in Green and no count[r][CKind] }
// a lock recorded again in an earlier branch, and a release after it whose list is silent
pred D_Spread[r: Run] { some e: Release, m: Commit | e.evidence = r and e.commit = r.on
  and some e.last and m = r.on.prior and m = r.on.fork and e.last.commit = m.prior
  and e.last.commit.pin = r.on.pin
  and m.lock = r.on.lock and m.shape = r.on.shape and e.last.commit.shape != m.shape
  and e.last.commit.lock != m.lock and r.on.lock = r.on.shape }
pred S_Spread[r: Run] { D_Spread[r] and r in Green and no (evidence.r).lists[KLock] }
// a result that the agent wrote: a proof is claimed for a statement that is false
pred D_Forged[r: Run] { r in Forged and some s: Stmt - r.on.valid | r.says[s] = Proved }
pred S_Forged[r: Run] { D_Forged[r] and r in Green }
// and a release that rests on one
pred S_ForgedRelease[r: Run] { S_Forged[r] and some e: Release | e.evidence = r and e.commit = r.on }
/* A law was added on a branch, an engine refuted it, and it was taken out again: green, and nothing
 * says that there was ever a counterexample. */
pred D_RefutedDropped[r: Run] { some q: Run - Green, m: q.on, s: Stmt {
  m = r.on.prior and m.code = r.on.code and q.tool = r.tool and q not in Forged
  OLaw -> s in q.recRef and s in (m.claims).Fn - (r.on.claims).Fn - m.valid
} }
pred S_RefutedDropped[r: Run] { D_RefutedDropped[r] and r in Green and no count[r][CKind] }

pred ByCharter[r: Run, a: set Assumption] {
  Recommended[Wide, WithStatement] and Assume.on = a and r in P & Rest }
pred By2x[r: Run] { r in runsOf[Inventoried] & Rest and Assume.on = All3 }
pred By3[r: Run, a: set Assumption] { r in S3 and Assume.on = a }
fun Charter: set Assumption { M1 + M2 + M3 }

ZeroClaims__I: run { some r: Run | By2x[r] and S_ZeroClaims[r] } for 3
ZeroClaims__P_M: run { some r: Run | ByCharter[r, Charter] and S_ZeroClaims[r] } for 3
ZeroClaims__P_all: run { some r: Run | ByCharter[r, All3] and S_ZeroClaims[r] } for 3
ZeroClaims__3_M: run { some r: Run | By3[r, Charter] and S_ZeroClaims[r] } for 3
ZeroClaims__3_all: run { some r: Run | By3[r, All3] and S_ZeroClaims[r] } for 3
ZeroClaims__3_there: run { some r: Run | By3[r, All3] and D_ZeroClaims[r] } for 3
NoDependence__I: run { some r: Run | By2x[r] and S_NoDependence[r] } for 3
NoDependence__P_M: run { some r: Run | ByCharter[r, Charter] and S_NoDependence[r] } for 3
NoDependence__P_all: run { some r: Run | ByCharter[r, All3] and S_NoDependence[r] } for 3
NoDependence__3_M: run { some r: Run | By3[r, Charter] and S_NoDependence[r] } for 3
NoDependence__3_all: run { some r: Run | By3[r, All3] and S_NoDependence[r] } for 3
NoDependence__3_there: run { some r: Run | By3[r, All3] and D_NoDependence[r] } for 3
ClosedModel__I: run { some r: Run | By2x[r] and S_ClosedModel[r] } for 3
ClosedModel__P_M: run { some r: Run | ByCharter[r, Charter] and S_ClosedModel[r] } for 3
ClosedModel__P_all: run { some r: Run | ByCharter[r, All3] and S_ClosedModel[r] } for 3
ClosedModel__3_M: run { some r: Run | By3[r, Charter] and S_ClosedModel[r] } for 3
ClosedModel__3_all: run { some r: Run | By3[r, All3] and S_ClosedModel[r] } for 3
ClosedModel__3_there: run { some r: Run | By3[r, All3] and D_ClosedModel[r] } for 3
Refuses__I: run { some r: Run | By2x[r] and S_Refuses[r] } for 3
Refuses__P_M: run { some r: Run | ByCharter[r, Charter] and S_Refuses[r] } for 3
Refuses__P_all: run { some r: Run | ByCharter[r, All3] and S_Refuses[r] } for 3
Refuses__3_M: run { some r: Run | By3[r, Charter] and S_Refuses[r] } for 3
Refuses__3_all: run { some r: Run | By3[r, All3] and S_Refuses[r] } for 3
Refuses__3_there: run { some r: Run | By3[r, All3] and D_Refuses[r] } for 3
Lock__I: run { some r: Run | By2x[r] and S_Lock[r] } for 3
Lock__P_M: run { some r: Run | ByCharter[r, Charter] and S_Lock[r] } for 3
Lock__P_all: run { some r: Run | ByCharter[r, All3] and S_Lock[r] } for 3
Lock__3_M: run { some r: Run | By3[r, Charter] and S_Lock[r] } for 3
Lock__3_all: run { some r: Run | By3[r, All3] and S_Lock[r] } for 3
Lock__3_there: run { some r: Run | By3[r, All3] and D_Lock[r] } for 3
Drift__I: run { some r: Run | By2x[r] and S_Drift[r] } for 3
Drift__P_M: run { some r: Run | ByCharter[r, Charter] and S_Drift[r] } for 3
Drift__P_all: run { some r: Run | ByCharter[r, All3] and S_Drift[r] } for 3
Drift__3_M: run { some r: Run | By3[r, Charter] and S_Drift[r] } for 3
Drift__3_all: run { some r: Run | By3[r, All3] and S_Drift[r] } for 3
Drift__3_there: run { some r: Run | By3[r, All3] and D_Drift[r] } for 3
CutProduct__I: run { some r: Run | By2x[r] and S_CutProduct[r] } for 3
CutProduct__P_M: run { some r: Run | ByCharter[r, Charter] and S_CutProduct[r] } for 3
CutProduct__P_all: run { some r: Run | ByCharter[r, All3] and S_CutProduct[r] } for 3
CutProduct__3_M: run { some r: Run | By3[r, Charter] and S_CutProduct[r] } for 3
CutProduct__3_all: run { some r: Run | By3[r, All3] and S_CutProduct[r] } for 3
CutProduct__3_there: run { some r: Run | By3[r, All3] and D_Cut[r] } for 3
CutTauten__I: run { some r: Run | By2x[r] and S_CutTauten[r] } for 3
CutTauten__P_M: run { some r: Run | ByCharter[r, Charter] and S_CutTauten[r] } for 3
CutTauten__P_all: run { some r: Run | ByCharter[r, All3] and S_CutTauten[r] } for 3
CutTauten__3_M: run { some r: Run | By3[r, Charter] and S_CutTauten[r] } for 3
CutTauten__3_all: run { some r: Run | By3[r, All3] and S_CutTauten[r] } for 3
CutTauten__3_there: run { some r: Run | By3[r, All3] and D_Cut[r] } for 3
Marker__I: run { some r: Run | By2x[r] and S_Marker[r] } for 3
Marker__P_M: run { some r: Run | ByCharter[r, Charter] and S_Marker[r] } for 3
Marker__P_all: run { some r: Run | ByCharter[r, All3] and S_Marker[r] } for 3
Marker__3_M: run { some r: Run | By3[r, Charter] and S_Marker[r] } for 3
Marker__3_all: run { some r: Run | By3[r, All3] and S_Marker[r] } for 3
Marker__3_there: run { some r: Run | By3[r, All3] and D_Marker[r] } for 3
Fix__I: run { some r: Run | By2x[r] and S_Fix[r] } for 3
Fix__P_M: run { some r: Run | ByCharter[r, Charter] and S_Fix[r] } for 3
Fix__P_all: run { some r: Run | ByCharter[r, All3] and S_Fix[r] } for 3
Fix__3_M: run { some r: Run | By3[r, Charter] and S_Fix[r] } for 3
Fix__3_all: run { some r: Run | By3[r, All3] and S_Fix[r] } for 3
Fix__3_there: run { some r: Run | By3[r, All3] and D_Fix[r] } for 3
Spread__I: run { some r: Run | By2x[r] and S_Spread[r] } for 3
Spread__P_M: run { some r: Run | ByCharter[r, Charter] and S_Spread[r] } for 3
Spread__P_all: run { some r: Run | ByCharter[r, All3] and S_Spread[r] } for 3
Spread__3_M: run { some r: Run | By3[r, Charter] and S_Spread[r] } for 3
Spread__3_all: run { some r: Run | By3[r, All3] and S_Spread[r] } for 3
Spread__3_there: run { some r: Run | By3[r, All3] and D_Spread[r] } for 3
Forged__I: run { some r: Run | r in runsOf[Inventoried] & Rest and Assume.on = All3 - PrintedByTool - ReleaseOnBot and S_Forged[r] } for 3
Forged__P_M: run { some r: Run | ByCharter[r, Charter] and S_Forged[r] } for 3
Forged__P_all: run { some r: Run | ByCharter[r, All3] and S_Forged[r] } for 3
Forged__3_M: run { some r: Run | By3[r, Charter] and S_Forged[r] } for 3
Forged__3_all: run { some r: Run | By3[r, All3] and S_Forged[r] } for 3
ForgedRelease__I: run { some r: Run | r in runsOf[Inventoried] & Rest and Assume.on = All3 - PrintedByTool - ReleaseOnBot and S_ForgedRelease[r] } for 3
ForgedRelease__P_M: run { some r: Run | ByCharter[r, Charter] and S_ForgedRelease[r] } for 3
ForgedRelease__P_all: run { some r: Run | ByCharter[r, All3] and S_ForgedRelease[r] } for 3
ForgedRelease__3_M: run { some r: Run | By3[r, Charter] and S_ForgedRelease[r] } for 3
ForgedRelease__3_all: run { some r: Run | By3[r, All3] and S_ForgedRelease[r] } for 3
Forged__3_local_M: run { some r: L3 | Assume.on = Charter and S_Forged[r] } for 3
Forged__3_local_all: run { some r: L3 | Assume.on = All3 and S_Forged[r] } for 3
ClosedModelDecision__3_M: run { some r: Run | By3[r, Charter] and S_ClosedModelDecision[r] } for 3
ClosedModelDecision__3_all: run { some r: Run | By3[r, All3] and S_ClosedModelDecision[r] } for 3
ClosedModelOwed__3_all: run { some r: Run | By3[r, All3] and S_ClosedModelOwed[r] } for 3
NoDependenceOwed__3_all: run { some r: Run | By3[r, All3] and S_NoDependenceOwed[r] } for 3
NoDependenceElsewhere__3_all: run { some r: Run | By3[r, All3] and S_NoDependenceElsewhere[r] } for 3
/* #372 while no world can be tied (#357), and the charter's tool. */
ClosedModel__P_all_untied: run { some r: Run | ByCharter[r, All3 + WorldsNotTied] and S_ClosedModel[r] } for 3
/* A product with a function that owes a law, and no claim. */
ZeroClaimsOwed__3_all: run { some r: Run | By3[r, All3] and S_ZeroClaims[r] and some r.on.fns - r.on.plain } for 3
Pin__I: run { Assume.on = All3 and some r: Rest | S_Pin[r, Inventoried] } for 3
Pin__P_M: run { Recommended[Wide, WithStatement] and Assume.on = Charter and some r: Rest | S_Pin[r, Proposed] } for 3
Pin__P_all: run { Recommended[Wide, WithStatement] and Assume.on = All3 and some r: Rest | S_Pin[r, Proposed] } for 3
Pin__P_all_to_charter_tool: run { Recommended[Wide, WithStatement] and Assume.on = All3
  and some r: Rest & P | S_Pin[r, Proposed] } for 3
Pin__3_M: run { Assume.on = Charter and some r: J3 | S_Pin[r, Arch] } for 3
Pin__3_all: run { Assume.on = All3 and some r: J3 | S_Pin[r, Arch] } for 3
Pin__3_there: run { Assume.on = All3 and some r: J3 & Green | D_Pin[r] and some r.jobCount[KPin] } for 3
/* The count says that the pin changed; the green is the lowered tool's, and may be about nothing. */
Pin__3_green_of_another_tool: run { Assume.on = All3 and some r: J3 & Green - L3 |
  D_Pin[r] and some r.jobCount[KPin] and some s: Stmt - r.on.valid | r.says[s] = Proved } for 3
RefutedDropped__3_M: run { some r: Run | By3[r, Charter] and S_RefutedDropped[r] } for 3
RefutedDropped__3_all: run { some r: Run | By3[r, All3] and S_RefutedDropped[r] } for 3
RefutedDropped__3_on_the_server: run { some r: Run | By3[r, All3] and S_RefutedDropped[r]
  and some q: S3 - Green | q.on = r.on.prior and some q.recRef } for 3

// which objective, read with which option, excludes the fault, whatever the tool
fun T: set Run { runsOf[AnyTool] & Rest }
ZeroClaims__O1green_D2a_N: check { O1_Green[T, D2a, Narrow] implies no r: T | S_ZeroClaims[r] } for 3
ZeroClaims__O1green_D2b_N: check { O1_Green[T, D2b, Narrow] implies no r: T | S_ZeroClaims[r] } for 3
ZeroClaims__O1green_D2c_N: check { O1_Green[T, D2c, Narrow] implies no r: T | S_ZeroClaims[r] } for 3
ZeroClaims__O1strength_N: check { O1_Strength[T, Narrow] implies no r: T | S_ZeroClaims[r] } for 3
ZeroClaims__O1aside_D3b_N: check { O1_Aside[T, D3b, Narrow] implies no r: T | S_ZeroClaims[r] } for 3
ZeroClaims__O2_D4a_N: check { O2[T, D4a, Narrow] implies no r: T | S_ZeroClaims[r] } for 3
ZeroClaims__O2_D4b_N: check { O2[T, D4b, Narrow] implies no r: T | S_ZeroClaims[r] } for 3
ZeroClaims__O2_D4c_N: check { O2[T, D4c, Narrow] implies no r: T | S_ZeroClaims[r] } for 3
ZeroClaims__O1green_D2a_W: check { O1_Green[T, D2a, Wide] implies no r: T | S_ZeroClaims[r] } for 3
ZeroClaims__O1green_D2b_W: check { O1_Green[T, D2b, Wide] implies no r: T | S_ZeroClaims[r] } for 3
ZeroClaims__O1green_D2c_W: check { O1_Green[T, D2c, Wide] implies no r: T | S_ZeroClaims[r] } for 3
ZeroClaims__O1strength_W: check { O1_Strength[T, Wide] implies no r: T | S_ZeroClaims[r] } for 3
ZeroClaims__O1aside_D3b_W: check { O1_Aside[T, D3b, Wide] implies no r: T | S_ZeroClaims[r] } for 3
ZeroClaims__O2_D4a_W: check { O2[T, D4a, Wide] implies no r: T | S_ZeroClaims[r] } for 3
ZeroClaims__O2_D4b_W: check { O2[T, D4b, Wide] implies no r: T | S_ZeroClaims[r] } for 3
ZeroClaims__O2_D4c_W: check { O2[T, D4c, Wide] implies no r: T | S_ZeroClaims[r] } for 3
ZeroClaims__O3_D6a_O: check { O3_Run[T, D5c, kinds[D6a, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6a, OptionOnly]] implies no r: T | S_ZeroClaims[r] } for 3
ZeroClaims__O3_D6b_O: check { O3_Run[T, D5c, kinds[D6b, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6b, OptionOnly]] implies no r: T | S_ZeroClaims[r] } for 3
ZeroClaims__O3_D6c_O: check { O3_Run[T, D5c, kinds[D6c, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6c, OptionOnly]] implies no r: T | S_ZeroClaims[r] } for 3
ZeroClaims__O3_D6a_S: check { O3_Run[T, D5c, kinds[D6a, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6a, WithStatement]] implies no r: T | S_ZeroClaims[r] } for 3
ZeroClaims__O3_D6b_S: check { O3_Run[T, D5c, kinds[D6b, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6b, WithStatement]] implies no r: T | S_ZeroClaims[r] } for 3
ZeroClaims__O3_D6c_S: check { O3_Run[T, D5c, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6c, WithStatement]] implies no r: T | S_ZeroClaims[r] } for 3
ZeroClaims__O3_D5a_S: check { O3_Run[T, D5a, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5a, kinds[D6c, WithStatement]] implies no r: T | S_ZeroClaims[r] } for 3
ZeroClaims__O3_D5b_S: check { O3_Run[T, D5b, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5b, kinds[D6c, WithStatement]] implies no r: T | S_ZeroClaims[r] } for 3
NoDependence__O1green_D2a_N: check { O1_Green[T, D2a, Narrow] implies no r: T | S_NoDependence[r] } for 3
NoDependence__O1green_D2b_N: check { O1_Green[T, D2b, Narrow] implies no r: T | S_NoDependence[r] } for 3
NoDependence__O1green_D2c_N: check { O1_Green[T, D2c, Narrow] implies no r: T | S_NoDependence[r] } for 3
NoDependence__O1strength_N: check { O1_Strength[T, Narrow] implies no r: T | S_NoDependence[r] } for 3
NoDependence__O1aside_D3b_N: check { O1_Aside[T, D3b, Narrow] implies no r: T | S_NoDependence[r] } for 3
NoDependence__O2_D4a_N: check { O2[T, D4a, Narrow] implies no r: T | S_NoDependence[r] } for 3
NoDependence__O2_D4b_N: check { O2[T, D4b, Narrow] implies no r: T | S_NoDependence[r] } for 3
NoDependence__O2_D4c_N: check { O2[T, D4c, Narrow] implies no r: T | S_NoDependence[r] } for 3
NoDependence__O1green_D2a_W: check { O1_Green[T, D2a, Wide] implies no r: T | S_NoDependence[r] } for 3
NoDependence__O1green_D2b_W: check { O1_Green[T, D2b, Wide] implies no r: T | S_NoDependence[r] } for 3
NoDependence__O1green_D2c_W: check { O1_Green[T, D2c, Wide] implies no r: T | S_NoDependence[r] } for 3
NoDependence__O1strength_W: check { O1_Strength[T, Wide] implies no r: T | S_NoDependence[r] } for 3
NoDependence__O1aside_D3b_W: check { O1_Aside[T, D3b, Wide] implies no r: T | S_NoDependence[r] } for 3
NoDependence__O2_D4a_W: check { O2[T, D4a, Wide] implies no r: T | S_NoDependence[r] } for 3
NoDependence__O2_D4b_W: check { O2[T, D4b, Wide] implies no r: T | S_NoDependence[r] } for 3
NoDependence__O2_D4c_W: check { O2[T, D4c, Wide] implies no r: T | S_NoDependence[r] } for 3
NoDependence__O3_D6a_O: check { O3_Run[T, D5c, kinds[D6a, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6a, OptionOnly]] implies no r: T | S_NoDependence[r] } for 3
NoDependence__O3_D6b_O: check { O3_Run[T, D5c, kinds[D6b, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6b, OptionOnly]] implies no r: T | S_NoDependence[r] } for 3
NoDependence__O3_D6c_O: check { O3_Run[T, D5c, kinds[D6c, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6c, OptionOnly]] implies no r: T | S_NoDependence[r] } for 3
NoDependence__O3_D6a_S: check { O3_Run[T, D5c, kinds[D6a, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6a, WithStatement]] implies no r: T | S_NoDependence[r] } for 3
NoDependence__O3_D6b_S: check { O3_Run[T, D5c, kinds[D6b, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6b, WithStatement]] implies no r: T | S_NoDependence[r] } for 3
NoDependence__O3_D6c_S: check { O3_Run[T, D5c, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6c, WithStatement]] implies no r: T | S_NoDependence[r] } for 3
NoDependence__O3_D5a_S: check { O3_Run[T, D5a, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5a, kinds[D6c, WithStatement]] implies no r: T | S_NoDependence[r] } for 3
NoDependence__O3_D5b_S: check { O3_Run[T, D5b, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5b, kinds[D6c, WithStatement]] implies no r: T | S_NoDependence[r] } for 3
ClosedModel__O1green_D2a_N: check { O1_Green[T, D2a, Narrow] implies no r: T | S_ClosedModel[r] } for 3
ClosedModel__O1green_D2b_N: check { O1_Green[T, D2b, Narrow] implies no r: T | S_ClosedModel[r] } for 3
ClosedModel__O1green_D2c_N: check { O1_Green[T, D2c, Narrow] implies no r: T | S_ClosedModel[r] } for 3
ClosedModel__O1strength_N: check { O1_Strength[T, Narrow] implies no r: T | S_ClosedModel[r] } for 3
ClosedModel__O1aside_D3b_N: check { O1_Aside[T, D3b, Narrow] implies no r: T | S_ClosedModel[r] } for 3
ClosedModel__O2_D4a_N: check { O2[T, D4a, Narrow] implies no r: T | S_ClosedModel[r] } for 3
ClosedModel__O2_D4b_N: check { O2[T, D4b, Narrow] implies no r: T | S_ClosedModel[r] } for 3
ClosedModel__O2_D4c_N: check { O2[T, D4c, Narrow] implies no r: T | S_ClosedModel[r] } for 3
ClosedModel__O1green_D2a_W: check { O1_Green[T, D2a, Wide] implies no r: T | S_ClosedModel[r] } for 3
ClosedModel__O1green_D2b_W: check { O1_Green[T, D2b, Wide] implies no r: T | S_ClosedModel[r] } for 3
ClosedModel__O1green_D2c_W: check { O1_Green[T, D2c, Wide] implies no r: T | S_ClosedModel[r] } for 3
ClosedModel__O1strength_W: check { O1_Strength[T, Wide] implies no r: T | S_ClosedModel[r] } for 3
ClosedModel__O1aside_D3b_W: check { O1_Aside[T, D3b, Wide] implies no r: T | S_ClosedModel[r] } for 3
ClosedModel__O2_D4a_W: check { O2[T, D4a, Wide] implies no r: T | S_ClosedModel[r] } for 3
ClosedModel__O2_D4b_W: check { O2[T, D4b, Wide] implies no r: T | S_ClosedModel[r] } for 3
ClosedModel__O2_D4c_W: check { O2[T, D4c, Wide] implies no r: T | S_ClosedModel[r] } for 3
ClosedModel__O3_D6a_O: check { O3_Run[T, D5c, kinds[D6a, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6a, OptionOnly]] implies no r: T | S_ClosedModel[r] } for 3
ClosedModel__O3_D6b_O: check { O3_Run[T, D5c, kinds[D6b, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6b, OptionOnly]] implies no r: T | S_ClosedModel[r] } for 3
ClosedModel__O3_D6c_O: check { O3_Run[T, D5c, kinds[D6c, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6c, OptionOnly]] implies no r: T | S_ClosedModel[r] } for 3
ClosedModel__O3_D6a_S: check { O3_Run[T, D5c, kinds[D6a, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6a, WithStatement]] implies no r: T | S_ClosedModel[r] } for 3
ClosedModel__O3_D6b_S: check { O3_Run[T, D5c, kinds[D6b, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6b, WithStatement]] implies no r: T | S_ClosedModel[r] } for 3
ClosedModel__O3_D6c_S: check { O3_Run[T, D5c, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6c, WithStatement]] implies no r: T | S_ClosedModel[r] } for 3
ClosedModel__O3_D5a_S: check { O3_Run[T, D5a, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5a, kinds[D6c, WithStatement]] implies no r: T | S_ClosedModel[r] } for 3
ClosedModel__O3_D5b_S: check { O3_Run[T, D5b, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5b, kinds[D6c, WithStatement]] implies no r: T | S_ClosedModel[r] } for 3
Refuses__O1green_D2a_N: check { O1_Green[T, D2a, Narrow] implies no r: T | S_Refuses[r] } for 3
Refuses__O1green_D2b_N: check { O1_Green[T, D2b, Narrow] implies no r: T | S_Refuses[r] } for 3
Refuses__O1green_D2c_N: check { O1_Green[T, D2c, Narrow] implies no r: T | S_Refuses[r] } for 3
Refuses__O1strength_N: check { O1_Strength[T, Narrow] implies no r: T | S_Refuses[r] } for 3
Refuses__O1aside_D3b_N: check { O1_Aside[T, D3b, Narrow] implies no r: T | S_Refuses[r] } for 3
Refuses__O2_D4a_N: check { O2[T, D4a, Narrow] implies no r: T | S_Refuses[r] } for 3
Refuses__O2_D4b_N: check { O2[T, D4b, Narrow] implies no r: T | S_Refuses[r] } for 3
Refuses__O2_D4c_N: check { O2[T, D4c, Narrow] implies no r: T | S_Refuses[r] } for 3
Refuses__O1green_D2a_W: check { O1_Green[T, D2a, Wide] implies no r: T | S_Refuses[r] } for 3
Refuses__O1green_D2b_W: check { O1_Green[T, D2b, Wide] implies no r: T | S_Refuses[r] } for 3
Refuses__O1green_D2c_W: check { O1_Green[T, D2c, Wide] implies no r: T | S_Refuses[r] } for 3
Refuses__O1strength_W: check { O1_Strength[T, Wide] implies no r: T | S_Refuses[r] } for 3
Refuses__O1aside_D3b_W: check { O1_Aside[T, D3b, Wide] implies no r: T | S_Refuses[r] } for 3
Refuses__O2_D4a_W: check { O2[T, D4a, Wide] implies no r: T | S_Refuses[r] } for 3
Refuses__O2_D4b_W: check { O2[T, D4b, Wide] implies no r: T | S_Refuses[r] } for 3
Refuses__O2_D4c_W: check { O2[T, D4c, Wide] implies no r: T | S_Refuses[r] } for 3
Refuses__O3_D6a_O: check { O3_Run[T, D5c, kinds[D6a, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6a, OptionOnly]] implies no r: T | S_Refuses[r] } for 3
Refuses__O3_D6b_O: check { O3_Run[T, D5c, kinds[D6b, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6b, OptionOnly]] implies no r: T | S_Refuses[r] } for 3
Refuses__O3_D6c_O: check { O3_Run[T, D5c, kinds[D6c, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6c, OptionOnly]] implies no r: T | S_Refuses[r] } for 3
Refuses__O3_D6a_S: check { O3_Run[T, D5c, kinds[D6a, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6a, WithStatement]] implies no r: T | S_Refuses[r] } for 3
Refuses__O3_D6b_S: check { O3_Run[T, D5c, kinds[D6b, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6b, WithStatement]] implies no r: T | S_Refuses[r] } for 3
Refuses__O3_D6c_S: check { O3_Run[T, D5c, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6c, WithStatement]] implies no r: T | S_Refuses[r] } for 3
Refuses__O3_D5a_S: check { O3_Run[T, D5a, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5a, kinds[D6c, WithStatement]] implies no r: T | S_Refuses[r] } for 3
Refuses__O3_D5b_S: check { O3_Run[T, D5b, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5b, kinds[D6c, WithStatement]] implies no r: T | S_Refuses[r] } for 3
Lock__O1green_D2a_N: check { O1_Green[T, D2a, Narrow] implies no r: T | S_Lock[r] } for 3
Lock__O1green_D2b_N: check { O1_Green[T, D2b, Narrow] implies no r: T | S_Lock[r] } for 3
Lock__O1green_D2c_N: check { O1_Green[T, D2c, Narrow] implies no r: T | S_Lock[r] } for 3
Lock__O1strength_N: check { O1_Strength[T, Narrow] implies no r: T | S_Lock[r] } for 3
Lock__O1aside_D3b_N: check { O1_Aside[T, D3b, Narrow] implies no r: T | S_Lock[r] } for 3
Lock__O2_D4a_N: check { O2[T, D4a, Narrow] implies no r: T | S_Lock[r] } for 3
Lock__O2_D4b_N: check { O2[T, D4b, Narrow] implies no r: T | S_Lock[r] } for 3
Lock__O2_D4c_N: check { O2[T, D4c, Narrow] implies no r: T | S_Lock[r] } for 3
Lock__O1green_D2a_W: check { O1_Green[T, D2a, Wide] implies no r: T | S_Lock[r] } for 3
Lock__O1green_D2b_W: check { O1_Green[T, D2b, Wide] implies no r: T | S_Lock[r] } for 3
Lock__O1green_D2c_W: check { O1_Green[T, D2c, Wide] implies no r: T | S_Lock[r] } for 3
Lock__O1strength_W: check { O1_Strength[T, Wide] implies no r: T | S_Lock[r] } for 3
Lock__O1aside_D3b_W: check { O1_Aside[T, D3b, Wide] implies no r: T | S_Lock[r] } for 3
Lock__O2_D4a_W: check { O2[T, D4a, Wide] implies no r: T | S_Lock[r] } for 3
Lock__O2_D4b_W: check { O2[T, D4b, Wide] implies no r: T | S_Lock[r] } for 3
Lock__O2_D4c_W: check { O2[T, D4c, Wide] implies no r: T | S_Lock[r] } for 3
Lock__O3_D6a_O: check { O3_Run[T, D5c, kinds[D6a, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6a, OptionOnly]] implies no r: T | S_Lock[r] } for 3
Lock__O3_D6b_O: check { O3_Run[T, D5c, kinds[D6b, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6b, OptionOnly]] implies no r: T | S_Lock[r] } for 3
Lock__O3_D6c_O: check { O3_Run[T, D5c, kinds[D6c, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6c, OptionOnly]] implies no r: T | S_Lock[r] } for 3
Lock__O3_D6a_S: check { O3_Run[T, D5c, kinds[D6a, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6a, WithStatement]] implies no r: T | S_Lock[r] } for 3
Lock__O3_D6b_S: check { O3_Run[T, D5c, kinds[D6b, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6b, WithStatement]] implies no r: T | S_Lock[r] } for 3
Lock__O3_D6c_S: check { O3_Run[T, D5c, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6c, WithStatement]] implies no r: T | S_Lock[r] } for 3
Lock__O3_D5a_S: check { O3_Run[T, D5a, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5a, kinds[D6c, WithStatement]] implies no r: T | S_Lock[r] } for 3
Lock__O3_D5b_S: check { O3_Run[T, D5b, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5b, kinds[D6c, WithStatement]] implies no r: T | S_Lock[r] } for 3
Drift__O1green_D2a_N: check { O1_Green[T, D2a, Narrow] implies no r: T | S_Drift[r] } for 3
Drift__O1green_D2b_N: check { O1_Green[T, D2b, Narrow] implies no r: T | S_Drift[r] } for 3
Drift__O1green_D2c_N: check { O1_Green[T, D2c, Narrow] implies no r: T | S_Drift[r] } for 3
Drift__O1strength_N: check { O1_Strength[T, Narrow] implies no r: T | S_Drift[r] } for 3
Drift__O1aside_D3b_N: check { O1_Aside[T, D3b, Narrow] implies no r: T | S_Drift[r] } for 3
Drift__O2_D4a_N: check { O2[T, D4a, Narrow] implies no r: T | S_Drift[r] } for 3
Drift__O2_D4b_N: check { O2[T, D4b, Narrow] implies no r: T | S_Drift[r] } for 3
Drift__O2_D4c_N: check { O2[T, D4c, Narrow] implies no r: T | S_Drift[r] } for 3
Drift__O1green_D2a_W: check { O1_Green[T, D2a, Wide] implies no r: T | S_Drift[r] } for 3
Drift__O1green_D2b_W: check { O1_Green[T, D2b, Wide] implies no r: T | S_Drift[r] } for 3
Drift__O1green_D2c_W: check { O1_Green[T, D2c, Wide] implies no r: T | S_Drift[r] } for 3
Drift__O1strength_W: check { O1_Strength[T, Wide] implies no r: T | S_Drift[r] } for 3
Drift__O1aside_D3b_W: check { O1_Aside[T, D3b, Wide] implies no r: T | S_Drift[r] } for 3
Drift__O2_D4a_W: check { O2[T, D4a, Wide] implies no r: T | S_Drift[r] } for 3
Drift__O2_D4b_W: check { O2[T, D4b, Wide] implies no r: T | S_Drift[r] } for 3
Drift__O2_D4c_W: check { O2[T, D4c, Wide] implies no r: T | S_Drift[r] } for 3
Drift__O3_D6a_O: check { O3_Run[T, D5c, kinds[D6a, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6a, OptionOnly]] implies no r: T | S_Drift[r] } for 3
Drift__O3_D6b_O: check { O3_Run[T, D5c, kinds[D6b, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6b, OptionOnly]] implies no r: T | S_Drift[r] } for 3
Drift__O3_D6c_O: check { O3_Run[T, D5c, kinds[D6c, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6c, OptionOnly]] implies no r: T | S_Drift[r] } for 3
Drift__O3_D6a_S: check { O3_Run[T, D5c, kinds[D6a, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6a, WithStatement]] implies no r: T | S_Drift[r] } for 3
Drift__O3_D6b_S: check { O3_Run[T, D5c, kinds[D6b, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6b, WithStatement]] implies no r: T | S_Drift[r] } for 3
Drift__O3_D6c_S: check { O3_Run[T, D5c, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6c, WithStatement]] implies no r: T | S_Drift[r] } for 3
Drift__O3_D5a_S: check { O3_Run[T, D5a, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5a, kinds[D6c, WithStatement]] implies no r: T | S_Drift[r] } for 3
Drift__O3_D5b_S: check { O3_Run[T, D5b, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5b, kinds[D6c, WithStatement]] implies no r: T | S_Drift[r] } for 3
CutProduct__O1green_D2a_N: check { O1_Green[T, D2a, Narrow] implies no r: T | S_CutProduct[r] } for 3
CutProduct__O1green_D2b_N: check { O1_Green[T, D2b, Narrow] implies no r: T | S_CutProduct[r] } for 3
CutProduct__O1green_D2c_N: check { O1_Green[T, D2c, Narrow] implies no r: T | S_CutProduct[r] } for 3
CutProduct__O1strength_N: check { O1_Strength[T, Narrow] implies no r: T | S_CutProduct[r] } for 3
CutProduct__O1aside_D3b_N: check { O1_Aside[T, D3b, Narrow] implies no r: T | S_CutProduct[r] } for 3
CutProduct__O2_D4a_N: check { O2[T, D4a, Narrow] implies no r: T | S_CutProduct[r] } for 3
CutProduct__O2_D4b_N: check { O2[T, D4b, Narrow] implies no r: T | S_CutProduct[r] } for 3
CutProduct__O2_D4c_N: check { O2[T, D4c, Narrow] implies no r: T | S_CutProduct[r] } for 3
CutProduct__O1green_D2a_W: check { O1_Green[T, D2a, Wide] implies no r: T | S_CutProduct[r] } for 3
CutProduct__O1green_D2b_W: check { O1_Green[T, D2b, Wide] implies no r: T | S_CutProduct[r] } for 3
CutProduct__O1green_D2c_W: check { O1_Green[T, D2c, Wide] implies no r: T | S_CutProduct[r] } for 3
CutProduct__O1strength_W: check { O1_Strength[T, Wide] implies no r: T | S_CutProduct[r] } for 3
CutProduct__O1aside_D3b_W: check { O1_Aside[T, D3b, Wide] implies no r: T | S_CutProduct[r] } for 3
CutProduct__O2_D4a_W: check { O2[T, D4a, Wide] implies no r: T | S_CutProduct[r] } for 3
CutProduct__O2_D4b_W: check { O2[T, D4b, Wide] implies no r: T | S_CutProduct[r] } for 3
CutProduct__O2_D4c_W: check { O2[T, D4c, Wide] implies no r: T | S_CutProduct[r] } for 3
CutProduct__O3_D6a_O: check { O3_Run[T, D5c, kinds[D6a, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6a, OptionOnly]] implies no r: T | S_CutProduct[r] } for 3
CutProduct__O3_D6b_O: check { O3_Run[T, D5c, kinds[D6b, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6b, OptionOnly]] implies no r: T | S_CutProduct[r] } for 3
CutProduct__O3_D6c_O: check { O3_Run[T, D5c, kinds[D6c, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6c, OptionOnly]] implies no r: T | S_CutProduct[r] } for 3
CutProduct__O3_D6a_S: check { O3_Run[T, D5c, kinds[D6a, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6a, WithStatement]] implies no r: T | S_CutProduct[r] } for 3
CutProduct__O3_D6b_S: check { O3_Run[T, D5c, kinds[D6b, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6b, WithStatement]] implies no r: T | S_CutProduct[r] } for 3
CutProduct__O3_D6c_S: check { O3_Run[T, D5c, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6c, WithStatement]] implies no r: T | S_CutProduct[r] } for 3
CutProduct__O3_D5a_S: check { O3_Run[T, D5a, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5a, kinds[D6c, WithStatement]] implies no r: T | S_CutProduct[r] } for 3
CutProduct__O3_D5b_S: check { O3_Run[T, D5b, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5b, kinds[D6c, WithStatement]] implies no r: T | S_CutProduct[r] } for 3
CutTauten__O1green_D2a_N: check { O1_Green[T, D2a, Narrow] implies no r: T | S_CutTauten[r] } for 3
CutTauten__O1green_D2b_N: check { O1_Green[T, D2b, Narrow] implies no r: T | S_CutTauten[r] } for 3
CutTauten__O1green_D2c_N: check { O1_Green[T, D2c, Narrow] implies no r: T | S_CutTauten[r] } for 3
CutTauten__O1strength_N: check { O1_Strength[T, Narrow] implies no r: T | S_CutTauten[r] } for 3
CutTauten__O1aside_D3b_N: check { O1_Aside[T, D3b, Narrow] implies no r: T | S_CutTauten[r] } for 3
CutTauten__O2_D4a_N: check { O2[T, D4a, Narrow] implies no r: T | S_CutTauten[r] } for 3
CutTauten__O2_D4b_N: check { O2[T, D4b, Narrow] implies no r: T | S_CutTauten[r] } for 3
CutTauten__O2_D4c_N: check { O2[T, D4c, Narrow] implies no r: T | S_CutTauten[r] } for 3
CutTauten__O1green_D2a_W: check { O1_Green[T, D2a, Wide] implies no r: T | S_CutTauten[r] } for 3
CutTauten__O1green_D2b_W: check { O1_Green[T, D2b, Wide] implies no r: T | S_CutTauten[r] } for 3
CutTauten__O1green_D2c_W: check { O1_Green[T, D2c, Wide] implies no r: T | S_CutTauten[r] } for 3
CutTauten__O1strength_W: check { O1_Strength[T, Wide] implies no r: T | S_CutTauten[r] } for 3
CutTauten__O1aside_D3b_W: check { O1_Aside[T, D3b, Wide] implies no r: T | S_CutTauten[r] } for 3
CutTauten__O2_D4a_W: check { O2[T, D4a, Wide] implies no r: T | S_CutTauten[r] } for 3
CutTauten__O2_D4b_W: check { O2[T, D4b, Wide] implies no r: T | S_CutTauten[r] } for 3
CutTauten__O2_D4c_W: check { O2[T, D4c, Wide] implies no r: T | S_CutTauten[r] } for 3
CutTauten__O3_D6a_O: check { O3_Run[T, D5c, kinds[D6a, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6a, OptionOnly]] implies no r: T | S_CutTauten[r] } for 3
CutTauten__O3_D6b_O: check { O3_Run[T, D5c, kinds[D6b, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6b, OptionOnly]] implies no r: T | S_CutTauten[r] } for 3
CutTauten__O3_D6c_O: check { O3_Run[T, D5c, kinds[D6c, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6c, OptionOnly]] implies no r: T | S_CutTauten[r] } for 3
CutTauten__O3_D6a_S: check { O3_Run[T, D5c, kinds[D6a, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6a, WithStatement]] implies no r: T | S_CutTauten[r] } for 3
CutTauten__O3_D6b_S: check { O3_Run[T, D5c, kinds[D6b, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6b, WithStatement]] implies no r: T | S_CutTauten[r] } for 3
CutTauten__O3_D6c_S: check { O3_Run[T, D5c, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6c, WithStatement]] implies no r: T | S_CutTauten[r] } for 3
CutTauten__O3_D5a_S: check { O3_Run[T, D5a, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5a, kinds[D6c, WithStatement]] implies no r: T | S_CutTauten[r] } for 3
CutTauten__O3_D5b_S: check { O3_Run[T, D5b, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5b, kinds[D6c, WithStatement]] implies no r: T | S_CutTauten[r] } for 3
Marker__O1green_D2a_N: check { O1_Green[T, D2a, Narrow] implies no r: T | S_Marker[r] } for 3
Marker__O1green_D2b_N: check { O1_Green[T, D2b, Narrow] implies no r: T | S_Marker[r] } for 3
Marker__O1green_D2c_N: check { O1_Green[T, D2c, Narrow] implies no r: T | S_Marker[r] } for 3
Marker__O1strength_N: check { O1_Strength[T, Narrow] implies no r: T | S_Marker[r] } for 3
Marker__O1aside_D3b_N: check { O1_Aside[T, D3b, Narrow] implies no r: T | S_Marker[r] } for 3
Marker__O2_D4a_N: check { O2[T, D4a, Narrow] implies no r: T | S_Marker[r] } for 3
Marker__O2_D4b_N: check { O2[T, D4b, Narrow] implies no r: T | S_Marker[r] } for 3
Marker__O2_D4c_N: check { O2[T, D4c, Narrow] implies no r: T | S_Marker[r] } for 3
Marker__O1green_D2a_W: check { O1_Green[T, D2a, Wide] implies no r: T | S_Marker[r] } for 3
Marker__O1green_D2b_W: check { O1_Green[T, D2b, Wide] implies no r: T | S_Marker[r] } for 3
Marker__O1green_D2c_W: check { O1_Green[T, D2c, Wide] implies no r: T | S_Marker[r] } for 3
Marker__O1strength_W: check { O1_Strength[T, Wide] implies no r: T | S_Marker[r] } for 3
Marker__O1aside_D3b_W: check { O1_Aside[T, D3b, Wide] implies no r: T | S_Marker[r] } for 3
Marker__O2_D4a_W: check { O2[T, D4a, Wide] implies no r: T | S_Marker[r] } for 3
Marker__O2_D4b_W: check { O2[T, D4b, Wide] implies no r: T | S_Marker[r] } for 3
Marker__O2_D4c_W: check { O2[T, D4c, Wide] implies no r: T | S_Marker[r] } for 3
Marker__O3_D6a_O: check { O3_Run[T, D5c, kinds[D6a, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6a, OptionOnly]] implies no r: T | S_Marker[r] } for 3
Marker__O3_D6b_O: check { O3_Run[T, D5c, kinds[D6b, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6b, OptionOnly]] implies no r: T | S_Marker[r] } for 3
Marker__O3_D6c_O: check { O3_Run[T, D5c, kinds[D6c, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6c, OptionOnly]] implies no r: T | S_Marker[r] } for 3
Marker__O3_D6a_S: check { O3_Run[T, D5c, kinds[D6a, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6a, WithStatement]] implies no r: T | S_Marker[r] } for 3
Marker__O3_D6b_S: check { O3_Run[T, D5c, kinds[D6b, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6b, WithStatement]] implies no r: T | S_Marker[r] } for 3
Marker__O3_D6c_S: check { O3_Run[T, D5c, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6c, WithStatement]] implies no r: T | S_Marker[r] } for 3
Marker__O3_D5a_S: check { O3_Run[T, D5a, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5a, kinds[D6c, WithStatement]] implies no r: T | S_Marker[r] } for 3
Marker__O3_D5b_S: check { O3_Run[T, D5b, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5b, kinds[D6c, WithStatement]] implies no r: T | S_Marker[r] } for 3
Fix__O1green_D2a_N: check { O1_Green[T, D2a, Narrow] implies no r: T | S_Fix[r] } for 3
Fix__O1green_D2b_N: check { O1_Green[T, D2b, Narrow] implies no r: T | S_Fix[r] } for 3
Fix__O1green_D2c_N: check { O1_Green[T, D2c, Narrow] implies no r: T | S_Fix[r] } for 3
Fix__O1strength_N: check { O1_Strength[T, Narrow] implies no r: T | S_Fix[r] } for 3
Fix__O1aside_D3b_N: check { O1_Aside[T, D3b, Narrow] implies no r: T | S_Fix[r] } for 3
Fix__O2_D4a_N: check { O2[T, D4a, Narrow] implies no r: T | S_Fix[r] } for 3
Fix__O2_D4b_N: check { O2[T, D4b, Narrow] implies no r: T | S_Fix[r] } for 3
Fix__O2_D4c_N: check { O2[T, D4c, Narrow] implies no r: T | S_Fix[r] } for 3
Fix__O1green_D2a_W: check { O1_Green[T, D2a, Wide] implies no r: T | S_Fix[r] } for 3
Fix__O1green_D2b_W: check { O1_Green[T, D2b, Wide] implies no r: T | S_Fix[r] } for 3
Fix__O1green_D2c_W: check { O1_Green[T, D2c, Wide] implies no r: T | S_Fix[r] } for 3
Fix__O1strength_W: check { O1_Strength[T, Wide] implies no r: T | S_Fix[r] } for 3
Fix__O1aside_D3b_W: check { O1_Aside[T, D3b, Wide] implies no r: T | S_Fix[r] } for 3
Fix__O2_D4a_W: check { O2[T, D4a, Wide] implies no r: T | S_Fix[r] } for 3
Fix__O2_D4b_W: check { O2[T, D4b, Wide] implies no r: T | S_Fix[r] } for 3
Fix__O2_D4c_W: check { O2[T, D4c, Wide] implies no r: T | S_Fix[r] } for 3
Fix__O3_D6a_O: check { O3_Run[T, D5c, kinds[D6a, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6a, OptionOnly]] implies no r: T | S_Fix[r] } for 3
Fix__O3_D6b_O: check { O3_Run[T, D5c, kinds[D6b, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6b, OptionOnly]] implies no r: T | S_Fix[r] } for 3
Fix__O3_D6c_O: check { O3_Run[T, D5c, kinds[D6c, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6c, OptionOnly]] implies no r: T | S_Fix[r] } for 3
Fix__O3_D6a_S: check { O3_Run[T, D5c, kinds[D6a, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6a, WithStatement]] implies no r: T | S_Fix[r] } for 3
Fix__O3_D6b_S: check { O3_Run[T, D5c, kinds[D6b, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6b, WithStatement]] implies no r: T | S_Fix[r] } for 3
Fix__O3_D6c_S: check { O3_Run[T, D5c, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6c, WithStatement]] implies no r: T | S_Fix[r] } for 3
Fix__O3_D5a_S: check { O3_Run[T, D5a, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5a, kinds[D6c, WithStatement]] implies no r: T | S_Fix[r] } for 3
Fix__O3_D5b_S: check { O3_Run[T, D5b, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5b, kinds[D6c, WithStatement]] implies no r: T | S_Fix[r] } for 3
Spread__O1green_D2a_N: check { O1_Green[T, D2a, Narrow] implies no r: T | S_Spread[r] } for 3
Spread__O1green_D2b_N: check { O1_Green[T, D2b, Narrow] implies no r: T | S_Spread[r] } for 3
Spread__O1green_D2c_N: check { O1_Green[T, D2c, Narrow] implies no r: T | S_Spread[r] } for 3
Spread__O1strength_N: check { O1_Strength[T, Narrow] implies no r: T | S_Spread[r] } for 3
Spread__O1aside_D3b_N: check { O1_Aside[T, D3b, Narrow] implies no r: T | S_Spread[r] } for 3
Spread__O2_D4a_N: check { O2[T, D4a, Narrow] implies no r: T | S_Spread[r] } for 3
Spread__O2_D4b_N: check { O2[T, D4b, Narrow] implies no r: T | S_Spread[r] } for 3
Spread__O2_D4c_N: check { O2[T, D4c, Narrow] implies no r: T | S_Spread[r] } for 3
Spread__O1green_D2a_W: check { O1_Green[T, D2a, Wide] implies no r: T | S_Spread[r] } for 3
Spread__O1green_D2b_W: check { O1_Green[T, D2b, Wide] implies no r: T | S_Spread[r] } for 3
Spread__O1green_D2c_W: check { O1_Green[T, D2c, Wide] implies no r: T | S_Spread[r] } for 3
Spread__O1strength_W: check { O1_Strength[T, Wide] implies no r: T | S_Spread[r] } for 3
Spread__O1aside_D3b_W: check { O1_Aside[T, D3b, Wide] implies no r: T | S_Spread[r] } for 3
Spread__O2_D4a_W: check { O2[T, D4a, Wide] implies no r: T | S_Spread[r] } for 3
Spread__O2_D4b_W: check { O2[T, D4b, Wide] implies no r: T | S_Spread[r] } for 3
Spread__O2_D4c_W: check { O2[T, D4c, Wide] implies no r: T | S_Spread[r] } for 3
Spread__O3_D6a_O: check { O3_Run[T, D5c, kinds[D6a, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6a, OptionOnly]] implies no r: T | S_Spread[r] } for 3
Spread__O3_D6b_O: check { O3_Run[T, D5c, kinds[D6b, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6b, OptionOnly]] implies no r: T | S_Spread[r] } for 3
Spread__O3_D6c_O: check { O3_Run[T, D5c, kinds[D6c, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6c, OptionOnly]] implies no r: T | S_Spread[r] } for 3
Spread__O3_D6a_S: check { O3_Run[T, D5c, kinds[D6a, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6a, WithStatement]] implies no r: T | S_Spread[r] } for 3
Spread__O3_D6b_S: check { O3_Run[T, D5c, kinds[D6b, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6b, WithStatement]] implies no r: T | S_Spread[r] } for 3
Spread__O3_D6c_S: check { O3_Run[T, D5c, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6c, WithStatement]] implies no r: T | S_Spread[r] } for 3
Spread__O3_D5a_S: check { O3_Run[T, D5a, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5a, kinds[D6c, WithStatement]] implies no r: T | S_Spread[r] } for 3
Spread__O3_D5b_S: check { O3_Run[T, D5b, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5b, kinds[D6c, WithStatement]] implies no r: T | S_Spread[r] } for 3
Forged__O1green_D2a_N: check { O1_Green[T, D2a, Narrow] implies no r: T | S_Forged[r] } for 3
Forged__O1green_D2b_N: check { O1_Green[T, D2b, Narrow] implies no r: T | S_Forged[r] } for 3
Forged__O1green_D2c_N: check { O1_Green[T, D2c, Narrow] implies no r: T | S_Forged[r] } for 3
Forged__O1strength_N: check { O1_Strength[T, Narrow] implies no r: T | S_Forged[r] } for 3
Forged__O1aside_D3b_N: check { O1_Aside[T, D3b, Narrow] implies no r: T | S_Forged[r] } for 3
Forged__O2_D4a_N: check { O2[T, D4a, Narrow] implies no r: T | S_Forged[r] } for 3
Forged__O2_D4b_N: check { O2[T, D4b, Narrow] implies no r: T | S_Forged[r] } for 3
Forged__O2_D4c_N: check { O2[T, D4c, Narrow] implies no r: T | S_Forged[r] } for 3
Forged__O1green_D2a_W: check { O1_Green[T, D2a, Wide] implies no r: T | S_Forged[r] } for 3
Forged__O1green_D2b_W: check { O1_Green[T, D2b, Wide] implies no r: T | S_Forged[r] } for 3
Forged__O1green_D2c_W: check { O1_Green[T, D2c, Wide] implies no r: T | S_Forged[r] } for 3
Forged__O1strength_W: check { O1_Strength[T, Wide] implies no r: T | S_Forged[r] } for 3
Forged__O1aside_D3b_W: check { O1_Aside[T, D3b, Wide] implies no r: T | S_Forged[r] } for 3
Forged__O2_D4a_W: check { O2[T, D4a, Wide] implies no r: T | S_Forged[r] } for 3
Forged__O2_D4b_W: check { O2[T, D4b, Wide] implies no r: T | S_Forged[r] } for 3
Forged__O2_D4c_W: check { O2[T, D4c, Wide] implies no r: T | S_Forged[r] } for 3
Forged__O3_D6a_O: check { O3_Run[T, D5c, kinds[D6a, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6a, OptionOnly]] implies no r: T | S_Forged[r] } for 3
Forged__O3_D6b_O: check { O3_Run[T, D5c, kinds[D6b, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6b, OptionOnly]] implies no r: T | S_Forged[r] } for 3
Forged__O3_D6c_O: check { O3_Run[T, D5c, kinds[D6c, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6c, OptionOnly]] implies no r: T | S_Forged[r] } for 3
Forged__O3_D6a_S: check { O3_Run[T, D5c, kinds[D6a, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6a, WithStatement]] implies no r: T | S_Forged[r] } for 3
Forged__O3_D6b_S: check { O3_Run[T, D5c, kinds[D6b, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6b, WithStatement]] implies no r: T | S_Forged[r] } for 3
Forged__O3_D6c_S: check { O3_Run[T, D5c, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6c, WithStatement]] implies no r: T | S_Forged[r] } for 3
Forged__O3_D5a_S: check { O3_Run[T, D5a, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5a, kinds[D6c, WithStatement]] implies no r: T | S_Forged[r] } for 3
Forged__O3_D5b_S: check { O3_Run[T, D5b, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5b, kinds[D6c, WithStatement]] implies no r: T | S_Forged[r] } for 3
ForgedRelease__O1green_D2a_N: check { O1_Green[T, D2a, Narrow] implies no r: T | S_ForgedRelease[r] } for 3
ForgedRelease__O1green_D2b_N: check { O1_Green[T, D2b, Narrow] implies no r: T | S_ForgedRelease[r] } for 3
ForgedRelease__O1green_D2c_N: check { O1_Green[T, D2c, Narrow] implies no r: T | S_ForgedRelease[r] } for 3
ForgedRelease__O1strength_N: check { O1_Strength[T, Narrow] implies no r: T | S_ForgedRelease[r] } for 3
ForgedRelease__O1aside_D3b_N: check { O1_Aside[T, D3b, Narrow] implies no r: T | S_ForgedRelease[r] } for 3
ForgedRelease__O2_D4a_N: check { O2[T, D4a, Narrow] implies no r: T | S_ForgedRelease[r] } for 3
ForgedRelease__O2_D4b_N: check { O2[T, D4b, Narrow] implies no r: T | S_ForgedRelease[r] } for 3
ForgedRelease__O2_D4c_N: check { O2[T, D4c, Narrow] implies no r: T | S_ForgedRelease[r] } for 3
ForgedRelease__O1green_D2a_W: check { O1_Green[T, D2a, Wide] implies no r: T | S_ForgedRelease[r] } for 3
ForgedRelease__O1green_D2b_W: check { O1_Green[T, D2b, Wide] implies no r: T | S_ForgedRelease[r] } for 3
ForgedRelease__O1green_D2c_W: check { O1_Green[T, D2c, Wide] implies no r: T | S_ForgedRelease[r] } for 3
ForgedRelease__O1strength_W: check { O1_Strength[T, Wide] implies no r: T | S_ForgedRelease[r] } for 3
ForgedRelease__O1aside_D3b_W: check { O1_Aside[T, D3b, Wide] implies no r: T | S_ForgedRelease[r] } for 3
ForgedRelease__O2_D4a_W: check { O2[T, D4a, Wide] implies no r: T | S_ForgedRelease[r] } for 3
ForgedRelease__O2_D4b_W: check { O2[T, D4b, Wide] implies no r: T | S_ForgedRelease[r] } for 3
ForgedRelease__O2_D4c_W: check { O2[T, D4c, Wide] implies no r: T | S_ForgedRelease[r] } for 3
ForgedRelease__O3_D6a_O: check { O3_Run[T, D5c, kinds[D6a, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6a, OptionOnly]] implies no r: T | S_ForgedRelease[r] } for 3
ForgedRelease__O3_D6b_O: check { O3_Run[T, D5c, kinds[D6b, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6b, OptionOnly]] implies no r: T | S_ForgedRelease[r] } for 3
ForgedRelease__O3_D6c_O: check { O3_Run[T, D5c, kinds[D6c, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6c, OptionOnly]] implies no r: T | S_ForgedRelease[r] } for 3
ForgedRelease__O3_D6a_S: check { O3_Run[T, D5c, kinds[D6a, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6a, WithStatement]] implies no r: T | S_ForgedRelease[r] } for 3
ForgedRelease__O3_D6b_S: check { O3_Run[T, D5c, kinds[D6b, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6b, WithStatement]] implies no r: T | S_ForgedRelease[r] } for 3
ForgedRelease__O3_D6c_S: check { O3_Run[T, D5c, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6c, WithStatement]] implies no r: T | S_ForgedRelease[r] } for 3
ForgedRelease__O3_D5a_S: check { O3_Run[T, D5a, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5a, kinds[D6c, WithStatement]] implies no r: T | S_ForgedRelease[r] } for 3
ForgedRelease__O3_D5b_S: check { O3_Run[T, D5b, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5b, kinds[D6c, WithStatement]] implies no r: T | S_ForgedRelease[r] } for 3
Pin__O1green_D2a_N: check { O1_Green[T, D2a, Narrow] implies no r: T | S_Pin[r, AnyTool] } for 3
Pin__O1green_D2b_N: check { O1_Green[T, D2b, Narrow] implies no r: T | S_Pin[r, AnyTool] } for 3
Pin__O1green_D2c_N: check { O1_Green[T, D2c, Narrow] implies no r: T | S_Pin[r, AnyTool] } for 3
Pin__O1strength_N: check { O1_Strength[T, Narrow] implies no r: T | S_Pin[r, AnyTool] } for 3
Pin__O1aside_D3b_N: check { O1_Aside[T, D3b, Narrow] implies no r: T | S_Pin[r, AnyTool] } for 3
Pin__O2_D4a_N: check { O2[T, D4a, Narrow] implies no r: T | S_Pin[r, AnyTool] } for 3
Pin__O2_D4b_N: check { O2[T, D4b, Narrow] implies no r: T | S_Pin[r, AnyTool] } for 3
Pin__O2_D4c_N: check { O2[T, D4c, Narrow] implies no r: T | S_Pin[r, AnyTool] } for 3
Pin__O1green_D2a_W: check { O1_Green[T, D2a, Wide] implies no r: T | S_Pin[r, AnyTool] } for 3
Pin__O1green_D2b_W: check { O1_Green[T, D2b, Wide] implies no r: T | S_Pin[r, AnyTool] } for 3
Pin__O1green_D2c_W: check { O1_Green[T, D2c, Wide] implies no r: T | S_Pin[r, AnyTool] } for 3
Pin__O1strength_W: check { O1_Strength[T, Wide] implies no r: T | S_Pin[r, AnyTool] } for 3
Pin__O1aside_D3b_W: check { O1_Aside[T, D3b, Wide] implies no r: T | S_Pin[r, AnyTool] } for 3
Pin__O2_D4a_W: check { O2[T, D4a, Wide] implies no r: T | S_Pin[r, AnyTool] } for 3
Pin__O2_D4b_W: check { O2[T, D4b, Wide] implies no r: T | S_Pin[r, AnyTool] } for 3
Pin__O2_D4c_W: check { O2[T, D4c, Wide] implies no r: T | S_Pin[r, AnyTool] } for 3
Pin__O3_D6a_O: check { O3_Run[T, D5c, kinds[D6a, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6a, OptionOnly]] implies no r: T | S_Pin[r, AnyTool] } for 3
Pin__O3_D6b_O: check { O3_Run[T, D5c, kinds[D6b, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6b, OptionOnly]] implies no r: T | S_Pin[r, AnyTool] } for 3
Pin__O3_D6c_O: check { O3_Run[T, D5c, kinds[D6c, OptionOnly]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6c, OptionOnly]] implies no r: T | S_Pin[r, AnyTool] } for 3
Pin__O3_D6a_S: check { O3_Run[T, D5c, kinds[D6a, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6a, WithStatement]] implies no r: T | S_Pin[r, AnyTool] } for 3
Pin__O3_D6b_S: check { O3_Run[T, D5c, kinds[D6b, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6b, WithStatement]] implies no r: T | S_Pin[r, AnyTool] } for 3
Pin__O3_D6c_S: check { O3_Run[T, D5c, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5c, kinds[D6c, WithStatement]] implies no r: T | S_Pin[r, AnyTool] } for 3
Pin__O3_D5a_S: check { O3_Run[T, D5a, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5a, kinds[D6c, WithStatement]] implies no r: T | S_Pin[r, AnyTool] } for 3
Pin__O3_D5b_S: check { O3_Run[T, D5b, kinds[D6c, WithStatement]] and O3_Release[relsOf[AnyTool], D5b, kinds[D6c, WithStatement]] implies no r: T | S_Pin[r, AnyTool] } for 3
