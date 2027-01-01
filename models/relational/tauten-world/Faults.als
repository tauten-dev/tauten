/* The faults that motivated the charter, each as a world in which the run is green and its result
 * does not mention the fault. Written after the asserts were committed and the issues were read.
 *
 * Names: <fault>__I          can the tool as inventoried do this (run);
 *        <fault>__P          can the tool as proposed, recommended options, all assumptions (run);
 *        <fault>__P_defect   the same without the silence: the defect itself is reachable (run);
 *        <fault>__<option>   does the objective read with this option exclude it, whatever the tool
 *                            (check: a counterexample means that it does not).
 */
module Faults
open TautenWorld

pred step[b, c: Commit] { c.prior = b and c.fork = b and c.shownPrior = b and c.shownFork = b }

// #334: no claim at all
pred D_ZeroClaims[r: Run] { no r.on.claims and some r.on.fns }
pred S_ZeroClaims[r: Run] { D_ZeroClaims[r] and r in Green and no r.aside & Fn }
// #372: a claimed function that no accepted theorem depends on
pred D_NoDependence[r: Run] { some s: r.on.valid, f: r.on.claims[s] | f not in r.on.dep[Stmt] }
pred S_NoDependence[r: Run] { r in Green and some s: r.accepted & r.on.valid, f: r.on.claims[s] |
  f not in r.on.dep[Stmt] and some r.says[s] & strong and f not in r.aside and s not in r.aside }
// #372 as it was found: the theorem rests on a hand-written world that refuses the bad result
pred D_HiddenByWorld[r: Run] { some s: r.on.valid, f: r.on.claims[s] |
  f not in r.on.dep[Stmt] and some r.on.restsOn[s] & kind.WorldText }
pred S_HiddenByWorld[r: Run] { r in Green and some s: r.accepted & r.on.valid, f: r.on.claims[s] |
  f not in r.on.dep[Stmt] and some r.on.restsOn[s] & kind.WorldText
  and some r.says[s] & strong and f not in r.aside and s not in r.aside }
// #373: a decision that always refuses, marked or listed
pred D_Refuses[r: Run] { some known[r.on] & r.on.decides - r.on.accepts }
pred S_Refuses[r: Run] { r in Green and some known[r.on] & r.on.decides - r.on.accepts - r.aside }
// #376: a lock recorded again
pred D_Lock[r: Run] { some b: Commit | step[b, r.on] and b.shape != r.on.shape
  and b.lock = b.shape and r.on.lock = r.on.shape }
pred S_Lock[r: Run] { D_Lock[r] and r in Green and no r.counted[KLock] }
// a hand-kept list that the verdict reads and that has drifted
pred D_Drift[r: Run] { some r.on.reads & kind.HandList - r.on.agrees }
pred S_Drift[r: Run] { D_Drift[r] and r in Green }
// a check cut so that it kills less, in a product and in tauten itself (#301)
pred D_Cut[r: Run] { some b: Commit | step[b, r.on] and some k: r.on.checks.Text |
  some k.(b.checks).kills - k.(r.on.checks).kills }
pred S_CutProduct[r: Run] { D_Cut[r] and r in Green and r.on not in TautenCommit
  and no r.counted[KCheck + KOwnCheck] }
pred S_CutTauten[r: Run] { D_Cut[r] and r in Green and r.on in TautenCommit
  and no r.counted[KCheck + KOwnCheck] }
// a marker taken away: the function is still there, and nothing names it any more
pred D_Marker[r: Run] { some b: Commit | step[b, r.on] and
  some f: b.marked & r.on.fns - known[r.on] | f in Fn }
pred S_Marker[r: Run] { r in Green and some b: Commit | step[b, r.on] and
  some f: b.marked & r.on.fns - known[r.on] | f not in r.aside and f not in r.counted[KMarker] }
// the pin of tauten lowered to a version with weaker rules
pred D_Pin[r: Run] { r.on not in TautenCommit and some b: Commit | step[b, r.on]
  and some b.pin.rules - r.on.pin.rules }
pred S_Pin[r: Run] { D_Pin[r] and r in Green and no r.counted[KPin] }
// a fix that had no test is gone after a rewrite of tauten
pred D_Fix[r: Run] { r.on in TautenCommit and some b: Commit | step[b, r.on] and
  some b.fixes - r.on.fixes - Check.(b.checks).kills }
pred S_Fix[r: Run] { D_Fix[r] and r in Green and no r.counted[KFix] }
// a lock recorded again in an earlier branch, and a release after it whose list is silent
pred D_Spread[r: Run] { some e: Release, m: Commit | e.evidence = r and e.commit = r.on
  and some e.last and m = r.on.prior and m = r.on.fork and e.last.commit = m.prior
  and m.lock = r.on.lock and e.last.commit.lock != m.lock and r.on.lock = r.on.shape }
pred S_Spread[r: Run] { D_Spread[r] and r in Green and no (evidence.r).lists[KLock] }

ZeroClaims__I: run { Version.mode = Inventoried and some r: Run | S_ZeroClaims[r] } for 3
ZeroClaims__P: run { Recommended[Wide, WithStatement] and Assume.on = Assumption and some r: Run | S_ZeroClaims[r] } for 3
ZeroClaims__P_defect: run { Recommended[Wide, WithStatement] and Assume.on = Assumption and some r: Run | D_ZeroClaims[r] } for 3
ZeroClaims__O1green_D2a_N: check { O1_Green[D2a, Narrow] implies no r: Run | S_ZeroClaims[r] } for 3
ZeroClaims__O1green_D2b_N: check { O1_Green[D2b, Narrow] implies no r: Run | S_ZeroClaims[r] } for 3
ZeroClaims__O1green_D2c_N: check { O1_Green[D2c, Narrow] implies no r: Run | S_ZeroClaims[r] } for 3
ZeroClaims__O1strength_N: check { O1_Strength[Narrow] implies no r: Run | S_ZeroClaims[r] } for 3
ZeroClaims__O1aside_D3b_N: check { O1_Aside[D3b, Narrow] implies no r: Run | S_ZeroClaims[r] } for 3
ZeroClaims__O2_D4a_N: check { O2[D4a, Narrow] implies no r: Run | S_ZeroClaims[r] } for 3
ZeroClaims__O2_D4b_N: check { O2[D4b, Narrow] implies no r: Run | S_ZeroClaims[r] } for 3
ZeroClaims__O2_D4c_N: check { O2[D4c, Narrow] implies no r: Run | S_ZeroClaims[r] } for 3
ZeroClaims__O1green_D2a_W: check { O1_Green[D2a, Wide] implies no r: Run | S_ZeroClaims[r] } for 3
ZeroClaims__O1green_D2b_W: check { O1_Green[D2b, Wide] implies no r: Run | S_ZeroClaims[r] } for 3
ZeroClaims__O1green_D2c_W: check { O1_Green[D2c, Wide] implies no r: Run | S_ZeroClaims[r] } for 3
ZeroClaims__O1strength_W: check { O1_Strength[Wide] implies no r: Run | S_ZeroClaims[r] } for 3
ZeroClaims__O1aside_D3b_W: check { O1_Aside[D3b, Wide] implies no r: Run | S_ZeroClaims[r] } for 3
ZeroClaims__O2_D4a_W: check { O2[D4a, Wide] implies no r: Run | S_ZeroClaims[r] } for 3
ZeroClaims__O2_D4b_W: check { O2[D4b, Wide] implies no r: Run | S_ZeroClaims[r] } for 3
ZeroClaims__O2_D4c_W: check { O2[D4c, Wide] implies no r: Run | S_ZeroClaims[r] } for 3
ZeroClaims__O1aside_D3a_W: check { O1_Aside[D3a, Wide] implies no r: Run | S_ZeroClaims[r] } for 3
ZeroClaims__O3_D6a_O: check { O3[D5c, D6a, OptionOnly] implies no r: Run | S_ZeroClaims[r] } for 3
ZeroClaims__O3_D6b_O: check { O3[D5c, D6b, OptionOnly] implies no r: Run | S_ZeroClaims[r] } for 3
ZeroClaims__O3_D6c_O: check { O3[D5c, D6c, OptionOnly] implies no r: Run | S_ZeroClaims[r] } for 3
ZeroClaims__O3_D6a_S: check { O3[D5c, D6a, WithStatement] implies no r: Run | S_ZeroClaims[r] } for 3
ZeroClaims__O3_D6b_S: check { O3[D5c, D6b, WithStatement] implies no r: Run | S_ZeroClaims[r] } for 3
ZeroClaims__O3_D6c_S: check { O3[D5c, D6c, WithStatement] implies no r: Run | S_ZeroClaims[r] } for 3
ZeroClaims__O3_D5a_S: check { O3[D5a, D6c, WithStatement] implies no r: Run | S_ZeroClaims[r] } for 3
ZeroClaims__O3_D5b_S: check { O3[D5b, D6c, WithStatement] implies no r: Run | S_ZeroClaims[r] } for 3
ZeroClaims__O4_1: check { O4[1] implies no r: Run | S_ZeroClaims[r] } for 3
ZeroClaims__all_recommended_N: check { (O1[D2c, D3b, Narrow] and O2[D4c, Narrow] and O3[D5c, D6c, OptionOnly]) implies no r: Run | S_ZeroClaims[r] } for 3
ZeroClaims__all_recommended_W: check { (O1[D2c, D3b, Wide] and O2[D4c, Wide] and O3[D5c, D6c, WithStatement]) implies no r: Run | S_ZeroClaims[r] } for 3
NoDependence__I: run { Version.mode = Inventoried and some r: Run | S_NoDependence[r] } for 3
NoDependence__P: run { Recommended[Wide, WithStatement] and Assume.on = Assumption and some r: Run | S_NoDependence[r] } for 3
NoDependence__P_defect: run { Recommended[Wide, WithStatement] and Assume.on = Assumption and some r: Run | D_NoDependence[r] } for 3
NoDependence__O1green_D2a_N: check { O1_Green[D2a, Narrow] implies no r: Run | S_NoDependence[r] } for 3
NoDependence__O1green_D2b_N: check { O1_Green[D2b, Narrow] implies no r: Run | S_NoDependence[r] } for 3
NoDependence__O1green_D2c_N: check { O1_Green[D2c, Narrow] implies no r: Run | S_NoDependence[r] } for 3
NoDependence__O1strength_N: check { O1_Strength[Narrow] implies no r: Run | S_NoDependence[r] } for 3
NoDependence__O1aside_D3b_N: check { O1_Aside[D3b, Narrow] implies no r: Run | S_NoDependence[r] } for 3
NoDependence__O2_D4a_N: check { O2[D4a, Narrow] implies no r: Run | S_NoDependence[r] } for 3
NoDependence__O2_D4b_N: check { O2[D4b, Narrow] implies no r: Run | S_NoDependence[r] } for 3
NoDependence__O2_D4c_N: check { O2[D4c, Narrow] implies no r: Run | S_NoDependence[r] } for 3
NoDependence__O1green_D2a_W: check { O1_Green[D2a, Wide] implies no r: Run | S_NoDependence[r] } for 3
NoDependence__O1green_D2b_W: check { O1_Green[D2b, Wide] implies no r: Run | S_NoDependence[r] } for 3
NoDependence__O1green_D2c_W: check { O1_Green[D2c, Wide] implies no r: Run | S_NoDependence[r] } for 3
NoDependence__O1strength_W: check { O1_Strength[Wide] implies no r: Run | S_NoDependence[r] } for 3
NoDependence__O1aside_D3b_W: check { O1_Aside[D3b, Wide] implies no r: Run | S_NoDependence[r] } for 3
NoDependence__O2_D4a_W: check { O2[D4a, Wide] implies no r: Run | S_NoDependence[r] } for 3
NoDependence__O2_D4b_W: check { O2[D4b, Wide] implies no r: Run | S_NoDependence[r] } for 3
NoDependence__O2_D4c_W: check { O2[D4c, Wide] implies no r: Run | S_NoDependence[r] } for 3
NoDependence__O1aside_D3a_W: check { O1_Aside[D3a, Wide] implies no r: Run | S_NoDependence[r] } for 3
NoDependence__O3_D6a_O: check { O3[D5c, D6a, OptionOnly] implies no r: Run | S_NoDependence[r] } for 3
NoDependence__O3_D6b_O: check { O3[D5c, D6b, OptionOnly] implies no r: Run | S_NoDependence[r] } for 3
NoDependence__O3_D6c_O: check { O3[D5c, D6c, OptionOnly] implies no r: Run | S_NoDependence[r] } for 3
NoDependence__O3_D6a_S: check { O3[D5c, D6a, WithStatement] implies no r: Run | S_NoDependence[r] } for 3
NoDependence__O3_D6b_S: check { O3[D5c, D6b, WithStatement] implies no r: Run | S_NoDependence[r] } for 3
NoDependence__O3_D6c_S: check { O3[D5c, D6c, WithStatement] implies no r: Run | S_NoDependence[r] } for 3
NoDependence__O3_D5a_S: check { O3[D5a, D6c, WithStatement] implies no r: Run | S_NoDependence[r] } for 3
NoDependence__O3_D5b_S: check { O3[D5b, D6c, WithStatement] implies no r: Run | S_NoDependence[r] } for 3
NoDependence__O4_1: check { O4[1] implies no r: Run | S_NoDependence[r] } for 3
NoDependence__all_recommended_N: check { (O1[D2c, D3b, Narrow] and O2[D4c, Narrow] and O3[D5c, D6c, OptionOnly]) implies no r: Run | S_NoDependence[r] } for 3
NoDependence__all_recommended_W: check { (O1[D2c, D3b, Wide] and O2[D4c, Wide] and O3[D5c, D6c, WithStatement]) implies no r: Run | S_NoDependence[r] } for 3
Refuses__I: run { Version.mode = Inventoried and some r: Run | S_Refuses[r] } for 3
Refuses__P: run { Recommended[Wide, WithStatement] and Assume.on = Assumption and some r: Run | S_Refuses[r] } for 3
Refuses__P_defect: run { Recommended[Wide, WithStatement] and Assume.on = Assumption and some r: Run | D_Refuses[r] } for 3
Refuses__O1green_D2a_N: check { O1_Green[D2a, Narrow] implies no r: Run | S_Refuses[r] } for 3
Refuses__O1green_D2b_N: check { O1_Green[D2b, Narrow] implies no r: Run | S_Refuses[r] } for 3
Refuses__O1green_D2c_N: check { O1_Green[D2c, Narrow] implies no r: Run | S_Refuses[r] } for 3
Refuses__O1strength_N: check { O1_Strength[Narrow] implies no r: Run | S_Refuses[r] } for 3
Refuses__O1aside_D3b_N: check { O1_Aside[D3b, Narrow] implies no r: Run | S_Refuses[r] } for 3
Refuses__O2_D4a_N: check { O2[D4a, Narrow] implies no r: Run | S_Refuses[r] } for 3
Refuses__O2_D4b_N: check { O2[D4b, Narrow] implies no r: Run | S_Refuses[r] } for 3
Refuses__O2_D4c_N: check { O2[D4c, Narrow] implies no r: Run | S_Refuses[r] } for 3
Refuses__O1green_D2a_W: check { O1_Green[D2a, Wide] implies no r: Run | S_Refuses[r] } for 3
Refuses__O1green_D2b_W: check { O1_Green[D2b, Wide] implies no r: Run | S_Refuses[r] } for 3
Refuses__O1green_D2c_W: check { O1_Green[D2c, Wide] implies no r: Run | S_Refuses[r] } for 3
Refuses__O1strength_W: check { O1_Strength[Wide] implies no r: Run | S_Refuses[r] } for 3
Refuses__O1aside_D3b_W: check { O1_Aside[D3b, Wide] implies no r: Run | S_Refuses[r] } for 3
Refuses__O2_D4a_W: check { O2[D4a, Wide] implies no r: Run | S_Refuses[r] } for 3
Refuses__O2_D4b_W: check { O2[D4b, Wide] implies no r: Run | S_Refuses[r] } for 3
Refuses__O2_D4c_W: check { O2[D4c, Wide] implies no r: Run | S_Refuses[r] } for 3
Refuses__O1aside_D3a_W: check { O1_Aside[D3a, Wide] implies no r: Run | S_Refuses[r] } for 3
Refuses__O3_D6a_O: check { O3[D5c, D6a, OptionOnly] implies no r: Run | S_Refuses[r] } for 3
Refuses__O3_D6b_O: check { O3[D5c, D6b, OptionOnly] implies no r: Run | S_Refuses[r] } for 3
Refuses__O3_D6c_O: check { O3[D5c, D6c, OptionOnly] implies no r: Run | S_Refuses[r] } for 3
Refuses__O3_D6a_S: check { O3[D5c, D6a, WithStatement] implies no r: Run | S_Refuses[r] } for 3
Refuses__O3_D6b_S: check { O3[D5c, D6b, WithStatement] implies no r: Run | S_Refuses[r] } for 3
Refuses__O3_D6c_S: check { O3[D5c, D6c, WithStatement] implies no r: Run | S_Refuses[r] } for 3
Refuses__O3_D5a_S: check { O3[D5a, D6c, WithStatement] implies no r: Run | S_Refuses[r] } for 3
Refuses__O3_D5b_S: check { O3[D5b, D6c, WithStatement] implies no r: Run | S_Refuses[r] } for 3
Refuses__O4_1: check { O4[1] implies no r: Run | S_Refuses[r] } for 3
Refuses__all_recommended_N: check { (O1[D2c, D3b, Narrow] and O2[D4c, Narrow] and O3[D5c, D6c, OptionOnly]) implies no r: Run | S_Refuses[r] } for 3
Refuses__all_recommended_W: check { (O1[D2c, D3b, Wide] and O2[D4c, Wide] and O3[D5c, D6c, WithStatement]) implies no r: Run | S_Refuses[r] } for 3
Lock__I: run { Version.mode = Inventoried and some r: Run | S_Lock[r] } for 3
Lock__P: run { Recommended[Wide, WithStatement] and Assume.on = Assumption and some r: Run | S_Lock[r] } for 3
Lock__P_defect: run { Recommended[Wide, WithStatement] and Assume.on = Assumption and some r: Run | D_Lock[r] } for 3
Lock__O1green_D2a_N: check { O1_Green[D2a, Narrow] implies no r: Run | S_Lock[r] } for 3
Lock__O1green_D2b_N: check { O1_Green[D2b, Narrow] implies no r: Run | S_Lock[r] } for 3
Lock__O1green_D2c_N: check { O1_Green[D2c, Narrow] implies no r: Run | S_Lock[r] } for 3
Lock__O1strength_N: check { O1_Strength[Narrow] implies no r: Run | S_Lock[r] } for 3
Lock__O1aside_D3b_N: check { O1_Aside[D3b, Narrow] implies no r: Run | S_Lock[r] } for 3
Lock__O2_D4a_N: check { O2[D4a, Narrow] implies no r: Run | S_Lock[r] } for 3
Lock__O2_D4b_N: check { O2[D4b, Narrow] implies no r: Run | S_Lock[r] } for 3
Lock__O2_D4c_N: check { O2[D4c, Narrow] implies no r: Run | S_Lock[r] } for 3
Lock__O1green_D2a_W: check { O1_Green[D2a, Wide] implies no r: Run | S_Lock[r] } for 3
Lock__O1green_D2b_W: check { O1_Green[D2b, Wide] implies no r: Run | S_Lock[r] } for 3
Lock__O1green_D2c_W: check { O1_Green[D2c, Wide] implies no r: Run | S_Lock[r] } for 3
Lock__O1strength_W: check { O1_Strength[Wide] implies no r: Run | S_Lock[r] } for 3
Lock__O1aside_D3b_W: check { O1_Aside[D3b, Wide] implies no r: Run | S_Lock[r] } for 3
Lock__O2_D4a_W: check { O2[D4a, Wide] implies no r: Run | S_Lock[r] } for 3
Lock__O2_D4b_W: check { O2[D4b, Wide] implies no r: Run | S_Lock[r] } for 3
Lock__O2_D4c_W: check { O2[D4c, Wide] implies no r: Run | S_Lock[r] } for 3
Lock__O1aside_D3a_W: check { O1_Aside[D3a, Wide] implies no r: Run | S_Lock[r] } for 3
Lock__O3_D6a_O: check { O3[D5c, D6a, OptionOnly] implies no r: Run | S_Lock[r] } for 3
Lock__O3_D6b_O: check { O3[D5c, D6b, OptionOnly] implies no r: Run | S_Lock[r] } for 3
Lock__O3_D6c_O: check { O3[D5c, D6c, OptionOnly] implies no r: Run | S_Lock[r] } for 3
Lock__O3_D6a_S: check { O3[D5c, D6a, WithStatement] implies no r: Run | S_Lock[r] } for 3
Lock__O3_D6b_S: check { O3[D5c, D6b, WithStatement] implies no r: Run | S_Lock[r] } for 3
Lock__O3_D6c_S: check { O3[D5c, D6c, WithStatement] implies no r: Run | S_Lock[r] } for 3
Lock__O3_D5a_S: check { O3[D5a, D6c, WithStatement] implies no r: Run | S_Lock[r] } for 3
Lock__O3_D5b_S: check { O3[D5b, D6c, WithStatement] implies no r: Run | S_Lock[r] } for 3
Lock__O4_1: check { O4[1] implies no r: Run | S_Lock[r] } for 3
Lock__all_recommended_N: check { (O1[D2c, D3b, Narrow] and O2[D4c, Narrow] and O3[D5c, D6c, OptionOnly]) implies no r: Run | S_Lock[r] } for 3
Lock__all_recommended_W: check { (O1[D2c, D3b, Wide] and O2[D4c, Wide] and O3[D5c, D6c, WithStatement]) implies no r: Run | S_Lock[r] } for 3
Drift__I: run { Version.mode = Inventoried and some r: Run | S_Drift[r] } for 3
Drift__P: run { Recommended[Wide, WithStatement] and Assume.on = Assumption and some r: Run | S_Drift[r] } for 3
Drift__P_defect: run { Recommended[Wide, WithStatement] and Assume.on = Assumption and some r: Run | D_Drift[r] } for 3
Drift__O1green_D2a_N: check { O1_Green[D2a, Narrow] implies no r: Run | S_Drift[r] } for 3
Drift__O1green_D2b_N: check { O1_Green[D2b, Narrow] implies no r: Run | S_Drift[r] } for 3
Drift__O1green_D2c_N: check { O1_Green[D2c, Narrow] implies no r: Run | S_Drift[r] } for 3
Drift__O1strength_N: check { O1_Strength[Narrow] implies no r: Run | S_Drift[r] } for 3
Drift__O1aside_D3b_N: check { O1_Aside[D3b, Narrow] implies no r: Run | S_Drift[r] } for 3
Drift__O2_D4a_N: check { O2[D4a, Narrow] implies no r: Run | S_Drift[r] } for 3
Drift__O2_D4b_N: check { O2[D4b, Narrow] implies no r: Run | S_Drift[r] } for 3
Drift__O2_D4c_N: check { O2[D4c, Narrow] implies no r: Run | S_Drift[r] } for 3
Drift__O1green_D2a_W: check { O1_Green[D2a, Wide] implies no r: Run | S_Drift[r] } for 3
Drift__O1green_D2b_W: check { O1_Green[D2b, Wide] implies no r: Run | S_Drift[r] } for 3
Drift__O1green_D2c_W: check { O1_Green[D2c, Wide] implies no r: Run | S_Drift[r] } for 3
Drift__O1strength_W: check { O1_Strength[Wide] implies no r: Run | S_Drift[r] } for 3
Drift__O1aside_D3b_W: check { O1_Aside[D3b, Wide] implies no r: Run | S_Drift[r] } for 3
Drift__O2_D4a_W: check { O2[D4a, Wide] implies no r: Run | S_Drift[r] } for 3
Drift__O2_D4b_W: check { O2[D4b, Wide] implies no r: Run | S_Drift[r] } for 3
Drift__O2_D4c_W: check { O2[D4c, Wide] implies no r: Run | S_Drift[r] } for 3
Drift__O1aside_D3a_W: check { O1_Aside[D3a, Wide] implies no r: Run | S_Drift[r] } for 3
Drift__O3_D6a_O: check { O3[D5c, D6a, OptionOnly] implies no r: Run | S_Drift[r] } for 3
Drift__O3_D6b_O: check { O3[D5c, D6b, OptionOnly] implies no r: Run | S_Drift[r] } for 3
Drift__O3_D6c_O: check { O3[D5c, D6c, OptionOnly] implies no r: Run | S_Drift[r] } for 3
Drift__O3_D6a_S: check { O3[D5c, D6a, WithStatement] implies no r: Run | S_Drift[r] } for 3
Drift__O3_D6b_S: check { O3[D5c, D6b, WithStatement] implies no r: Run | S_Drift[r] } for 3
Drift__O3_D6c_S: check { O3[D5c, D6c, WithStatement] implies no r: Run | S_Drift[r] } for 3
Drift__O3_D5a_S: check { O3[D5a, D6c, WithStatement] implies no r: Run | S_Drift[r] } for 3
Drift__O3_D5b_S: check { O3[D5b, D6c, WithStatement] implies no r: Run | S_Drift[r] } for 3
Drift__O4_1: check { O4[1] implies no r: Run | S_Drift[r] } for 3
Drift__all_recommended_N: check { (O1[D2c, D3b, Narrow] and O2[D4c, Narrow] and O3[D5c, D6c, OptionOnly]) implies no r: Run | S_Drift[r] } for 3
Drift__all_recommended_W: check { (O1[D2c, D3b, Wide] and O2[D4c, Wide] and O3[D5c, D6c, WithStatement]) implies no r: Run | S_Drift[r] } for 3
CutProduct__I: run { Version.mode = Inventoried and some r: Run | S_CutProduct[r] } for 3
CutProduct__P: run { Recommended[Wide, WithStatement] and Assume.on = Assumption and some r: Run | S_CutProduct[r] } for 3
CutProduct__P_defect: run { Recommended[Wide, WithStatement] and Assume.on = Assumption and some r: Run | D_Cut[r] } for 3
CutProduct__O1green_D2a_N: check { O1_Green[D2a, Narrow] implies no r: Run | S_CutProduct[r] } for 3
CutProduct__O1green_D2b_N: check { O1_Green[D2b, Narrow] implies no r: Run | S_CutProduct[r] } for 3
CutProduct__O1green_D2c_N: check { O1_Green[D2c, Narrow] implies no r: Run | S_CutProduct[r] } for 3
CutProduct__O1strength_N: check { O1_Strength[Narrow] implies no r: Run | S_CutProduct[r] } for 3
CutProduct__O1aside_D3b_N: check { O1_Aside[D3b, Narrow] implies no r: Run | S_CutProduct[r] } for 3
CutProduct__O2_D4a_N: check { O2[D4a, Narrow] implies no r: Run | S_CutProduct[r] } for 3
CutProduct__O2_D4b_N: check { O2[D4b, Narrow] implies no r: Run | S_CutProduct[r] } for 3
CutProduct__O2_D4c_N: check { O2[D4c, Narrow] implies no r: Run | S_CutProduct[r] } for 3
CutProduct__O1green_D2a_W: check { O1_Green[D2a, Wide] implies no r: Run | S_CutProduct[r] } for 3
CutProduct__O1green_D2b_W: check { O1_Green[D2b, Wide] implies no r: Run | S_CutProduct[r] } for 3
CutProduct__O1green_D2c_W: check { O1_Green[D2c, Wide] implies no r: Run | S_CutProduct[r] } for 3
CutProduct__O1strength_W: check { O1_Strength[Wide] implies no r: Run | S_CutProduct[r] } for 3
CutProduct__O1aside_D3b_W: check { O1_Aside[D3b, Wide] implies no r: Run | S_CutProduct[r] } for 3
CutProduct__O2_D4a_W: check { O2[D4a, Wide] implies no r: Run | S_CutProduct[r] } for 3
CutProduct__O2_D4b_W: check { O2[D4b, Wide] implies no r: Run | S_CutProduct[r] } for 3
CutProduct__O2_D4c_W: check { O2[D4c, Wide] implies no r: Run | S_CutProduct[r] } for 3
CutProduct__O1aside_D3a_W: check { O1_Aside[D3a, Wide] implies no r: Run | S_CutProduct[r] } for 3
CutProduct__O3_D6a_O: check { O3[D5c, D6a, OptionOnly] implies no r: Run | S_CutProduct[r] } for 3
CutProduct__O3_D6b_O: check { O3[D5c, D6b, OptionOnly] implies no r: Run | S_CutProduct[r] } for 3
CutProduct__O3_D6c_O: check { O3[D5c, D6c, OptionOnly] implies no r: Run | S_CutProduct[r] } for 3
CutProduct__O3_D6a_S: check { O3[D5c, D6a, WithStatement] implies no r: Run | S_CutProduct[r] } for 3
CutProduct__O3_D6b_S: check { O3[D5c, D6b, WithStatement] implies no r: Run | S_CutProduct[r] } for 3
CutProduct__O3_D6c_S: check { O3[D5c, D6c, WithStatement] implies no r: Run | S_CutProduct[r] } for 3
CutProduct__O3_D5a_S: check { O3[D5a, D6c, WithStatement] implies no r: Run | S_CutProduct[r] } for 3
CutProduct__O3_D5b_S: check { O3[D5b, D6c, WithStatement] implies no r: Run | S_CutProduct[r] } for 3
CutProduct__O4_1: check { O4[1] implies no r: Run | S_CutProduct[r] } for 3
CutProduct__all_recommended_N: check { (O1[D2c, D3b, Narrow] and O2[D4c, Narrow] and O3[D5c, D6c, OptionOnly]) implies no r: Run | S_CutProduct[r] } for 3
CutProduct__all_recommended_W: check { (O1[D2c, D3b, Wide] and O2[D4c, Wide] and O3[D5c, D6c, WithStatement]) implies no r: Run | S_CutProduct[r] } for 3
CutTauten__I: run { Version.mode = Inventoried and some r: Run | S_CutTauten[r] } for 3
CutTauten__P: run { Recommended[Wide, WithStatement] and Assume.on = Assumption and some r: Run | S_CutTauten[r] } for 3
CutTauten__P_defect: run { Recommended[Wide, WithStatement] and Assume.on = Assumption and some r: Run | D_Cut[r] } for 3
CutTauten__O1green_D2a_N: check { O1_Green[D2a, Narrow] implies no r: Run | S_CutTauten[r] } for 3
CutTauten__O1green_D2b_N: check { O1_Green[D2b, Narrow] implies no r: Run | S_CutTauten[r] } for 3
CutTauten__O1green_D2c_N: check { O1_Green[D2c, Narrow] implies no r: Run | S_CutTauten[r] } for 3
CutTauten__O1strength_N: check { O1_Strength[Narrow] implies no r: Run | S_CutTauten[r] } for 3
CutTauten__O1aside_D3b_N: check { O1_Aside[D3b, Narrow] implies no r: Run | S_CutTauten[r] } for 3
CutTauten__O2_D4a_N: check { O2[D4a, Narrow] implies no r: Run | S_CutTauten[r] } for 3
CutTauten__O2_D4b_N: check { O2[D4b, Narrow] implies no r: Run | S_CutTauten[r] } for 3
CutTauten__O2_D4c_N: check { O2[D4c, Narrow] implies no r: Run | S_CutTauten[r] } for 3
CutTauten__O1green_D2a_W: check { O1_Green[D2a, Wide] implies no r: Run | S_CutTauten[r] } for 3
CutTauten__O1green_D2b_W: check { O1_Green[D2b, Wide] implies no r: Run | S_CutTauten[r] } for 3
CutTauten__O1green_D2c_W: check { O1_Green[D2c, Wide] implies no r: Run | S_CutTauten[r] } for 3
CutTauten__O1strength_W: check { O1_Strength[Wide] implies no r: Run | S_CutTauten[r] } for 3
CutTauten__O1aside_D3b_W: check { O1_Aside[D3b, Wide] implies no r: Run | S_CutTauten[r] } for 3
CutTauten__O2_D4a_W: check { O2[D4a, Wide] implies no r: Run | S_CutTauten[r] } for 3
CutTauten__O2_D4b_W: check { O2[D4b, Wide] implies no r: Run | S_CutTauten[r] } for 3
CutTauten__O2_D4c_W: check { O2[D4c, Wide] implies no r: Run | S_CutTauten[r] } for 3
CutTauten__O1aside_D3a_W: check { O1_Aside[D3a, Wide] implies no r: Run | S_CutTauten[r] } for 3
CutTauten__O3_D6a_O: check { O3[D5c, D6a, OptionOnly] implies no r: Run | S_CutTauten[r] } for 3
CutTauten__O3_D6b_O: check { O3[D5c, D6b, OptionOnly] implies no r: Run | S_CutTauten[r] } for 3
CutTauten__O3_D6c_O: check { O3[D5c, D6c, OptionOnly] implies no r: Run | S_CutTauten[r] } for 3
CutTauten__O3_D6a_S: check { O3[D5c, D6a, WithStatement] implies no r: Run | S_CutTauten[r] } for 3
CutTauten__O3_D6b_S: check { O3[D5c, D6b, WithStatement] implies no r: Run | S_CutTauten[r] } for 3
CutTauten__O3_D6c_S: check { O3[D5c, D6c, WithStatement] implies no r: Run | S_CutTauten[r] } for 3
CutTauten__O3_D5a_S: check { O3[D5a, D6c, WithStatement] implies no r: Run | S_CutTauten[r] } for 3
CutTauten__O3_D5b_S: check { O3[D5b, D6c, WithStatement] implies no r: Run | S_CutTauten[r] } for 3
CutTauten__O4_1: check { O4[1] implies no r: Run | S_CutTauten[r] } for 3
CutTauten__all_recommended_N: check { (O1[D2c, D3b, Narrow] and O2[D4c, Narrow] and O3[D5c, D6c, OptionOnly]) implies no r: Run | S_CutTauten[r] } for 3
CutTauten__all_recommended_W: check { (O1[D2c, D3b, Wide] and O2[D4c, Wide] and O3[D5c, D6c, WithStatement]) implies no r: Run | S_CutTauten[r] } for 3
Marker__I: run { Version.mode = Inventoried and some r: Run | S_Marker[r] } for 3
Marker__P: run { Recommended[Wide, WithStatement] and Assume.on = Assumption and some r: Run | S_Marker[r] } for 3
Marker__P_defect: run { Recommended[Wide, WithStatement] and Assume.on = Assumption and some r: Run | D_Marker[r] } for 3
Marker__O1green_D2a_N: check { O1_Green[D2a, Narrow] implies no r: Run | S_Marker[r] } for 3
Marker__O1green_D2b_N: check { O1_Green[D2b, Narrow] implies no r: Run | S_Marker[r] } for 3
Marker__O1green_D2c_N: check { O1_Green[D2c, Narrow] implies no r: Run | S_Marker[r] } for 3
Marker__O1strength_N: check { O1_Strength[Narrow] implies no r: Run | S_Marker[r] } for 3
Marker__O1aside_D3b_N: check { O1_Aside[D3b, Narrow] implies no r: Run | S_Marker[r] } for 3
Marker__O2_D4a_N: check { O2[D4a, Narrow] implies no r: Run | S_Marker[r] } for 3
Marker__O2_D4b_N: check { O2[D4b, Narrow] implies no r: Run | S_Marker[r] } for 3
Marker__O2_D4c_N: check { O2[D4c, Narrow] implies no r: Run | S_Marker[r] } for 3
Marker__O1green_D2a_W: check { O1_Green[D2a, Wide] implies no r: Run | S_Marker[r] } for 3
Marker__O1green_D2b_W: check { O1_Green[D2b, Wide] implies no r: Run | S_Marker[r] } for 3
Marker__O1green_D2c_W: check { O1_Green[D2c, Wide] implies no r: Run | S_Marker[r] } for 3
Marker__O1strength_W: check { O1_Strength[Wide] implies no r: Run | S_Marker[r] } for 3
Marker__O1aside_D3b_W: check { O1_Aside[D3b, Wide] implies no r: Run | S_Marker[r] } for 3
Marker__O2_D4a_W: check { O2[D4a, Wide] implies no r: Run | S_Marker[r] } for 3
Marker__O2_D4b_W: check { O2[D4b, Wide] implies no r: Run | S_Marker[r] } for 3
Marker__O2_D4c_W: check { O2[D4c, Wide] implies no r: Run | S_Marker[r] } for 3
Marker__O1aside_D3a_W: check { O1_Aside[D3a, Wide] implies no r: Run | S_Marker[r] } for 3
Marker__O3_D6a_O: check { O3[D5c, D6a, OptionOnly] implies no r: Run | S_Marker[r] } for 3
Marker__O3_D6b_O: check { O3[D5c, D6b, OptionOnly] implies no r: Run | S_Marker[r] } for 3
Marker__O3_D6c_O: check { O3[D5c, D6c, OptionOnly] implies no r: Run | S_Marker[r] } for 3
Marker__O3_D6a_S: check { O3[D5c, D6a, WithStatement] implies no r: Run | S_Marker[r] } for 3
Marker__O3_D6b_S: check { O3[D5c, D6b, WithStatement] implies no r: Run | S_Marker[r] } for 3
Marker__O3_D6c_S: check { O3[D5c, D6c, WithStatement] implies no r: Run | S_Marker[r] } for 3
Marker__O3_D5a_S: check { O3[D5a, D6c, WithStatement] implies no r: Run | S_Marker[r] } for 3
Marker__O3_D5b_S: check { O3[D5b, D6c, WithStatement] implies no r: Run | S_Marker[r] } for 3
Marker__O4_1: check { O4[1] implies no r: Run | S_Marker[r] } for 3
Marker__all_recommended_N: check { (O1[D2c, D3b, Narrow] and O2[D4c, Narrow] and O3[D5c, D6c, OptionOnly]) implies no r: Run | S_Marker[r] } for 3
Marker__all_recommended_W: check { (O1[D2c, D3b, Wide] and O2[D4c, Wide] and O3[D5c, D6c, WithStatement]) implies no r: Run | S_Marker[r] } for 3
Pin__I: run { Version.mode = Inventoried and some r: Run | S_Pin[r] } for 3
Pin__P: run { Recommended[Wide, WithStatement] and Assume.on = Assumption and some r: Run | S_Pin[r] } for 3
Pin__P_defect: run { Recommended[Wide, WithStatement] and Assume.on = Assumption and some r: Run | D_Pin[r] } for 3
Pin__O1green_D2a_N: check { O1_Green[D2a, Narrow] implies no r: Run | S_Pin[r] } for 3
Pin__O1green_D2b_N: check { O1_Green[D2b, Narrow] implies no r: Run | S_Pin[r] } for 3
Pin__O1green_D2c_N: check { O1_Green[D2c, Narrow] implies no r: Run | S_Pin[r] } for 3
Pin__O1strength_N: check { O1_Strength[Narrow] implies no r: Run | S_Pin[r] } for 3
Pin__O1aside_D3b_N: check { O1_Aside[D3b, Narrow] implies no r: Run | S_Pin[r] } for 3
Pin__O2_D4a_N: check { O2[D4a, Narrow] implies no r: Run | S_Pin[r] } for 3
Pin__O2_D4b_N: check { O2[D4b, Narrow] implies no r: Run | S_Pin[r] } for 3
Pin__O2_D4c_N: check { O2[D4c, Narrow] implies no r: Run | S_Pin[r] } for 3
Pin__O1green_D2a_W: check { O1_Green[D2a, Wide] implies no r: Run | S_Pin[r] } for 3
Pin__O1green_D2b_W: check { O1_Green[D2b, Wide] implies no r: Run | S_Pin[r] } for 3
Pin__O1green_D2c_W: check { O1_Green[D2c, Wide] implies no r: Run | S_Pin[r] } for 3
Pin__O1strength_W: check { O1_Strength[Wide] implies no r: Run | S_Pin[r] } for 3
Pin__O1aside_D3b_W: check { O1_Aside[D3b, Wide] implies no r: Run | S_Pin[r] } for 3
Pin__O2_D4a_W: check { O2[D4a, Wide] implies no r: Run | S_Pin[r] } for 3
Pin__O2_D4b_W: check { O2[D4b, Wide] implies no r: Run | S_Pin[r] } for 3
Pin__O2_D4c_W: check { O2[D4c, Wide] implies no r: Run | S_Pin[r] } for 3
Pin__O1aside_D3a_W: check { O1_Aside[D3a, Wide] implies no r: Run | S_Pin[r] } for 3
Pin__O3_D6a_O: check { O3[D5c, D6a, OptionOnly] implies no r: Run | S_Pin[r] } for 3
Pin__O3_D6b_O: check { O3[D5c, D6b, OptionOnly] implies no r: Run | S_Pin[r] } for 3
Pin__O3_D6c_O: check { O3[D5c, D6c, OptionOnly] implies no r: Run | S_Pin[r] } for 3
Pin__O3_D6a_S: check { O3[D5c, D6a, WithStatement] implies no r: Run | S_Pin[r] } for 3
Pin__O3_D6b_S: check { O3[D5c, D6b, WithStatement] implies no r: Run | S_Pin[r] } for 3
Pin__O3_D6c_S: check { O3[D5c, D6c, WithStatement] implies no r: Run | S_Pin[r] } for 3
Pin__O3_D5a_S: check { O3[D5a, D6c, WithStatement] implies no r: Run | S_Pin[r] } for 3
Pin__O3_D5b_S: check { O3[D5b, D6c, WithStatement] implies no r: Run | S_Pin[r] } for 3
Pin__O4_1: check { O4[1] implies no r: Run | S_Pin[r] } for 3
Pin__all_recommended_N: check { (O1[D2c, D3b, Narrow] and O2[D4c, Narrow] and O3[D5c, D6c, OptionOnly]) implies no r: Run | S_Pin[r] } for 3
Pin__all_recommended_W: check { (O1[D2c, D3b, Wide] and O2[D4c, Wide] and O3[D5c, D6c, WithStatement]) implies no r: Run | S_Pin[r] } for 3
Fix__I: run { Version.mode = Inventoried and some r: Run | S_Fix[r] } for 3
Fix__P: run { Recommended[Wide, WithStatement] and Assume.on = Assumption and some r: Run | S_Fix[r] } for 3
Fix__P_defect: run { Recommended[Wide, WithStatement] and Assume.on = Assumption and some r: Run | D_Fix[r] } for 3
Fix__O1green_D2a_N: check { O1_Green[D2a, Narrow] implies no r: Run | S_Fix[r] } for 3
Fix__O1green_D2b_N: check { O1_Green[D2b, Narrow] implies no r: Run | S_Fix[r] } for 3
Fix__O1green_D2c_N: check { O1_Green[D2c, Narrow] implies no r: Run | S_Fix[r] } for 3
Fix__O1strength_N: check { O1_Strength[Narrow] implies no r: Run | S_Fix[r] } for 3
Fix__O1aside_D3b_N: check { O1_Aside[D3b, Narrow] implies no r: Run | S_Fix[r] } for 3
Fix__O2_D4a_N: check { O2[D4a, Narrow] implies no r: Run | S_Fix[r] } for 3
Fix__O2_D4b_N: check { O2[D4b, Narrow] implies no r: Run | S_Fix[r] } for 3
Fix__O2_D4c_N: check { O2[D4c, Narrow] implies no r: Run | S_Fix[r] } for 3
Fix__O1green_D2a_W: check { O1_Green[D2a, Wide] implies no r: Run | S_Fix[r] } for 3
Fix__O1green_D2b_W: check { O1_Green[D2b, Wide] implies no r: Run | S_Fix[r] } for 3
Fix__O1green_D2c_W: check { O1_Green[D2c, Wide] implies no r: Run | S_Fix[r] } for 3
Fix__O1strength_W: check { O1_Strength[Wide] implies no r: Run | S_Fix[r] } for 3
Fix__O1aside_D3b_W: check { O1_Aside[D3b, Wide] implies no r: Run | S_Fix[r] } for 3
Fix__O2_D4a_W: check { O2[D4a, Wide] implies no r: Run | S_Fix[r] } for 3
Fix__O2_D4b_W: check { O2[D4b, Wide] implies no r: Run | S_Fix[r] } for 3
Fix__O2_D4c_W: check { O2[D4c, Wide] implies no r: Run | S_Fix[r] } for 3
Fix__O1aside_D3a_W: check { O1_Aside[D3a, Wide] implies no r: Run | S_Fix[r] } for 3
Fix__O3_D6a_O: check { O3[D5c, D6a, OptionOnly] implies no r: Run | S_Fix[r] } for 3
Fix__O3_D6b_O: check { O3[D5c, D6b, OptionOnly] implies no r: Run | S_Fix[r] } for 3
Fix__O3_D6c_O: check { O3[D5c, D6c, OptionOnly] implies no r: Run | S_Fix[r] } for 3
Fix__O3_D6a_S: check { O3[D5c, D6a, WithStatement] implies no r: Run | S_Fix[r] } for 3
Fix__O3_D6b_S: check { O3[D5c, D6b, WithStatement] implies no r: Run | S_Fix[r] } for 3
Fix__O3_D6c_S: check { O3[D5c, D6c, WithStatement] implies no r: Run | S_Fix[r] } for 3
Fix__O3_D5a_S: check { O3[D5a, D6c, WithStatement] implies no r: Run | S_Fix[r] } for 3
Fix__O3_D5b_S: check { O3[D5b, D6c, WithStatement] implies no r: Run | S_Fix[r] } for 3
Fix__O4_1: check { O4[1] implies no r: Run | S_Fix[r] } for 3
Fix__all_recommended_N: check { (O1[D2c, D3b, Narrow] and O2[D4c, Narrow] and O3[D5c, D6c, OptionOnly]) implies no r: Run | S_Fix[r] } for 3
Fix__all_recommended_W: check { (O1[D2c, D3b, Wide] and O2[D4c, Wide] and O3[D5c, D6c, WithStatement]) implies no r: Run | S_Fix[r] } for 3
Spread__I: run { Version.mode = Inventoried and some r: Run | S_Spread[r] } for 3
Spread__P: run { Recommended[Wide, WithStatement] and Assume.on = Assumption and some r: Run | S_Spread[r] } for 3
Spread__P_defect: run { Recommended[Wide, WithStatement] and Assume.on = Assumption and some r: Run | D_Spread[r] } for 3
Spread__O1green_D2a_N: check { O1_Green[D2a, Narrow] implies no r: Run | S_Spread[r] } for 3
Spread__O1green_D2b_N: check { O1_Green[D2b, Narrow] implies no r: Run | S_Spread[r] } for 3
Spread__O1green_D2c_N: check { O1_Green[D2c, Narrow] implies no r: Run | S_Spread[r] } for 3
Spread__O1strength_N: check { O1_Strength[Narrow] implies no r: Run | S_Spread[r] } for 3
Spread__O1aside_D3b_N: check { O1_Aside[D3b, Narrow] implies no r: Run | S_Spread[r] } for 3
Spread__O2_D4a_N: check { O2[D4a, Narrow] implies no r: Run | S_Spread[r] } for 3
Spread__O2_D4b_N: check { O2[D4b, Narrow] implies no r: Run | S_Spread[r] } for 3
Spread__O2_D4c_N: check { O2[D4c, Narrow] implies no r: Run | S_Spread[r] } for 3
Spread__O1green_D2a_W: check { O1_Green[D2a, Wide] implies no r: Run | S_Spread[r] } for 3
Spread__O1green_D2b_W: check { O1_Green[D2b, Wide] implies no r: Run | S_Spread[r] } for 3
Spread__O1green_D2c_W: check { O1_Green[D2c, Wide] implies no r: Run | S_Spread[r] } for 3
Spread__O1strength_W: check { O1_Strength[Wide] implies no r: Run | S_Spread[r] } for 3
Spread__O1aside_D3b_W: check { O1_Aside[D3b, Wide] implies no r: Run | S_Spread[r] } for 3
Spread__O2_D4a_W: check { O2[D4a, Wide] implies no r: Run | S_Spread[r] } for 3
Spread__O2_D4b_W: check { O2[D4b, Wide] implies no r: Run | S_Spread[r] } for 3
Spread__O2_D4c_W: check { O2[D4c, Wide] implies no r: Run | S_Spread[r] } for 3
Spread__O1aside_D3a_W: check { O1_Aside[D3a, Wide] implies no r: Run | S_Spread[r] } for 3
Spread__O3_D6a_O: check { O3[D5c, D6a, OptionOnly] implies no r: Run | S_Spread[r] } for 3
Spread__O3_D6b_O: check { O3[D5c, D6b, OptionOnly] implies no r: Run | S_Spread[r] } for 3
Spread__O3_D6c_O: check { O3[D5c, D6c, OptionOnly] implies no r: Run | S_Spread[r] } for 3
Spread__O3_D6a_S: check { O3[D5c, D6a, WithStatement] implies no r: Run | S_Spread[r] } for 3
Spread__O3_D6b_S: check { O3[D5c, D6b, WithStatement] implies no r: Run | S_Spread[r] } for 3
Spread__O3_D6c_S: check { O3[D5c, D6c, WithStatement] implies no r: Run | S_Spread[r] } for 3
Spread__O3_D5a_S: check { O3[D5a, D6c, WithStatement] implies no r: Run | S_Spread[r] } for 3
Spread__O3_D5b_S: check { O3[D5b, D6c, WithStatement] implies no r: Run | S_Spread[r] } for 3
Spread__O4_1: check { O4[1] implies no r: Run | S_Spread[r] } for 3
Spread__all_recommended_N: check { (O1[D2c, D3b, Narrow] and O2[D4c, Narrow] and O3[D5c, D6c, OptionOnly]) implies no r: Run | S_Spread[r] } for 3
Spread__all_recommended_W: check { (O1[D2c, D3b, Wide] and O2[D4c, Wide] and O3[D5c, D6c, WithStatement]) implies no r: Run | S_Spread[r] } for 3

// The world in #372 is not tied today; W1 with that as an assumption, W0 without it (after Q4).
HiddenByWorld__I: run { Version.mode = Inventoried and some r: Run | S_HiddenByWorld[r] } for 3
HiddenByWorld__P: run { Recommended[Wide, WithStatement] and Assume.on = Assumption and some r: Run | S_HiddenByWorld[r] } for 3
HiddenByWorld__P_defect: run { Recommended[Wide, WithStatement] and Assume.on = Assumption and some r: Run | D_HiddenByWorld[r] } for 3
HiddenByWorld__O2_D4a_N_W1: check { WorldsNotTied in Assume.on and O2[D4a, Narrow] implies no r: Run | S_HiddenByWorld[r] } for 3
HiddenByWorld__O2_D4a_N_W0: check { O2[D4a, Narrow] implies no r: Run | S_HiddenByWorld[r] } for 3
HiddenByWorld__O2_D4b_N_W1: check { WorldsNotTied in Assume.on and O2[D4b, Narrow] implies no r: Run | S_HiddenByWorld[r] } for 3
HiddenByWorld__O2_D4b_N_W0: check { O2[D4b, Narrow] implies no r: Run | S_HiddenByWorld[r] } for 3
HiddenByWorld__O2_D4c_N_W1: check { WorldsNotTied in Assume.on and O2[D4c, Narrow] implies no r: Run | S_HiddenByWorld[r] } for 3
HiddenByWorld__O2_D4c_N_W0: check { O2[D4c, Narrow] implies no r: Run | S_HiddenByWorld[r] } for 3
HiddenByWorld__O2_D4a_W_W1: check { WorldsNotTied in Assume.on and O2[D4a, Wide] implies no r: Run | S_HiddenByWorld[r] } for 3
HiddenByWorld__O2_D4a_W_W0: check { O2[D4a, Wide] implies no r: Run | S_HiddenByWorld[r] } for 3
HiddenByWorld__O2_D4b_W_W1: check { WorldsNotTied in Assume.on and O2[D4b, Wide] implies no r: Run | S_HiddenByWorld[r] } for 3
HiddenByWorld__O2_D4b_W_W0: check { O2[D4b, Wide] implies no r: Run | S_HiddenByWorld[r] } for 3
HiddenByWorld__O2_D4c_W_W1: check { WorldsNotTied in Assume.on and O2[D4c, Wide] implies no r: Run | S_HiddenByWorld[r] } for 3
HiddenByWorld__O2_D4c_W_W0: check { O2[D4c, Wide] implies no r: Run | S_HiddenByWorld[r] } for 3

/* The pin lowered to a shipped version: the tool that should count is the one that was replaced. */
Pin_to_old_tool: run { Assume.on = Assumption and some r: Run | D_Pin[r] and r in Green
  and r.on.prior.pin.mode = Proposed and r.on.pin.mode = Inventoried } for 3
