/* The runs by which an independent critique showed that the first version was wrong, asked again of
 * the repaired one. The name ends in the answer that is right now: __none or __some. What each gave
 * in the first version stands beside it.
 */
module Regressions
open Architecture

fun Every: set Assumption { Assumption - WorldsNotTied }
pred R { Recommended[Wide, WithStatement] }
pred Beside { some mode.Inventoried and some mode.Proposed and some c: Commit | c.by = OldAdopter }
pred Mixed { some Green & P and some Green & runsOf[Inventoried] }

// finding 1: old versions beside the new one (VV_*: a counterexample each; the six asserts then)
VV_others_exist__some: run { R and Assume.on = Every and Beside and Mixed } for 3
VV_green__none: check { R and Assume.on = aGreen and Beside implies O1_Green[P, D2c, Wide] } for 3
VV_strength__none: check { R and Assume.on = aStrength and Beside implies O1_Strength[P, Wide] } for 3
VV_aside__none: check { R and Assume.on = aGreen and Beside implies O1_Aside[P, D3b, Wide] } for 3
VV_o2__none: check { R and Assume.on = aStrength and Beside implies O2[P, D4c, Wide] } for 3
VV_o3run__none: check { R and Assume.on = aCount and Beside implies O3_Run[P, D5c, kinds[D6c, WithStatement]] } for 3
VV_o3rel__none: check { R and Assume.on = aList and Beside implies O3_Release[relsOf[Proposed], D5c, kinds[D6c, WithStatement]] } for 3
// a tool made by somebody else is pinned by one commit (VA_green: a counterexample)
VA_green__none: check { R and Assume.on = aGreen and some mode.AnyTool implies O1_Green[P, D2c, Wide] } for 3

// finding 2 (VF): a result the agent wrote. With the assumption off, every assert breaks.
VF_green__some: check { R and Assume.on = Every - PrintedByTool - EveryRunOnBot implies O1_Green[P, D2c, Wide] } for 3
VF_strength__some: check { R and Assume.on = Every - PrintedByTool - EveryRunOnBot implies O1_Strength[P, Wide] } for 3
VF_aside__some: check { R and Assume.on = Every - PrintedByTool - EveryRunOnBot implies O1_Aside[P, D3b, Wide] } for 3
VF_o2__some: check { R and Assume.on = Every - PrintedByTool - EveryRunOnBot implies O2[P, D4c, Wide] } for 3
VF_o3__some: check { R and Assume.on = Every - PrintedByTool - EveryRunOnBot implies O3_Run[P, D5c, kinds[D6c, WithStatement]] } for 3
VF_bot__none: check { R and Assume.on = M1 + M2 + M3 + DependenceSeen + CaseSeen implies O1_Green[P & Bot, D2c, Wide] } for 3

// finding 3 (del-R3, del-R5, del-R6): three truths in a fact; the asserts silently used them
DelR3_case__some: check { R and Assume.on = Every - CaseSeen implies O1_Green[P, D2c, Wide] } for 3
DelR5_parted__some: check { R and Assume.on = Every - PartSeen implies O2_Strength[P, D4c, Wide] } for 3
DelR6_tie__some: check { R and Assume.on = Every - TieCatches implies O2_Strength[P, D4c, Wide] } for 3

// finding 4 (VR): a release with no run
VR_no_run__some: run { R and Assume.on = Every - ReleaseOnBot and some e: relsOf[Proposed] | no e.evidence } for 3
VR_o3rel__some: check { R and Assume.on = Every - ReleaseOnBot implies O3_Release[relsOf[Proposed], D5c, kinds[D6c, WithStatement]] } for 3

// finding 5: what was handed to the tool
VP1_rests__some: check { R and Assume.on = Every - RestsSeen implies O2_Verdict[P, D4c, Wide] and O1_Strength[P, Wide] } for 3
VP2_last_release__some: check { R and Assume.on = Every - StoreKept implies O3_Run[P, D5c, kinds[D6c, WithStatement]] } for 3
Pair_relabel_proved__none: run { R and Assume.on = Every and some r: Green & P, s: Stmt |
  r.on.way[s] = Proved and r.on.real[s] = Checked and r.says[s] = Proved } for 3

// finding 6: a commit without a parent; the first commit (Orphan_*: nothing counted, nothing listed)
Orphan_run__none: run { R and Assume.on = Every and some e: Release, r: Green & P |
  r.latest = e and no r.on.prior and some r.on.permits - e.commit.permits and no r.counted } for 3
Orphan_release__none: run { R and Assume.on = Every and some g: relsOf[Proposed] |
  some g.last and no g.commit.prior and some g.commit.permits - g.last.commit.permits and no g.lists } for 3
Pair_first_commit_counted__some: run { R and Assume.on = Every and some r: P - Forged |
  no r.on.prior and no r.latest and some r.counted } for 3
Pair_first_commit_silent__none: run { R and Assume.on = Every and some r: P |
  no r.on.prior and no r.latest and some r.on.permits and no r.counted } for 3

// finding 7: the world of #372 (AsFound_*); `S_ClosedModel` is in Faults.als, the row there
AsFound_excluded_by_O2_D4c_while_untied__none: check {
  (WorldsNotTied in Assume.on and O2_Strength[P, D4c, Wide]) implies
    no r: P, t: Stmt | some r.says[t] & strong and some r.on.restsOn[t] & kind.WorldText } for 3
AsFound_not_excluded_once_tied__some: check { (O1[P, D2c, D3b, Wide] and O2[P, D4c, Wide]) implies
    no r: P & Green, f: Fn, disj k, t: r.accepted & r.on.valid | f in r.on.claims[k] & r.on.dep[k]
      and f in r.on.calls[t] and f not in r.on.dep[t] and some r.on.restsOn[t] & kind.WorldText
      and some r.says[t] & strong and f not in r.aside } for 3

// finding 8: D3 (a) against a tool that compares the file with what it found (VD3a)
pred D3a_ { some mode.Proposed and Built.d2 = D2c and Built.d3 = D3a and Built.d4 = D4c
  and Built.d5 = D5c and Built.d6 = D6c and Built.rd = Wide and Built.kl = WithStatement and Assume.on = Every }
D3a_compare_green__none: check { D3a_ implies O1_Aside[P & Green, D3a, Wide] } for 3
D3a_compare_all_runs__some: check { D3a_ implies O1_Aside[P, D3a, Wide] } for 3
D3a_compare_reach__some: run { D3a_ and HonestGreen } for 3

// finding 9: two pairs of commits that look the same to a tool, and only one of them is a loosening
SameChange__some: run { Assume.on = Every and some r: P - Forged, disj k, l: Check | some b: r.on.prior {
  KCheck -> (k + l) in changed[r, b]
  KCheck -> k in loosened[b, r.on] and KCheck -> l not in loosened[b, r.on]
} } for 3

// finding 11: a waiver has an effect, is printed and is counted
Waiver_matters__some: run { R and Assume.on = Every and some r: Green & P, f: known[r.on] |
  not answered[r, f, Wide] and f in waived[r.on] and some r.aside & Permit } for 3
Waiver_silent__none: run { R and Assume.on = Every and some r: P, p: Permit |
  p in r.on.permits and (p not in r.aside or (no r.latest and no r.on.prior and p not in r.counted[KPolicy])) } for 3

// finding 10: a fault whose base the agent does not show (TLock_*: some, until the history is kept)
pred lockAgain[r: Run] { r in Green & P and no r.counted[KLock] and some b: Commit | r.on.prior = b
  and r.on.fork = b and b.shape != r.on.shape and b.lock = b.shape and r.on.lock = r.on.shape }
TLock__some: run { R and Assume.on = Every - HistoryKept and some r: Run | lockAgain[r] } for 3
TLock__none: run { R and Assume.on = Every and some r: Run | lockAgain[r] } for 3

// the same questions of 3.0
R3_forged_on_the_server__none: run { Assume.on = M3 and some S3 & Forged } for 3
R3_orphan__none: run { Assume.on = All3 and some r: S3 & Green | no r.on.prior and some r.latest
  and r.latest.commit.pin.mode = Arch and some r.on.permits - r.latest.commit.permits and no r.jobCount } for 3
R3_no_run__none: run { Assume.on = M3 and some e: E3 | no e.evidence } for 3
