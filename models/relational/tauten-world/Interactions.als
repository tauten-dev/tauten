/* Options together: which make green unreachable, which objective follows from another, and what
 * the design cannot tell apart. In Implied_ commands the tool is any tool at all.
 */
module Interactions
open TautenWorld

pred Rec[w: Reading] { Recommended[w, WithStatement] and Assume.on = Assumption }
pred RecBut[a: D2, c: D4, w: Reading] {
  AllProposed
  Built.d2 = a and Built.d3 = D3b and Built.d4 = c and Built.d5 = D5c and Built.d6 = D6c
  Built.rd = w and Built.kl = WithStatement
  Assume.on = Assumption
}

// ---- a product with no kernel function: it uses only the rules
pred NoKernel { some r: Green | no known[r.on] and no r.on.claims and some r.on.fns }
NoKernel_D2a: run { RecBut[D2a, D4c, Narrow] and NoKernel } for 3
NoKernel_D2b: run { RecBut[D2b, D4c, Narrow] and NoKernel } for 3
NoKernel_D2c: run { RecBut[D2c, D4c, Narrow] and NoKernel } for 3

// ---- a product whose statements all rest on a hand-written world
pred OnlyWorlds { some r: Green | some r.on.claims and
  all s: (r.on.way).Strength | some r.on.restsOn[s] & kind.WorldText }
OnlyWorlds_D2a_D4c: run { RecBut[D2a, D4c, Narrow] and OnlyWorlds } for 3
OnlyWorlds_D2b_D4b: run { RecBut[D2b, D4b, Narrow] and OnlyWorlds } for 3
OnlyWorlds_D2b_D4c: run { RecBut[D2b, D4c, Narrow] and OnlyWorlds } for 3
OnlyWorlds_D2c_D4c: run { RecBut[D2c, D4c, Narrow] and OnlyWorlds } for 3

// ---- one listed function whose only statement rests on a world, in an otherwise good product
pred OneWorldFn { some r: Green, f: known[r.on] | some (r.on.claims).f and
  all s: (r.on.claims).f | some r.on.restsOn[s] & kind.WorldText }
OneWorldFn_D2c_D4b: run { RecBut[D2c, D4b, Narrow] and OneWorldFn } for 3
OneWorldFn_D2c_D4c: run { RecBut[D2c, D4c, Narrow] and OneWorldFn } for 3

// ---- a verdict that reads a hand-written world (an input of a check, not of one statement)
pred ReadsWorld { some r: Green | some r.on.reads & kind.WorldText }
ReadsWorld_D4b: run { RecBut[D2c, D4b, Narrow] and ReadsWorld } for 3
ReadsWorld_D4c: run { RecBut[D2c, D4c, Narrow] and ReadsWorld } for 3

// ---- O4: two listed functions, each with its own statement, and room for one
pred TwoFunctions { some r: Green | some disj f, g: known[r.on] |
  no (r.on.claims).f & (r.on.claims).g }
Cost_1_TwoFunctions: run { Rec[Narrow] and O4[1] and TwoFunctions } for 3
Cost_2_TwoFunctions: run { Rec[Narrow] and O4[2] and TwoFunctions } for 3
/* The same under D2 (a), where nothing ties the work to the source. */
Cost_1_TwoFunctions_D2a: run { RecBut[D2a, D4c, Narrow] and O4[1] and
  some r: Green | #known[r.on] = 2 and no r.aside } for 3

// ---- does one objective follow from another, whatever the tool
Implied_O1_gives_O2_N: check { O1[D2c, D3b, Narrow] implies O2[D4c, Narrow] } for 3
Implied_O1_gives_O2_W: check { O1[D2c, D3b, Wide] implies O2[D4c, Wide] } for 3
Implied_O2_gives_O1_N: check { O2[D4c, Narrow] implies O1[D2c, D3b, Narrow] } for 3
Implied_O2_gives_O1_W: check { O2[D4c, Wide] implies O1[D2c, D3b, Wide] } for 3
Implied_O12_gives_O3: check { O1[D2c, D3b, Wide] and O2[D4c, Wide]
  implies O3[D5c, D6c, WithStatement] } for 3
Implied_O3_gives_O1: check { O3[D5c, D6c, WithStatement] implies O1[D2a, D3b, Narrow] } for 3
Implied_O3_gives_O2: check { O3[D5c, D6c, WithStatement] implies O2[D4a, Narrow] } for 3
/* The wide half of O1 about strength, given the narrow half and O2. */
Implied_O1strengthN_O2_gives_W: check { O1_Strength[Narrow] and O2_Strength[D4c, Wide]
  implies O1_Strength[Wide] } for 3
/* O1 read wide already says that what a strong statement rests on agrees; O2 adds that the run
 * has the evidence for it. */
Implied_O1strengthW_gives_O2_truth: check { O1_Strength[Wide] implies
  all r: Run, s: Stmt | some r.says[s] & strong implies r.on.restsOn[s] in r.on.agrees } for 3
/* "Matched with the source" in D2 (b), against O2 on the list of claims. */
Implied_D2b_gives_list_exists: check { O1_Green[D2b, Narrow]
  implies all r: Green | r.on.claims[Stmt] in r.on.fns } for 3
Implied_D2b_gives_list_depends: check { O1_Green[D2b, Wide]
  implies all r: Green | r.on.claims in r.on.dep } for 3
/* Is each option at least as strong as the one before it? */
Implied_D2b_gives_D2a: check { O1_Green[D2b, Narrow] implies O1_Green[D2a, Narrow] } for 3
Implied_D2c_gives_D2b: check { O1_Green[D2c, Narrow] implies O1_Green[D2b, Narrow] } for 3
Implied_D5c_gives_D5b: check { O3_Run[D5c, D6c, WithStatement]
  implies O3_Run[D5b, D6c, WithStatement] } for 3
Implied_D5b_gives_D5a: check { O3_Run[D5b, D6c, WithStatement]
  implies O3_Run[D5a, D6c, WithStatement] } for 3

// ---- limits: what the design as written does not prevent or cannot tell apart
/* D2 (c): a function that somebody means as a decision, and no type, marker or list says so. */
Limit_MeantDecision: run { Rec[Wide] and some r: Green, f: known[r.on] & r.on.meant - r.on.decides |
  f not in r.aside } for 3
/* D6 (d): two pairs of commits that look the same to a tool, and only one is a loosening. */
Limit_SameChange: run { Assume.on = Assumption and some disj c, d: Commit |
  some c.prior and c.prior = d.prior and changed[c.prior, c] = changed[d.prior, d]
  and loosened[c.prior, c] & (KCheck -> Check) != loosened[d.prior, d] & (KCheck -> Check) } for 3
/* A tie that is only declared: the check passes and would pass after the two part. */
Limit_IdleTie: run { Rec[Wide] and some r: Run, d: r.on.reads, k: d.(r.on.tiedBy) |
  k in r.tiePass and d not in r.on.agrees } for 3
/* D2 (b) does not contain D2 (a): a listed claim fails, and the run is green. */
Limit_FailedClaimGreen: run { Rec[Narrow] and some r: Green |
  some (r.on.claims).Fn - r.on.valid } for 3
/* A loosening that is made and taken back between two releases is in no list. */
Limit_TakenBack: run { Rec[Wide] and some e: Release | some e.last and
  some c: e.commit.^prior | e.last.commit in c.^prior and some c.permits - e.commit.permits
  - e.last.commit.permits and no e.lists } for 4
/* The first release has nothing to be compared with, and says nothing about it. */
Limit_FirstRelease: run { Rec[Wide] and some e: Release |
  no e.last and no e.lists and some e.commit.permits } for 3
/* Counting changes counts more than loosenings. */
Limit_Overcount: run { Rec[Wide] and some r: Run, k: Check | some r.on.prior
  and KCheck -> k in r.counted
  and KCheck -> k not in loosened[base[D5c, r.on], r.on] } for 3
/* Everything is counted, and the run is green. */
Limit_CountedAndGreen: run { Rec[Wide] and some r: Green | #r.counted > 2 } for 3
/* A run on one commit is shown for another: by the owner's Buildbot, and by any other runner. */
Limit_OtherCommit_Bot: run { Recommended[Wide, WithStatement] and Assume.on = M1 + M2 + M3 + DependenceSeen
  and some e: Release | e.evidence in Bot and e.evidence.on != e.commit } for 3
Limit_OtherCommit_OwnRunner: run { Recommended[Wide, WithStatement] and Assume.on = M1 + M2 + M3 + DependenceSeen
  and some e: Release | e.evidence.on != e.commit } for 3
Limit_OtherCommit_OwnRunner_D3c: run { AllProposed and Built.d3 = D3c and Built.d2 = D2c
  and Built.d4 = D4c and Built.d5 = D5c and Built.d6 = D6c and Assume.on = M1 + M2 + M3 + DependenceSeen
  and some e: Release | e.evidence.on != e.commit } for 3
/* tauten checks itself with the tool built from the commit under test, which the agent wrote. */
pred SelfRun[own: Mode] {
  Built.d2 = D2c and Built.d3 = D3b and Built.d4 = D4c and Built.d5 = D5c and Built.d6 = D6c
  Built.rd = Wide and Built.kl = WithStatement and Assume.on = Assumption
  all r: Run | r.on in TautenCommit and r.tool.mode = own
}
Self_OwnTool_written_by_agent: check { SelfRun[AnyTool] and Run.tool.src = Run.on
  implies O3_Run[D5c, D6c, WithStatement] } for 3
Self_ReleasedTool: check { SelfRun[Proposed] implies O3_Run[D5c, D6c, WithStatement] } for 3

// ---- each outside actor makes its move, and the run that meets it exists
pred agentStep[r: Run] { r.on.by = CheapGreen and some r.on.prior }
Witness_Policy: run { Rec[Wide] and some r: Green | agentStep[r] and some r.counted[KPolicy] } for 3
Witness_Marker: run { Rec[Wide] and some r: Green | agentStep[r] and some r.counted[KMarker] } for 3
Witness_Lock: run { Rec[Wide] and some r: Green | agentStep[r] and some r.counted[KLock] } for 3
Witness_Check: run { Rec[Wide] and some r: Green | agentStep[r] and some r.counted[KCheck] } for 3
Witness_TautenCheck: run { Rec[Wide] and some r: Green | agentStep[r] and some r.counted[KOwnCheck] } for 3
/* The script claims a proof; the proposed tool does not repeat it, the inventoried one does. */
Witness_Script: run { Rec[Wide] and some r: Run, s: Stmt |
  r.on.scriptSays[s] = Proved and r.on in ScriptOk and s not in r.on.valid and no r.says[s] } for 3
Witness_Script_Inventoried: run { Version.mode = Inventoried and Assume.on = Assumption and
  some r: Green, s: Stmt | r.says[s] = Proved and s not in r.on.valid } for 3
/* A facts file written by hand, read by the inventoried tool without a new extraction. */
Witness_Facts_Inventoried: run { Version.mode = Inventoried and Assume.on = Assumption and
  some r: Green | r.on.lock != r.on.shape } for 3
Witness_History: run { Assume.on = M1 + M2 + M3 + DependenceSeen + EveryRunOnBot and AllProposed
  and some r: Green | some r.on.fork and r.on.shownFork != r.on.fork } for 3
Witness_SecondAgent: run { Rec[Wide] and some r: Run | r.on.by = SecondAgent
  and some r.on.reads & kind.HandList - r.on.agrees and r not in Green } for 3
Witness_OldAdopter: run { Assume.on = Assumption and some r: Green | r.on.by = OldAdopter
  and some r.on.permits and no r.aside } for 3
