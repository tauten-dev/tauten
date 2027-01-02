/* Options of the charter together: which make green unreachable, which objective follows from
 * another, and what the design cannot tell apart. In Implied_ commands the tool is any tool at all.
 * The limits of 3.0 are at the end.
 */
module Interactions
open Architecture

fun Every: set Assumption { Assumption - WorldsNotTied }
fun T: set Run { runsOf[AnyTool] }
fun TE: set Release { relsOf[AnyTool] }
pred O123[a: D2, c: D4, w: Reading] { O1[T, a, D3b, w] and O2[T, c, w] }
pred O3c { O3_Run[T, D5c, kinds[D6c, WithStatement]] and O3_Release[TE, D5c, kinds[D6c, WithStatement]] }
pred Rec[w: Reading] { Recommended[w, WithStatement] and Assume.on = Every }
pred RecBut[a: D2, c: D4, w: Reading, on_: set Assumption] {
  some mode.Proposed
  Built.d2 = a and Built.d3 = D3b and Built.d4 = c and Built.d5 = D5c and Built.d6 = D6c
  Built.rd = w and Built.kl = WithStatement
  Assume.on = on_
}
fun G: set Run { Green & P - Forged }

// ---- a product with no kernel function: it uses only the rules
pred NoKernel { some r: G | no known[r.on] and no r.on.claims and some r.on.fns }
NoKernel_D2a: run { RecBut[D2a, D4c, Narrow, Every] and NoKernel } for 3
NoKernel_D2b: run { RecBut[D2b, D4c, Narrow, Every] and NoKernel } for 3
NoKernel_D2c: run { RecBut[D2c, D4c, Narrow, Every] and NoKernel } for 3

// ---- a product whose statements all rest on a hand-written world, while no world can be tied
pred OnlyWorlds { some r: G | some r.on.claims and
  all s: (r.on.claims).Fn | some r.on.restsOn[s] & kind.WorldText }
OnlyWorlds_D2b_D4b: run { RecBut[D2b, D4b, Narrow, Assumption] and OnlyWorlds } for 3
OnlyWorlds_D2b_D4c: run { RecBut[D2b, D4c, Narrow, Assumption] and OnlyWorlds } for 3
OnlyWorlds_D2c_D4c: run { RecBut[D2c, D4c, Narrow, Assumption] and OnlyWorlds } for 3
OnlyWorlds_D2c_D4c_tied: run { RecBut[D2c, D4c, Narrow, Every] and OnlyWorlds } for 3

// ---- one listed function whose only statement rests on a world: no green without a waiver
pred OneWorldFn { some r: G, f: known[r.on] | some (r.on.claims).f and
  all s: (r.on.claims).f | some r.on.restsOn[s] & kind.WorldText }
OneWorldFn_D2c_D4c: run { RecBut[D2c, D4c, Narrow, Assumption] and OneWorldFn } for 3
pred OneWorldFn_bare { some r: G, f: known[r.on] - waived[r.on] | some (r.on.claims).f and
  all s: (r.on.claims).f | some r.on.restsOn[s] & kind.WorldText }
OneWorldFn_D2c_D4c_not_waived: run { RecBut[D2c, D4c, Narrow, Assumption] and OneWorldFn_bare } for 3

/* D2 (c), wide: a function that is not in the kernel, whose type can refuse and which never says
 * yes. No green, unless it is waived. */
pred PlainRefuser { some r: G | some r.on.decides - known[r.on] - r.on.accepts }
PlainRefuser_D2c_N: run { RecBut[D2c, D4c, Narrow, Every] and PlainRefuser } for 3
PlainRefuser_D2c_W: run { RecBut[D2c, D4c, Wide, Every] and PlainRefuser } for 3
PlainRefuser_D2c_W_not_waived: run { RecBut[D2c, D4c, Wide, Every]
  and some r: G | some r.on.decides - known[r.on] - r.on.accepts - waived[r.on] } for 3

// ---- a verdict that reads a hand-written world (an input of a check, not of one statement)
pred ReadsWorld { some r: G | some r.on.reads & kind.WorldText }
ReadsWorld_D4b: run { RecBut[D2c, D4b, Narrow, Assumption] and ReadsWorld } for 3
ReadsWorld_D4c: run { RecBut[D2c, D4c, Narrow, Assumption] and ReadsWorld } for 3

// ---- O4: two listed functions, each with its own statement, and room for one
pred TwoFunctions { some r: G | some disj f, g: known[r.on] - waived[r.on] |
  no (r.on.claims).f & (r.on.claims).g }
Cost_1_TwoFunctions: run { Rec[Narrow] and O4[1] and TwoFunctions } for 3
Cost_2_TwoFunctions: run { Rec[Narrow] and O4[2] and TwoFunctions } for 3

// ---- does one objective follow from another, whatever the tool
Implied_O1_gives_O2_N: check { O1[T, D2c, D3b, Narrow] implies O2[T, D4c, Narrow] } for 3
Implied_O1_gives_O2_W: check { O1[T, D2c, D3b, Wide] implies O2[T, D4c, Wide] } for 3
Implied_O2_gives_O1_N: check { O2[T, D4c, Narrow] implies O1[T, D2c, D3b, Narrow] } for 3
Implied_O2_gives_O1_W: check { O2[T, D4c, Wide] implies O1[T, D2c, D3b, Wide] } for 3
Implied_O12_gives_O3: check { O123[D2c, D4c, Wide] implies O3c } for 3
Implied_O3_gives_O1: check { O3c implies O1[T, D2a, D3b, Narrow] } for 3
Implied_O3_gives_O2: check { O3c implies O2[T, D4a, Narrow] } for 3
/* The wide half of O1 about strength, from the narrow half and O2: with D4 (c) and not with (b). */
Implied_strengthN_O2_D4b_gives_W: check { O1_Strength[T, Narrow] and O2_Strength[T, D4b, Wide]
  implies O1_Strength[T, Wide] } for 3
Implied_strengthN_O2_D4c_gives_W: check { O1_Strength[T, Narrow] and O2_Strength[T, D4c, Wide]
  implies O1_Strength[T, Wide] } for 3
/* The wide half of "green" about dependence, from the narrow half and O2's half on the verdict:
 * with D2 (b) and not with (c). */
Implied_greenN_O2_D2b_gives_W: check { O1_Green[T, D2b, Narrow] and O2_Verdict[T, D4b, Wide]
  implies O1_Green[T, D2b, Wide] } for 3
Implied_greenN_O2_D2c_gives_W: check { O1_Green[T, D2c, Narrow] and O2_Verdict[T, D4c, Wide]
  implies O1_Green[T, D2c, Wide] } for 3
Implied_D2b_gives_D2a: check { O1_Green[T, D2b, Narrow] implies O1_Green[T, D2a, Narrow] } for 3
Implied_D2c_gives_D2b: check { O1_Green[T, D2c, Narrow] implies O1_Green[T, D2b, Narrow] } for 3

// ---- limits of the charter's wording
/* O1 to O3 are met by a tool that is never green: they ask for nothing to pass. */
Limit_NeverGreen: run { no Green and some T and O123[D2c, D4c, Wide] and O3c
  and some Commit.permits and some Commit.claims } for 3
/* D2 (c): a function that somebody means as a decision, and no type, marker or list says so. */
Limit_MeantDecision: run { Rec[Wide] and some r: G, f: known[r.on] & r.on.meant - r.on.decides |
  f not in r.aside } for 3
/* D2 (b) does not contain D2 (a): a listed claim fails, and the run is green. */
Limit_FailedClaimGreen: run { Rec[Narrow] and some r: G | some (r.on.claims).Fn - r.on.valid } for 3
/* A tie that is only declared: the check passes, and would pass after the two part. */
Limit_IdleTie: run { Rec[Wide] and some r: P - Forged, d: r.on.reads, k: d.(r.on.tiedBy) |
  k in r.tiePass and d not in r.on.agrees } for 3
/* A loosening that is made and taken back between two releases is in no list. */
Limit_TakenBack: run { Rec[Wide] and some e: relsOf[Proposed] | some e.last and
  some c: e.commit.^prior | e.last.commit in c.^prior and some c.permits - e.commit.permits
  - e.last.commit.permits and no e.lists } for 4
/* Counting changes counts more than loosenings. */
Limit_Overcount: run { Rec[Wide] and some r: P - Forged, k: Check | some r.on.prior
  and KCheck -> k in r.counted and KCheck -> k not in truly[D5c, r.on, r.latest] } for 3
/* Everything is counted, and the run is green. */
Limit_CountedAndGreen: run { Rec[Wide] and some r: G | #r.counted > 2 } for 3
/* Loosenings that neither O3's sentence nor D6 names: a drifted list is no longer read; a function
 * no longer has a refusing type, or is gone. Green, and nothing counted. */
Limit_UnreadList: run { Rec[Wide] and some r: G | some (KTie <: truly[D5c, r.on, r.latest]) and no r.counted } for 3
Limit_Subject: run { Rec[Wide] and some r: G | some (KSubject <: truly[D5c, r.on, r.latest]) and no r.counted } for 3
/* A release without any run. */
Limit_ReleaseNoRun: run { Recommended[Wide, WithStatement] and Assume.on = M1 + M2 + M3
  and some e: relsOf[Proposed] | no e.evidence } for 3

// ---- each outside actor makes its move, and the run that meets it exists
pred agentStep[r: Run] { r.on.by = CheapGreen and some r.on.prior }
Witness_Policy: run { Rec[Wide] and some r: G | agentStep[r] and some r.counted[KPolicy] } for 3
Witness_Marker: run { Rec[Wide] and some r: G | agentStep[r] and some r.counted[KMarker] } for 3
Witness_Lock: run { Rec[Wide] and some r: G | agentStep[r] and some r.counted[KLock] } for 3
Witness_Check: run { Rec[Wide] and some r: G | agentStep[r] and some r.counted[KCheck] } for 3
Witness_Pin: run { Rec[Wide] and some r: G | agentStep[r] and some r.counted[KPin] } for 3
Witness_Script: run { Rec[Wide] and some r: P - Forged, s: Stmt |
  r.on.scriptSays[s] = Proved and r.on in ScriptOk and s not in r.on.valid and no r.says[s] } for 3
Witness_Script_Inventoried: run { Assume.on = Every and some r: Green & runsOf[Inventoried], s: Stmt |
  r.says[s] = Proved and s not in r.on.valid } for 3
Witness_Facts_Inventoried: run { Assume.on = Every and some r: Green & runsOf[Inventoried] |
  r.on.lock != r.on.shape } for 3
Witness_History: run { Assume.on = Every - HistoryKept and some r: G |
  some r.on.fork and r.on.shownFork != r.on.fork } for 3
Witness_SecondAgent: run { Rec[Wide] and some r: P - Forged | r.on.by = SecondAgent
  and some r.on.reads & kind.HandList - r.on.agrees and r not in Green } for 3
Witness_OldAdopter: run { Assume.on = Every and some r: Green | r.on.by = OldAdopter
  and some r.on.permits and no r.aside } for 3

// ---- limits of 3.0 (the numbers are its wiki pages)
pred In3 { Assume.on = All3 }
/* 10.7, first move: the law restates the code; nothing is counted. Here: a law that is true and
 * depends on nothing stands beside a good one, and is called proved. */
Limit3_EmptyLawProved: run { In3 and some r: S3 & Green, s: Stmt | r.says[s] = Proved
  and some r.on.claims[s] and no r.on.dep[s] } for 3
/* 4.6: a function that owes no law: nothing says so. */
Limit3_PlainSilent: run { In3 and some r: S3 & Green, f: r.on.plain - r.aside |
  not answered[r, f, Narrow] } for 3
/* 7.4: a count of more than zero, green, released. What the owner does with it is outside. */
Limit3_CountedAndReleased: run { In3 and some e: E3 | some e.last and #e.lists > 1 } for 3
/* 12.2: every run that is not the server's shows no count at all. */
Limit3_LocalNoCount: run { In3 and some r: Green & L3 - Bot | some truly3[r.on, r.latest] and no r.counted } for 3
/* 7.6: the first release has no base. What is relaxed is listed; who reads it is outside. */
Limit3_FirstRelease: run { In3 and some e: E3 | no e.last and no e.commit.fork and some e.commit.permits
  and some e.lists } for 3
/* 7.4: a loosening made and taken back between two releases: in the list of no release. */
Limit3_TakenBack: run { In3 and some e: E3 | some e.last and
  some c: e.commit.^prior | c = e.commit.fork and e.last.commit in c.^prior
  and some c.permits - e.commit.permits - e.last.commit.permits and no e.lists } for 4
