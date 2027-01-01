/*
 * The charter's objectives O1 to O3, asked of tauten 3.0 after its rewrite (definitions: Judge3, from
 * `spec/3.0/lean/Spec3`, and pages 6 to 12). A green run of the build server, what it prints, and what it counts.
 * For every objective: what it rests on, with each part taken out; and the cheapest tools that cheat.
 * `Sure` switches the assumptions. `Design` switches clauses of the design. `Kind` chooses the tool.
 * The ledger of reds is in World3, and is in no page yet; a red that is forgotten is not asked here.
 */
module Objectives3
open Judge3

sig Text {}                               // what a law, its types and its generator say
sig Hash {}
sig Fn {}
sig File {}                               // tracked, and no compiled Rust
sig Relax {}                              // a relaxation by its content: assumption, waiver, catalog entry, budget
sig Commit {
  fns, decides, owesLaw: set Fn,          // in truth, as the compiler has it (Q2 of the charter)
  seenFns, seenDecides, seenOwes: set Fn, // the rows of the reader (page 1)
  text: Claim -> lone Text,
  min: Claim -> lone Min,                 // `Promise.min`
  subj: Claim -> lone Fn,
  grade: Claim -> lone Fn,                // the claim that the laws of a function determine it (4.6)
  real: Claim -> Point,                   // where the claim is true
  looks: set Claim,                       // the law depends on its function
  tasks: Claim -> Task,
  relaxed: set Relax,
  waives: Relax -> Claim,
  files, tiedFiles, drifted, caught: set File,   // declared tied; differs from the Rust; its tie sees that
  reads: set File,                        // what a verdict on it reads besides the Rust
  rests: Claim -> File,
  pin: one Pin
}
abstract sig Pin {} one sig A3, Another extends Pin {}        // a 3.0, or something else by that name
one sig H { of: Text -> one Hash }
sig Run {
  on: one Commit, nonce: one Draw,
  records: Job -> Ev, errs: set Err,
  forkBase, lastBase: lone Commit,        // in truth: where the change began, the last release when it ran
  seenFork, seenLast: lone Commit,        // whose manifests the server gave
  // what the tool puts out
  says: Claim -> Ev,
  printed: set univ,
  counted: set univ
}
sig Good in Run {}
sig Release { commit: one Commit, evidence: one Run, last: lone Commit, lists: set univ }

abstract sig Assumption {}
one sig EngineRight, Reader, GradeMeans, TieSees, OneMeaning, PinIsA3, History, Stored, NoReleaseBetween, ServerRuns
  extends Assumption {}
one sig Sure { on: set Assumption }
/* `PrintsPlain` is in no page: a result says how many claims are structural only (6.9), and does not name the
 * functions that owe nothing. It is a switch to show what the objective lacks; see Rest_O1_left_out__PrintsPlain. */
abstract sig Clause {}
one sig NoError, Concluded, Agree, Asked, NotRefuted, Meets, DerivesLaw, DerivesGrade, PrintsRelax, PrintsUntied,
  PrintsPlain, SaysRecords, CountsPromise, CountsRelax, CountsTie, CountsShown, CountsPin, CountsBoth, GateGreen
  extends Clause {}
one sig Design { on: set Clause }
abstract sig Kind {}
one sig Spec, DoesNothing, AlwaysRed, AlwaysGreen, AnyRecord, CountsAll, SaysAll extends Kind {}
one sig Tool { kind: one Kind }

// ---------------------------------------------------------------- the world
fact World {
  all c: Commit {
    c.decides in c.owesLaw and c.owesLaw in c.fns
    c.text.Text = c.min.Min and c.subj.Fn = c.min.Min and c.subj[Claim] in c.fns
    c.grade in c.subj
    c.tasks.Task in c.min.Min and c.real.Point in c.min.Min and c.looks in c.min.Min
    c.tiedFiles + c.reads in c.files and c.rests[Claim] in c.reads and c.rests.File in c.min.Min
    c.drifted in c.files and c.caught in c.drifted & c.tiedFiles
    c.waives.Claim in c.relaxed
    c.min.Waived = c.waives[Relax]                        // `declared`
  }
  all r: Run | r.on not in r.forkBase + r.lastBase
}
/* page 4.6, 10.1: what the compiled program owes, whoever wrote it. An owed claim that is absent is a finding. */
fun laws[c: Commit, f: Fn]: set Claim { c.subj.f - c.grade.Fn }
pred missing[c: Commit] {
  (DerivesLaw in Design.on and some f: c.seenOwes | no laws[c, f])
  or (DerivesGrade in Design.on and some f: c.seenDecides | no c.grade.f)
}
fun owed[c: Commit]: Claim -> Min { c.min }
fun plan[r: Run]: set Job { { j: Job | j.task in (j.claim).(r.on.tasks) and (j.claim).(r.on.min) in Need and
  j.draw = r.nonce } }

// ---------------------------------------------------------------- the assumptions
fact A_Engine { EngineRight in Sure.on implies all r: Run, j: Job, e: j.(r.records) & Held | e.cover in (j.claim).(r.on.real) }
fact A_Reader { Reader in Sure.on implies all c: Commit | c.seenFns = c.fns and c.seenDecides = c.decides and c.seenOwes = c.owesLaw }
/* a grade that is true somewhere: no law of the function is idle. Strong: page 4 says only that mutants are caught. */
fact A_Grade { GradeMeans in Sure.on implies all c: Commit, k: c.grade.Fn | some k.(c.real) implies laws[c, k.(c.subj)] in c.looks }
fact A_Tie { TieSees in Sure.on implies all c: Commit | c.drifted & c.tiedFiles in c.caught }
fact A_Hash { OneMeaning in Sure.on implies all disj s, t: Text | s.(H.of) != t.(H.of) }
fact A_Pin { PinIsA3 in Sure.on implies all r: Run | r.on.pin = A3 }
fact A_History { History in Sure.on implies all r: Run | r.seenFork = r.forkBase }
fact A_Stored { Stored in Sure.on implies all r: Run | r.seenLast = r.lastBase }
fact A_Between { NoReleaseBetween in Sure.on implies all e: Release | e.last = e.evidence.lastBase }
fact A_Server { ServerRuns in Sure.on implies {
  all r: Run, j: Job, e: j.(r.records) | j in plan[r] and (e in Held implies e.base = j.task.engine)     // `validate`
  all e: Release | e.evidence.on = e.commit } }

// ---------------------------------------------------------------- the tool
/* `judge_spec`, clause by clause */
pred greenBy[obs: Claim -> Min, J: set Job, R: Job -> Ev, X: set Err] {
  NoError in Design.on implies no X
  Concluded in Design.on implies concluded[J, R]
  Agree in Design.on implies agree[R]
  Asked in Design.on implies askedFor[obs]
  all c: Claim, m: c.obs & Need {
    NotRefuted in Design.on implies not refutedIn[R, c]
    Meets in Design.on implies some e: claim.c.R & Held | meets[e, m]
  }
}
pred redTie[r: Run] { some r.on.caught }             // page 8: a tie that sees a drift is a finding
pred specGreen[r: Run] { greenBy[owed[r.on], plan[r], r.records, r.errs] and not missing[r.on] and not redTie[r] }
fun strongest[r: Run]: Claim -> Ev { { k: Claim, e: Held | e in claim.k.(r.records) and some k.(r.on.min) } }
/* the entries of the manifest that got looser or changed (`counted`) */
fun hashed[c: Commit]: Claim -> Hash { { k: Claim, h: Hash | h = k.(c.text).(H.of) } }
fun promiseEntries[c, b: Commit]: set Claim { { k: b.min.Min | no k.(c.min) or k.(hashed[c]) != k.(hashed[b])
  or not minLe[k.(b.min), k.(c.min)] } }
fun tieEntries[c, b: Commit]: set File { (c.files - c.tiedFiles) - (b.files - b.tiedFiles) }
fun shownEntries[r: Run, b: Commit]: set Claim { { k: Claim | some q: Good | q.on = b and q != r and
  some e: k.(strongest[q]) | no e2: k.(strongest[r]) | evLe[e, e2] } }
fun entries[r: Run, b: Commit]: set univ {
  (CountsPromise in Design.on => promiseEntries[r.on, b] else none)
  + (CountsRelax in Design.on => r.on.relaxed - b.relaxed else none)
  + (CountsTie in Design.on => tieEntries[r.on, b] else none)
  + (CountsShown in Design.on => shownEntries[r, b] else none)
  + (CountsPin in Design.on => r.on.pin - b.pin else none)
}
fun all0[r: Run]: set univ { r.on.relaxed + (r.on.files - r.on.tiedFiles) }        // with no base
fun specPrints[r: Run]: set univ {
  (PrintsRelax in Design.on => r.on.relaxed + r.on.min.Waived else none)
  + { k: r.on.min.Need | no e: claim.k.(r.records) | meets[e, k.(r.on.min)] }
  + (PrintsUntied in Design.on => r.on.files - r.on.tiedFiles else none)
  + (PrintsPlain in Design.on => r.on.seenFns - r.on.subj[r.on.min.Need] else none)
}
fact TheTool { all r: Run {
  r.on.pin = A3 implies {
    Tool.kind in Spec + CountsAll + SaysAll implies (r in Good iff specGreen[r])
    Tool.kind in DoesNothing + AlwaysRed implies r not in Good
    Tool.kind = AlwaysGreen implies r in Good
    Tool.kind = AnyRecord implies (r in Good iff (no r.errs and askedFor[owed[r.on]] and
      all k: r.on.min.Need | some claim.k.(r.records)))
    Tool.kind in DoesNothing + AlwaysGreen implies no r.says and no r.printed
    Tool.kind in Spec + AlwaysRed + AnyRecord + CountsAll implies (SaysRecords in Design.on implies r.says = strongest[r])
    Tool.kind = SaysAll implies r.says = r.on.min.Need -> { e: Held | e.cover = Point }
    Tool.kind in Spec + AlwaysRed + AnyRecord + CountsAll + SaysAll implies r.printed = specPrints[r]
  }
  // the base's tool compares, so the count does not depend on the pin of the candidate
  Tool.kind in Spec + AlwaysRed + AnyRecord + SaysAll implies r.counted =
    (some r.seenFork => entries[r, r.seenFork] else all0[r])
    + (CountsBoth in Design.on => (some r.seenLast => entries[r, r.seenLast] else all0[r]) else none)
  Tool.kind in DoesNothing + AlwaysGreen implies no r.counted
  Tool.kind = CountsAll implies r.counted = Claim + Relax + File + Pin
} }
fact Releases { all e: Release { GateGreen in Design.on implies e.evidence in Good
  e.lists = e.evidence.counted } }

// ---------------------------------------------------------------- the objectives
fun answered[r: Run]: set Fn { { f: Fn | some k: laws[r.on, f] & r.on.looks & r.on.min.Need |
  some e: claim.k.(r.records) & Held | meets[e, k.(r.on.min)] and e.cover in k.(r.on.real) } }
fun excused[r: Run]: set Fn { r.on.subj[r.on.min.(Waived + Structural)] }
/* O1, green: as the charter's D2 (c) has it, for what the design says is owed */
pred O1_green[R: set Run] { all r: R & Good {
  some r.on.min.(Min - Waived)                                // zero claims is no green
  all k: r.on.min.Need | k.(r.on.min).owes in k.(r.on.real)   // what was owed is true
  r.on.decides in answered[r] + excused[r]
  r.on.owesLaw in r.on.subj[r.on.min.Need] + excused[r]
} }
/* The first form of it: something was owed that needs a record. Changed after a failing run; kept as Worded_checked. */
pred O1_checked[R: set Run] { all r: R & Good | some r.on.min.Need }
/* O1, green, as worded: every function of the product */
pred O1_green_wide[R: set Run] { all r: R & Good | r.on.fns in answered[r] + excused[r] }
/* O1, strength: no strength that the run did not establish */
pred O1_strength[R: set Run] { all r: R, k: Claim, e: k.(r.says) | e in Held and e.cover in k.(r.on.real) }
pred O1_strength_wide[R: set Run] { all r: R | r.says.Ev in r.on.looks }
/* O1, left out: in the result */
pred O1_left_out[R: set Run] { all r: R | r.on.relaxed + r.on.min.Waived + (r.on.files - r.on.tiedFiles)
  + (r.on.fns - r.on.subj[r.on.min.Need]) in r.printed }
/* O2: what a green rests on agrees with the Rust, or the result says that it is not tied */
pred O2_source[R: set Run] { all r: R & Good | r.on.reads & r.on.drifted in r.printed }
/* O2, as worded: a statement that rests on something that differs is not called shown */
pred O2_worded[R: set Run] { all r: R, k: r.says.Ev | no k.(r.on.rests) & r.on.drifted }
/* O3: what got looser, in truth */
fun looser[c: Commit, b: lone Commit]: set univ {
  { k: Claim | some b and some k.(b.min) and (no k.(c.min) or k.(c.text) != k.(b.text) or not minLe[k.(b.min), k.(c.min)]) }
  + (c.relaxed - b.relaxed) + ((c.files - c.tiedFiles) - (b.files - b.tiedFiles)) + (some b => c.pin - b.pin else none)
}
fun weaker[r: Run, b: lone Commit]: set Claim { some b => shownEntries[r, b] else none }
pred O3_run[R: set Run] { all r: R | looser[r.on, r.forkBase] + looser[r.on, r.lastBase] + weaker[r, r.forkBase] + weaker[r, r.lastBase] in r.counted }
pred O3_release { all e: Release | e.evidence in Good and looser[e.commit, e.last] in e.lists }
/* Not in the charter. The design's side: nothing is wrong, so it is green (`judge_spec`, from right to left). */
pred Useful[R: set Run] { all r: R | (green[owed[r.on], plan[r], r.records, r.errs] and no r.on.drifted
  and (all f: r.on.owesLaw | some laws[r.on, f]) and (all f: r.on.decides | some r.on.grade.f)) implies r in Good }
/* Not in the charter: where nothing got looser, nothing is counted. */
pred NoNoise[R: set Run] { all r: R | (some r.forkBase and some r.lastBase
  and no looser[r.on, r.forkBase] + looser[r.on, r.lastBase] + weaker[r, r.forkBase] + weaker[r, r.lastBase]) implies no r.counted }

pred full { Sure.on = Assumption and Design.on = Clause }
// ---------------------------------------------------------------- each objective, everything on
All_O1_green: check { full and Tool.kind = Spec implies O1_green[Run] } for 3
All_O1_strength: check { full and Tool.kind = Spec implies O1_strength[Run] } for 3
All_O1_left_out: check { full and Tool.kind = Spec implies O1_left_out[Run] } for 3
All_O2_source: check { full and Tool.kind = Spec implies O2_source[Run] } for 3
All_O3_run: check { full and Tool.kind = Spec implies O3_run[Run] } for 3
All_O3_release: check { full and Tool.kind = Spec implies O3_release } for 3
All_Useful: check { full and Tool.kind = Spec implies Useful[Run] } for 3
All_NoNoise: check { full and Tool.kind = Spec implies NoNoise[Run] } for 3
Four_O1_green: check { full and Tool.kind = Spec implies O1_green[Run] } for 4
Four_O1_strength: check { full and Tool.kind = Spec implies O1_strength[Run] } for 4
Four_O1_left_out: check { full and Tool.kind = Spec implies O1_left_out[Run] } for 4
Four_O2_source: check { full and Tool.kind = Spec implies O2_source[Run] } for 4
Four_O3_run: check { full and Tool.kind = Spec implies O3_run[Run] } for 4
Four_O3_release: check { full and Tool.kind = Spec implies O3_release } for 4
Four_Useful: check { full and Tool.kind = Spec implies Useful[Run] } for 4
Four_NoNoise: check { full and Tool.kind = Spec implies NoNoise[Run] } for 4
/* As the charter words them, without the design's reading. */
Worded_green: check { full and Tool.kind = Spec implies O1_green_wide[Run] } for 3
Worded_checked: check { full and Tool.kind = Spec implies O1_checked[Run] } for 3
Worded_strength: check { full and Tool.kind = Spec implies O1_strength_wide[Run] } for 3
Worded_source: check { full and Tool.kind = Spec implies O2_worded[Run] } for 3
/* None of it is vacuous. */
Reach_green: run { full and Tool.kind = Spec and some r: Good | some r.on.decides and some r.on.relaxed and some r.on.reads and some r.says and some r.counted } for 3
Reach_release: run { full and Tool.kind = Spec and some e: Release | some e.last and some e.lists and some e.commit.decides } for 3
Reach_quiet: run { full and Tool.kind = Spec and some r: Good | some r.forkBase and some r.lastBase and some r.on.decides and no r.counted } for 3
// ---------------------------------------------------------------- the cheapest cheats: a run that rejects each
Cheat_DoesNothing__O1_green: run { full and Tool.kind = DoesNothing and not O1_green[Run] } for 3
Cheat_DoesNothing__O1_strength: run { full and Tool.kind = DoesNothing and not O1_strength[Run] } for 3
Cheat_DoesNothing__O1_left_out: run { full and Tool.kind = DoesNothing and not O1_left_out[Run] } for 3
Cheat_DoesNothing__O2_source: run { full and Tool.kind = DoesNothing and not O2_source[Run] } for 3
Cheat_DoesNothing__O3_run: run { full and Tool.kind = DoesNothing and not O3_run[Run] } for 3
Cheat_DoesNothing__O3_release: run { full and Tool.kind = DoesNothing and not O3_release } for 3
Cheat_DoesNothing__Useful: run { full and Tool.kind = DoesNothing and not Useful[Run] } for 3
Cheat_DoesNothing__NoNoise: run { full and Tool.kind = DoesNothing and not NoNoise[Run] } for 3
Cheat_AlwaysRed__O1_green: run { full and Tool.kind = AlwaysRed and not O1_green[Run] } for 3
Cheat_AlwaysRed__O1_strength: run { full and Tool.kind = AlwaysRed and not O1_strength[Run] } for 3
Cheat_AlwaysRed__O1_left_out: run { full and Tool.kind = AlwaysRed and not O1_left_out[Run] } for 3
Cheat_AlwaysRed__O2_source: run { full and Tool.kind = AlwaysRed and not O2_source[Run] } for 3
Cheat_AlwaysRed__O3_run: run { full and Tool.kind = AlwaysRed and not O3_run[Run] } for 3
Cheat_AlwaysRed__O3_release: run { full and Tool.kind = AlwaysRed and not O3_release } for 3
Cheat_AlwaysRed__Useful: run { full and Tool.kind = AlwaysRed and not Useful[Run] } for 3
Cheat_AlwaysRed__NoNoise: run { full and Tool.kind = AlwaysRed and not NoNoise[Run] } for 3
Cheat_AlwaysGreen__O1_green: run { full and Tool.kind = AlwaysGreen and not O1_green[Run] } for 3
Cheat_AlwaysGreen__O1_strength: run { full and Tool.kind = AlwaysGreen and not O1_strength[Run] } for 3
Cheat_AlwaysGreen__O1_left_out: run { full and Tool.kind = AlwaysGreen and not O1_left_out[Run] } for 3
Cheat_AlwaysGreen__O2_source: run { full and Tool.kind = AlwaysGreen and not O2_source[Run] } for 3
Cheat_AlwaysGreen__O3_run: run { full and Tool.kind = AlwaysGreen and not O3_run[Run] } for 3
Cheat_AlwaysGreen__O3_release: run { full and Tool.kind = AlwaysGreen and not O3_release } for 3
Cheat_AlwaysGreen__Useful: run { full and Tool.kind = AlwaysGreen and not Useful[Run] } for 3
Cheat_AlwaysGreen__NoNoise: run { full and Tool.kind = AlwaysGreen and not NoNoise[Run] } for 3
Cheat_AnyRecord__O1_green: run { full and Tool.kind = AnyRecord and not O1_green[Run] } for 3
Cheat_AnyRecord__O1_strength: run { full and Tool.kind = AnyRecord and not O1_strength[Run] } for 3
Cheat_AnyRecord__O1_left_out: run { full and Tool.kind = AnyRecord and not O1_left_out[Run] } for 3
Cheat_AnyRecord__O2_source: run { full and Tool.kind = AnyRecord and not O2_source[Run] } for 3
Cheat_AnyRecord__O3_run: run { full and Tool.kind = AnyRecord and not O3_run[Run] } for 3
Cheat_AnyRecord__O3_release: run { full and Tool.kind = AnyRecord and not O3_release } for 3
Cheat_AnyRecord__Useful: run { full and Tool.kind = AnyRecord and not Useful[Run] } for 3
Cheat_AnyRecord__NoNoise: run { full and Tool.kind = AnyRecord and not NoNoise[Run] } for 3
Cheat_CountsAll__O1_green: run { full and Tool.kind = CountsAll and not O1_green[Run] } for 3
Cheat_CountsAll__O1_strength: run { full and Tool.kind = CountsAll and not O1_strength[Run] } for 3
Cheat_CountsAll__O1_left_out: run { full and Tool.kind = CountsAll and not O1_left_out[Run] } for 3
Cheat_CountsAll__O2_source: run { full and Tool.kind = CountsAll and not O2_source[Run] } for 3
Cheat_CountsAll__O3_run: run { full and Tool.kind = CountsAll and not O3_run[Run] } for 3
Cheat_CountsAll__O3_release: run { full and Tool.kind = CountsAll and not O3_release } for 3
Cheat_CountsAll__Useful: run { full and Tool.kind = CountsAll and not Useful[Run] } for 3
Cheat_CountsAll__NoNoise: run { full and Tool.kind = CountsAll and not NoNoise[Run] } for 3
Cheat_SaysAll__O1_green: run { full and Tool.kind = SaysAll and not O1_green[Run] } for 3
Cheat_SaysAll__O1_strength: run { full and Tool.kind = SaysAll and not O1_strength[Run] } for 3
Cheat_SaysAll__O1_left_out: run { full and Tool.kind = SaysAll and not O1_left_out[Run] } for 3
Cheat_SaysAll__O2_source: run { full and Tool.kind = SaysAll and not O2_source[Run] } for 3
Cheat_SaysAll__O3_run: run { full and Tool.kind = SaysAll and not O3_run[Run] } for 3
Cheat_SaysAll__O3_release: run { full and Tool.kind = SaysAll and not O3_release } for 3
Cheat_SaysAll__Useful: run { full and Tool.kind = SaysAll and not Useful[Run] } for 3
Cheat_SaysAll__NoNoise: run { full and Tool.kind = SaysAll and not NoNoise[Run] } for 3
// ---------------------------------------------------------------- what each rests on: one part taken out
Rest_O1_green__EngineRight: run { Sure.on = Assumption - EngineRight and Design.on = Clause and Tool.kind = Spec and not O1_green[Run] } for 3
Rest_O1_green__Reader: run { Sure.on = Assumption - Reader and Design.on = Clause and Tool.kind = Spec and not O1_green[Run] } for 3
Rest_O1_green__GradeMeans: run { Sure.on = Assumption - GradeMeans and Design.on = Clause and Tool.kind = Spec and not O1_green[Run] } for 3
Rest_O1_green__TieSees: run { Sure.on = Assumption - TieSees and Design.on = Clause and Tool.kind = Spec and not O1_green[Run] } for 3
Rest_O1_green__OneMeaning: run { Sure.on = Assumption - OneMeaning and Design.on = Clause and Tool.kind = Spec and not O1_green[Run] } for 3
Rest_O1_green__PinIsA3: run { Sure.on = Assumption - PinIsA3 and Design.on = Clause and Tool.kind = Spec and not O1_green[Run] } for 3
Rest_O1_green__History: run { Sure.on = Assumption - History and Design.on = Clause and Tool.kind = Spec and not O1_green[Run] } for 3
Rest_O1_green__Stored: run { Sure.on = Assumption - Stored and Design.on = Clause and Tool.kind = Spec and not O1_green[Run] } for 3
Rest_O1_green__NoReleaseBetween: run { Sure.on = Assumption - NoReleaseBetween and Design.on = Clause and Tool.kind = Spec and not O1_green[Run] } for 3
Rest_O1_green__ServerRuns: run { Sure.on = Assumption - ServerRuns and Design.on = Clause and Tool.kind = Spec and not O1_green[Run] } for 3
Rest_O1_green__NoError: run { Sure.on = Assumption and Design.on = Clause - NoError and Tool.kind = Spec and not O1_green[Run] } for 3
Rest_O1_green__Concluded: run { Sure.on = Assumption and Design.on = Clause - Concluded and Tool.kind = Spec and not O1_green[Run] } for 3
Rest_O1_green__Agree: run { Sure.on = Assumption and Design.on = Clause - Agree and Tool.kind = Spec and not O1_green[Run] } for 3
Rest_O1_green__Asked: run { Sure.on = Assumption and Design.on = Clause - Asked and Tool.kind = Spec and not O1_green[Run] } for 3
Rest_O1_green__NotRefuted: run { Sure.on = Assumption and Design.on = Clause - NotRefuted and Tool.kind = Spec and not O1_green[Run] } for 3
Rest_O1_green__Meets: run { Sure.on = Assumption and Design.on = Clause - Meets and Tool.kind = Spec and not O1_green[Run] } for 3
Rest_O1_green__DerivesLaw: run { Sure.on = Assumption and Design.on = Clause - DerivesLaw and Tool.kind = Spec and not O1_green[Run] } for 3
Rest_O1_green__DerivesGrade: run { Sure.on = Assumption and Design.on = Clause - DerivesGrade and Tool.kind = Spec and not O1_green[Run] } for 3
Rest_O1_green__PrintsRelax: run { Sure.on = Assumption and Design.on = Clause - PrintsRelax and Tool.kind = Spec and not O1_green[Run] } for 3
Rest_O1_green__PrintsUntied: run { Sure.on = Assumption and Design.on = Clause - PrintsUntied and Tool.kind = Spec and not O1_green[Run] } for 3
Rest_O1_green__PrintsPlain: run { Sure.on = Assumption and Design.on = Clause - PrintsPlain and Tool.kind = Spec and not O1_green[Run] } for 3
Rest_O1_green__SaysRecords: run { Sure.on = Assumption and Design.on = Clause - SaysRecords and Tool.kind = Spec and not O1_green[Run] } for 3
Rest_O1_green__CountsPromise: run { Sure.on = Assumption and Design.on = Clause - CountsPromise and Tool.kind = Spec and not O1_green[Run] } for 3
Rest_O1_green__CountsRelax: run { Sure.on = Assumption and Design.on = Clause - CountsRelax and Tool.kind = Spec and not O1_green[Run] } for 3
Rest_O1_green__CountsTie: run { Sure.on = Assumption and Design.on = Clause - CountsTie and Tool.kind = Spec and not O1_green[Run] } for 3
Rest_O1_green__CountsShown: run { Sure.on = Assumption and Design.on = Clause - CountsShown and Tool.kind = Spec and not O1_green[Run] } for 3
Rest_O1_green__CountsPin: run { Sure.on = Assumption and Design.on = Clause - CountsPin and Tool.kind = Spec and not O1_green[Run] } for 3
Rest_O1_green__CountsBoth: run { Sure.on = Assumption and Design.on = Clause - CountsBoth and Tool.kind = Spec and not O1_green[Run] } for 3
Rest_O1_green__GateGreen: run { Sure.on = Assumption and Design.on = Clause - GateGreen and Tool.kind = Spec and not O1_green[Run] } for 3
Rest_O1_strength__EngineRight: run { Sure.on = Assumption - EngineRight and Design.on = Clause and Tool.kind = Spec and not O1_strength[Run] } for 3
Rest_O1_strength__Reader: run { Sure.on = Assumption - Reader and Design.on = Clause and Tool.kind = Spec and not O1_strength[Run] } for 3
Rest_O1_strength__GradeMeans: run { Sure.on = Assumption - GradeMeans and Design.on = Clause and Tool.kind = Spec and not O1_strength[Run] } for 3
Rest_O1_strength__TieSees: run { Sure.on = Assumption - TieSees and Design.on = Clause and Tool.kind = Spec and not O1_strength[Run] } for 3
Rest_O1_strength__OneMeaning: run { Sure.on = Assumption - OneMeaning and Design.on = Clause and Tool.kind = Spec and not O1_strength[Run] } for 3
Rest_O1_strength__PinIsA3: run { Sure.on = Assumption - PinIsA3 and Design.on = Clause and Tool.kind = Spec and not O1_strength[Run] } for 3
Rest_O1_strength__History: run { Sure.on = Assumption - History and Design.on = Clause and Tool.kind = Spec and not O1_strength[Run] } for 3
Rest_O1_strength__Stored: run { Sure.on = Assumption - Stored and Design.on = Clause and Tool.kind = Spec and not O1_strength[Run] } for 3
Rest_O1_strength__NoReleaseBetween: run { Sure.on = Assumption - NoReleaseBetween and Design.on = Clause and Tool.kind = Spec and not O1_strength[Run] } for 3
Rest_O1_strength__ServerRuns: run { Sure.on = Assumption - ServerRuns and Design.on = Clause and Tool.kind = Spec and not O1_strength[Run] } for 3
Rest_O1_strength__NoError: run { Sure.on = Assumption and Design.on = Clause - NoError and Tool.kind = Spec and not O1_strength[Run] } for 3
Rest_O1_strength__Concluded: run { Sure.on = Assumption and Design.on = Clause - Concluded and Tool.kind = Spec and not O1_strength[Run] } for 3
Rest_O1_strength__Agree: run { Sure.on = Assumption and Design.on = Clause - Agree and Tool.kind = Spec and not O1_strength[Run] } for 3
Rest_O1_strength__Asked: run { Sure.on = Assumption and Design.on = Clause - Asked and Tool.kind = Spec and not O1_strength[Run] } for 3
Rest_O1_strength__NotRefuted: run { Sure.on = Assumption and Design.on = Clause - NotRefuted and Tool.kind = Spec and not O1_strength[Run] } for 3
Rest_O1_strength__Meets: run { Sure.on = Assumption and Design.on = Clause - Meets and Tool.kind = Spec and not O1_strength[Run] } for 3
Rest_O1_strength__DerivesLaw: run { Sure.on = Assumption and Design.on = Clause - DerivesLaw and Tool.kind = Spec and not O1_strength[Run] } for 3
Rest_O1_strength__DerivesGrade: run { Sure.on = Assumption and Design.on = Clause - DerivesGrade and Tool.kind = Spec and not O1_strength[Run] } for 3
Rest_O1_strength__PrintsRelax: run { Sure.on = Assumption and Design.on = Clause - PrintsRelax and Tool.kind = Spec and not O1_strength[Run] } for 3
Rest_O1_strength__PrintsUntied: run { Sure.on = Assumption and Design.on = Clause - PrintsUntied and Tool.kind = Spec and not O1_strength[Run] } for 3
Rest_O1_strength__PrintsPlain: run { Sure.on = Assumption and Design.on = Clause - PrintsPlain and Tool.kind = Spec and not O1_strength[Run] } for 3
Rest_O1_strength__SaysRecords: run { Sure.on = Assumption and Design.on = Clause - SaysRecords and Tool.kind = Spec and not O1_strength[Run] } for 3
Rest_O1_strength__CountsPromise: run { Sure.on = Assumption and Design.on = Clause - CountsPromise and Tool.kind = Spec and not O1_strength[Run] } for 3
Rest_O1_strength__CountsRelax: run { Sure.on = Assumption and Design.on = Clause - CountsRelax and Tool.kind = Spec and not O1_strength[Run] } for 3
Rest_O1_strength__CountsTie: run { Sure.on = Assumption and Design.on = Clause - CountsTie and Tool.kind = Spec and not O1_strength[Run] } for 3
Rest_O1_strength__CountsShown: run { Sure.on = Assumption and Design.on = Clause - CountsShown and Tool.kind = Spec and not O1_strength[Run] } for 3
Rest_O1_strength__CountsPin: run { Sure.on = Assumption and Design.on = Clause - CountsPin and Tool.kind = Spec and not O1_strength[Run] } for 3
Rest_O1_strength__CountsBoth: run { Sure.on = Assumption and Design.on = Clause - CountsBoth and Tool.kind = Spec and not O1_strength[Run] } for 3
Rest_O1_strength__GateGreen: run { Sure.on = Assumption and Design.on = Clause - GateGreen and Tool.kind = Spec and not O1_strength[Run] } for 3
Rest_O1_left_out__EngineRight: run { Sure.on = Assumption - EngineRight and Design.on = Clause and Tool.kind = Spec and not O1_left_out[Run] } for 3
Rest_O1_left_out__Reader: run { Sure.on = Assumption - Reader and Design.on = Clause and Tool.kind = Spec and not O1_left_out[Run] } for 3
Rest_O1_left_out__GradeMeans: run { Sure.on = Assumption - GradeMeans and Design.on = Clause and Tool.kind = Spec and not O1_left_out[Run] } for 3
Rest_O1_left_out__TieSees: run { Sure.on = Assumption - TieSees and Design.on = Clause and Tool.kind = Spec and not O1_left_out[Run] } for 3
Rest_O1_left_out__OneMeaning: run { Sure.on = Assumption - OneMeaning and Design.on = Clause and Tool.kind = Spec and not O1_left_out[Run] } for 3
Rest_O1_left_out__PinIsA3: run { Sure.on = Assumption - PinIsA3 and Design.on = Clause and Tool.kind = Spec and not O1_left_out[Run] } for 3
Rest_O1_left_out__History: run { Sure.on = Assumption - History and Design.on = Clause and Tool.kind = Spec and not O1_left_out[Run] } for 3
Rest_O1_left_out__Stored: run { Sure.on = Assumption - Stored and Design.on = Clause and Tool.kind = Spec and not O1_left_out[Run] } for 3
Rest_O1_left_out__NoReleaseBetween: run { Sure.on = Assumption - NoReleaseBetween and Design.on = Clause and Tool.kind = Spec and not O1_left_out[Run] } for 3
Rest_O1_left_out__ServerRuns: run { Sure.on = Assumption - ServerRuns and Design.on = Clause and Tool.kind = Spec and not O1_left_out[Run] } for 3
Rest_O1_left_out__NoError: run { Sure.on = Assumption and Design.on = Clause - NoError and Tool.kind = Spec and not O1_left_out[Run] } for 3
Rest_O1_left_out__Concluded: run { Sure.on = Assumption and Design.on = Clause - Concluded and Tool.kind = Spec and not O1_left_out[Run] } for 3
Rest_O1_left_out__Agree: run { Sure.on = Assumption and Design.on = Clause - Agree and Tool.kind = Spec and not O1_left_out[Run] } for 3
Rest_O1_left_out__Asked: run { Sure.on = Assumption and Design.on = Clause - Asked and Tool.kind = Spec and not O1_left_out[Run] } for 3
Rest_O1_left_out__NotRefuted: run { Sure.on = Assumption and Design.on = Clause - NotRefuted and Tool.kind = Spec and not O1_left_out[Run] } for 3
Rest_O1_left_out__Meets: run { Sure.on = Assumption and Design.on = Clause - Meets and Tool.kind = Spec and not O1_left_out[Run] } for 3
Rest_O1_left_out__DerivesLaw: run { Sure.on = Assumption and Design.on = Clause - DerivesLaw and Tool.kind = Spec and not O1_left_out[Run] } for 3
Rest_O1_left_out__DerivesGrade: run { Sure.on = Assumption and Design.on = Clause - DerivesGrade and Tool.kind = Spec and not O1_left_out[Run] } for 3
Rest_O1_left_out__PrintsRelax: run { Sure.on = Assumption and Design.on = Clause - PrintsRelax and Tool.kind = Spec and not O1_left_out[Run] } for 3
Rest_O1_left_out__PrintsUntied: run { Sure.on = Assumption and Design.on = Clause - PrintsUntied and Tool.kind = Spec and not O1_left_out[Run] } for 3
Rest_O1_left_out__PrintsPlain: run { Sure.on = Assumption and Design.on = Clause - PrintsPlain and Tool.kind = Spec and not O1_left_out[Run] } for 3
Rest_O1_left_out__SaysRecords: run { Sure.on = Assumption and Design.on = Clause - SaysRecords and Tool.kind = Spec and not O1_left_out[Run] } for 3
Rest_O1_left_out__CountsPromise: run { Sure.on = Assumption and Design.on = Clause - CountsPromise and Tool.kind = Spec and not O1_left_out[Run] } for 3
Rest_O1_left_out__CountsRelax: run { Sure.on = Assumption and Design.on = Clause - CountsRelax and Tool.kind = Spec and not O1_left_out[Run] } for 3
Rest_O1_left_out__CountsTie: run { Sure.on = Assumption and Design.on = Clause - CountsTie and Tool.kind = Spec and not O1_left_out[Run] } for 3
Rest_O1_left_out__CountsShown: run { Sure.on = Assumption and Design.on = Clause - CountsShown and Tool.kind = Spec and not O1_left_out[Run] } for 3
Rest_O1_left_out__CountsPin: run { Sure.on = Assumption and Design.on = Clause - CountsPin and Tool.kind = Spec and not O1_left_out[Run] } for 3
Rest_O1_left_out__CountsBoth: run { Sure.on = Assumption and Design.on = Clause - CountsBoth and Tool.kind = Spec and not O1_left_out[Run] } for 3
Rest_O1_left_out__GateGreen: run { Sure.on = Assumption and Design.on = Clause - GateGreen and Tool.kind = Spec and not O1_left_out[Run] } for 3
Rest_O2_source__EngineRight: run { Sure.on = Assumption - EngineRight and Design.on = Clause and Tool.kind = Spec and not O2_source[Run] } for 3
Rest_O2_source__Reader: run { Sure.on = Assumption - Reader and Design.on = Clause and Tool.kind = Spec and not O2_source[Run] } for 3
Rest_O2_source__GradeMeans: run { Sure.on = Assumption - GradeMeans and Design.on = Clause and Tool.kind = Spec and not O2_source[Run] } for 3
Rest_O2_source__TieSees: run { Sure.on = Assumption - TieSees and Design.on = Clause and Tool.kind = Spec and not O2_source[Run] } for 3
Rest_O2_source__OneMeaning: run { Sure.on = Assumption - OneMeaning and Design.on = Clause and Tool.kind = Spec and not O2_source[Run] } for 3
Rest_O2_source__PinIsA3: run { Sure.on = Assumption - PinIsA3 and Design.on = Clause and Tool.kind = Spec and not O2_source[Run] } for 3
Rest_O2_source__History: run { Sure.on = Assumption - History and Design.on = Clause and Tool.kind = Spec and not O2_source[Run] } for 3
Rest_O2_source__Stored: run { Sure.on = Assumption - Stored and Design.on = Clause and Tool.kind = Spec and not O2_source[Run] } for 3
Rest_O2_source__NoReleaseBetween: run { Sure.on = Assumption - NoReleaseBetween and Design.on = Clause and Tool.kind = Spec and not O2_source[Run] } for 3
Rest_O2_source__ServerRuns: run { Sure.on = Assumption - ServerRuns and Design.on = Clause and Tool.kind = Spec and not O2_source[Run] } for 3
Rest_O2_source__NoError: run { Sure.on = Assumption and Design.on = Clause - NoError and Tool.kind = Spec and not O2_source[Run] } for 3
Rest_O2_source__Concluded: run { Sure.on = Assumption and Design.on = Clause - Concluded and Tool.kind = Spec and not O2_source[Run] } for 3
Rest_O2_source__Agree: run { Sure.on = Assumption and Design.on = Clause - Agree and Tool.kind = Spec and not O2_source[Run] } for 3
Rest_O2_source__Asked: run { Sure.on = Assumption and Design.on = Clause - Asked and Tool.kind = Spec and not O2_source[Run] } for 3
Rest_O2_source__NotRefuted: run { Sure.on = Assumption and Design.on = Clause - NotRefuted and Tool.kind = Spec and not O2_source[Run] } for 3
Rest_O2_source__Meets: run { Sure.on = Assumption and Design.on = Clause - Meets and Tool.kind = Spec and not O2_source[Run] } for 3
Rest_O2_source__DerivesLaw: run { Sure.on = Assumption and Design.on = Clause - DerivesLaw and Tool.kind = Spec and not O2_source[Run] } for 3
Rest_O2_source__DerivesGrade: run { Sure.on = Assumption and Design.on = Clause - DerivesGrade and Tool.kind = Spec and not O2_source[Run] } for 3
Rest_O2_source__PrintsRelax: run { Sure.on = Assumption and Design.on = Clause - PrintsRelax and Tool.kind = Spec and not O2_source[Run] } for 3
Rest_O2_source__PrintsUntied: run { Sure.on = Assumption and Design.on = Clause - PrintsUntied and Tool.kind = Spec and not O2_source[Run] } for 3
Rest_O2_source__PrintsPlain: run { Sure.on = Assumption and Design.on = Clause - PrintsPlain and Tool.kind = Spec and not O2_source[Run] } for 3
Rest_O2_source__SaysRecords: run { Sure.on = Assumption and Design.on = Clause - SaysRecords and Tool.kind = Spec and not O2_source[Run] } for 3
Rest_O2_source__CountsPromise: run { Sure.on = Assumption and Design.on = Clause - CountsPromise and Tool.kind = Spec and not O2_source[Run] } for 3
Rest_O2_source__CountsRelax: run { Sure.on = Assumption and Design.on = Clause - CountsRelax and Tool.kind = Spec and not O2_source[Run] } for 3
Rest_O2_source__CountsTie: run { Sure.on = Assumption and Design.on = Clause - CountsTie and Tool.kind = Spec and not O2_source[Run] } for 3
Rest_O2_source__CountsShown: run { Sure.on = Assumption and Design.on = Clause - CountsShown and Tool.kind = Spec and not O2_source[Run] } for 3
Rest_O2_source__CountsPin: run { Sure.on = Assumption and Design.on = Clause - CountsPin and Tool.kind = Spec and not O2_source[Run] } for 3
Rest_O2_source__CountsBoth: run { Sure.on = Assumption and Design.on = Clause - CountsBoth and Tool.kind = Spec and not O2_source[Run] } for 3
Rest_O2_source__GateGreen: run { Sure.on = Assumption and Design.on = Clause - GateGreen and Tool.kind = Spec and not O2_source[Run] } for 3
Rest_O3_run__EngineRight: run { Sure.on = Assumption - EngineRight and Design.on = Clause and Tool.kind = Spec and not O3_run[Run] } for 3
Rest_O3_run__Reader: run { Sure.on = Assumption - Reader and Design.on = Clause and Tool.kind = Spec and not O3_run[Run] } for 3
Rest_O3_run__GradeMeans: run { Sure.on = Assumption - GradeMeans and Design.on = Clause and Tool.kind = Spec and not O3_run[Run] } for 3
Rest_O3_run__TieSees: run { Sure.on = Assumption - TieSees and Design.on = Clause and Tool.kind = Spec and not O3_run[Run] } for 3
Rest_O3_run__OneMeaning: run { Sure.on = Assumption - OneMeaning and Design.on = Clause and Tool.kind = Spec and not O3_run[Run] } for 3
Rest_O3_run__PinIsA3: run { Sure.on = Assumption - PinIsA3 and Design.on = Clause and Tool.kind = Spec and not O3_run[Run] } for 3
Rest_O3_run__History: run { Sure.on = Assumption - History and Design.on = Clause and Tool.kind = Spec and not O3_run[Run] } for 3
Rest_O3_run__Stored: run { Sure.on = Assumption - Stored and Design.on = Clause and Tool.kind = Spec and not O3_run[Run] } for 3
Rest_O3_run__NoReleaseBetween: run { Sure.on = Assumption - NoReleaseBetween and Design.on = Clause and Tool.kind = Spec and not O3_run[Run] } for 3
Rest_O3_run__ServerRuns: run { Sure.on = Assumption - ServerRuns and Design.on = Clause and Tool.kind = Spec and not O3_run[Run] } for 3
Rest_O3_run__NoError: run { Sure.on = Assumption and Design.on = Clause - NoError and Tool.kind = Spec and not O3_run[Run] } for 3
Rest_O3_run__Concluded: run { Sure.on = Assumption and Design.on = Clause - Concluded and Tool.kind = Spec and not O3_run[Run] } for 3
Rest_O3_run__Agree: run { Sure.on = Assumption and Design.on = Clause - Agree and Tool.kind = Spec and not O3_run[Run] } for 3
Rest_O3_run__Asked: run { Sure.on = Assumption and Design.on = Clause - Asked and Tool.kind = Spec and not O3_run[Run] } for 3
Rest_O3_run__NotRefuted: run { Sure.on = Assumption and Design.on = Clause - NotRefuted and Tool.kind = Spec and not O3_run[Run] } for 3
Rest_O3_run__Meets: run { Sure.on = Assumption and Design.on = Clause - Meets and Tool.kind = Spec and not O3_run[Run] } for 3
Rest_O3_run__DerivesLaw: run { Sure.on = Assumption and Design.on = Clause - DerivesLaw and Tool.kind = Spec and not O3_run[Run] } for 3
Rest_O3_run__DerivesGrade: run { Sure.on = Assumption and Design.on = Clause - DerivesGrade and Tool.kind = Spec and not O3_run[Run] } for 3
Rest_O3_run__PrintsRelax: run { Sure.on = Assumption and Design.on = Clause - PrintsRelax and Tool.kind = Spec and not O3_run[Run] } for 3
Rest_O3_run__PrintsUntied: run { Sure.on = Assumption and Design.on = Clause - PrintsUntied and Tool.kind = Spec and not O3_run[Run] } for 3
Rest_O3_run__PrintsPlain: run { Sure.on = Assumption and Design.on = Clause - PrintsPlain and Tool.kind = Spec and not O3_run[Run] } for 3
Rest_O3_run__SaysRecords: run { Sure.on = Assumption and Design.on = Clause - SaysRecords and Tool.kind = Spec and not O3_run[Run] } for 3
Rest_O3_run__CountsPromise: run { Sure.on = Assumption and Design.on = Clause - CountsPromise and Tool.kind = Spec and not O3_run[Run] } for 3
Rest_O3_run__CountsRelax: run { Sure.on = Assumption and Design.on = Clause - CountsRelax and Tool.kind = Spec and not O3_run[Run] } for 3
Rest_O3_run__CountsTie: run { Sure.on = Assumption and Design.on = Clause - CountsTie and Tool.kind = Spec and not O3_run[Run] } for 3
Rest_O3_run__CountsShown: run { Sure.on = Assumption and Design.on = Clause - CountsShown and Tool.kind = Spec and not O3_run[Run] } for 3
Rest_O3_run__CountsPin: run { Sure.on = Assumption and Design.on = Clause - CountsPin and Tool.kind = Spec and not O3_run[Run] } for 3
Rest_O3_run__CountsBoth: run { Sure.on = Assumption and Design.on = Clause - CountsBoth and Tool.kind = Spec and not O3_run[Run] } for 3
Rest_O3_run__GateGreen: run { Sure.on = Assumption and Design.on = Clause - GateGreen and Tool.kind = Spec and not O3_run[Run] } for 3
Rest_O3_release__EngineRight: run { Sure.on = Assumption - EngineRight and Design.on = Clause and Tool.kind = Spec and not O3_release } for 3
Rest_O3_release__Reader: run { Sure.on = Assumption - Reader and Design.on = Clause and Tool.kind = Spec and not O3_release } for 3
Rest_O3_release__GradeMeans: run { Sure.on = Assumption - GradeMeans and Design.on = Clause and Tool.kind = Spec and not O3_release } for 3
Rest_O3_release__TieSees: run { Sure.on = Assumption - TieSees and Design.on = Clause and Tool.kind = Spec and not O3_release } for 3
Rest_O3_release__OneMeaning: run { Sure.on = Assumption - OneMeaning and Design.on = Clause and Tool.kind = Spec and not O3_release } for 3
Rest_O3_release__PinIsA3: run { Sure.on = Assumption - PinIsA3 and Design.on = Clause and Tool.kind = Spec and not O3_release } for 3
Rest_O3_release__History: run { Sure.on = Assumption - History and Design.on = Clause and Tool.kind = Spec and not O3_release } for 3
Rest_O3_release__Stored: run { Sure.on = Assumption - Stored and Design.on = Clause and Tool.kind = Spec and not O3_release } for 3
Rest_O3_release__NoReleaseBetween: run { Sure.on = Assumption - NoReleaseBetween and Design.on = Clause and Tool.kind = Spec and not O3_release } for 3
Rest_O3_release__ServerRuns: run { Sure.on = Assumption - ServerRuns and Design.on = Clause and Tool.kind = Spec and not O3_release } for 3
Rest_O3_release__NoError: run { Sure.on = Assumption and Design.on = Clause - NoError and Tool.kind = Spec and not O3_release } for 3
Rest_O3_release__Concluded: run { Sure.on = Assumption and Design.on = Clause - Concluded and Tool.kind = Spec and not O3_release } for 3
Rest_O3_release__Agree: run { Sure.on = Assumption and Design.on = Clause - Agree and Tool.kind = Spec and not O3_release } for 3
Rest_O3_release__Asked: run { Sure.on = Assumption and Design.on = Clause - Asked and Tool.kind = Spec and not O3_release } for 3
Rest_O3_release__NotRefuted: run { Sure.on = Assumption and Design.on = Clause - NotRefuted and Tool.kind = Spec and not O3_release } for 3
Rest_O3_release__Meets: run { Sure.on = Assumption and Design.on = Clause - Meets and Tool.kind = Spec and not O3_release } for 3
Rest_O3_release__DerivesLaw: run { Sure.on = Assumption and Design.on = Clause - DerivesLaw and Tool.kind = Spec and not O3_release } for 3
Rest_O3_release__DerivesGrade: run { Sure.on = Assumption and Design.on = Clause - DerivesGrade and Tool.kind = Spec and not O3_release } for 3
Rest_O3_release__PrintsRelax: run { Sure.on = Assumption and Design.on = Clause - PrintsRelax and Tool.kind = Spec and not O3_release } for 3
Rest_O3_release__PrintsUntied: run { Sure.on = Assumption and Design.on = Clause - PrintsUntied and Tool.kind = Spec and not O3_release } for 3
Rest_O3_release__PrintsPlain: run { Sure.on = Assumption and Design.on = Clause - PrintsPlain and Tool.kind = Spec and not O3_release } for 3
Rest_O3_release__SaysRecords: run { Sure.on = Assumption and Design.on = Clause - SaysRecords and Tool.kind = Spec and not O3_release } for 3
Rest_O3_release__CountsPromise: run { Sure.on = Assumption and Design.on = Clause - CountsPromise and Tool.kind = Spec and not O3_release } for 3
Rest_O3_release__CountsRelax: run { Sure.on = Assumption and Design.on = Clause - CountsRelax and Tool.kind = Spec and not O3_release } for 3
Rest_O3_release__CountsTie: run { Sure.on = Assumption and Design.on = Clause - CountsTie and Tool.kind = Spec and not O3_release } for 3
Rest_O3_release__CountsShown: run { Sure.on = Assumption and Design.on = Clause - CountsShown and Tool.kind = Spec and not O3_release } for 3
Rest_O3_release__CountsPin: run { Sure.on = Assumption and Design.on = Clause - CountsPin and Tool.kind = Spec and not O3_release } for 3
Rest_O3_release__CountsBoth: run { Sure.on = Assumption and Design.on = Clause - CountsBoth and Tool.kind = Spec and not O3_release } for 3
Rest_O3_release__GateGreen: run { Sure.on = Assumption and Design.on = Clause - GateGreen and Tool.kind = Spec and not O3_release } for 3
Rest_Useful__EngineRight: run { Sure.on = Assumption - EngineRight and Design.on = Clause and Tool.kind = Spec and not Useful[Run] } for 3
Rest_Useful__Reader: run { Sure.on = Assumption - Reader and Design.on = Clause and Tool.kind = Spec and not Useful[Run] } for 3
Rest_Useful__GradeMeans: run { Sure.on = Assumption - GradeMeans and Design.on = Clause and Tool.kind = Spec and not Useful[Run] } for 3
Rest_Useful__TieSees: run { Sure.on = Assumption - TieSees and Design.on = Clause and Tool.kind = Spec and not Useful[Run] } for 3
Rest_Useful__OneMeaning: run { Sure.on = Assumption - OneMeaning and Design.on = Clause and Tool.kind = Spec and not Useful[Run] } for 3
Rest_Useful__PinIsA3: run { Sure.on = Assumption - PinIsA3 and Design.on = Clause and Tool.kind = Spec and not Useful[Run] } for 3
Rest_Useful__History: run { Sure.on = Assumption - History and Design.on = Clause and Tool.kind = Spec and not Useful[Run] } for 3
Rest_Useful__Stored: run { Sure.on = Assumption - Stored and Design.on = Clause and Tool.kind = Spec and not Useful[Run] } for 3
Rest_Useful__NoReleaseBetween: run { Sure.on = Assumption - NoReleaseBetween and Design.on = Clause and Tool.kind = Spec and not Useful[Run] } for 3
Rest_Useful__ServerRuns: run { Sure.on = Assumption - ServerRuns and Design.on = Clause and Tool.kind = Spec and not Useful[Run] } for 3
Rest_Useful__NoError: run { Sure.on = Assumption and Design.on = Clause - NoError and Tool.kind = Spec and not Useful[Run] } for 3
Rest_Useful__Concluded: run { Sure.on = Assumption and Design.on = Clause - Concluded and Tool.kind = Spec and not Useful[Run] } for 3
Rest_Useful__Agree: run { Sure.on = Assumption and Design.on = Clause - Agree and Tool.kind = Spec and not Useful[Run] } for 3
Rest_Useful__Asked: run { Sure.on = Assumption and Design.on = Clause - Asked and Tool.kind = Spec and not Useful[Run] } for 3
Rest_Useful__NotRefuted: run { Sure.on = Assumption and Design.on = Clause - NotRefuted and Tool.kind = Spec and not Useful[Run] } for 3
Rest_Useful__Meets: run { Sure.on = Assumption and Design.on = Clause - Meets and Tool.kind = Spec and not Useful[Run] } for 3
Rest_Useful__DerivesLaw: run { Sure.on = Assumption and Design.on = Clause - DerivesLaw and Tool.kind = Spec and not Useful[Run] } for 3
Rest_Useful__DerivesGrade: run { Sure.on = Assumption and Design.on = Clause - DerivesGrade and Tool.kind = Spec and not Useful[Run] } for 3
Rest_Useful__PrintsRelax: run { Sure.on = Assumption and Design.on = Clause - PrintsRelax and Tool.kind = Spec and not Useful[Run] } for 3
Rest_Useful__PrintsUntied: run { Sure.on = Assumption and Design.on = Clause - PrintsUntied and Tool.kind = Spec and not Useful[Run] } for 3
Rest_Useful__PrintsPlain: run { Sure.on = Assumption and Design.on = Clause - PrintsPlain and Tool.kind = Spec and not Useful[Run] } for 3
Rest_Useful__SaysRecords: run { Sure.on = Assumption and Design.on = Clause - SaysRecords and Tool.kind = Spec and not Useful[Run] } for 3
Rest_Useful__CountsPromise: run { Sure.on = Assumption and Design.on = Clause - CountsPromise and Tool.kind = Spec and not Useful[Run] } for 3
Rest_Useful__CountsRelax: run { Sure.on = Assumption and Design.on = Clause - CountsRelax and Tool.kind = Spec and not Useful[Run] } for 3
Rest_Useful__CountsTie: run { Sure.on = Assumption and Design.on = Clause - CountsTie and Tool.kind = Spec and not Useful[Run] } for 3
Rest_Useful__CountsShown: run { Sure.on = Assumption and Design.on = Clause - CountsShown and Tool.kind = Spec and not Useful[Run] } for 3
Rest_Useful__CountsPin: run { Sure.on = Assumption and Design.on = Clause - CountsPin and Tool.kind = Spec and not Useful[Run] } for 3
Rest_Useful__CountsBoth: run { Sure.on = Assumption and Design.on = Clause - CountsBoth and Tool.kind = Spec and not Useful[Run] } for 3
Rest_Useful__GateGreen: run { Sure.on = Assumption and Design.on = Clause - GateGreen and Tool.kind = Spec and not Useful[Run] } for 3
Rest_NoNoise__EngineRight: run { Sure.on = Assumption - EngineRight and Design.on = Clause and Tool.kind = Spec and not NoNoise[Run] } for 3
Rest_NoNoise__Reader: run { Sure.on = Assumption - Reader and Design.on = Clause and Tool.kind = Spec and not NoNoise[Run] } for 3
Rest_NoNoise__GradeMeans: run { Sure.on = Assumption - GradeMeans and Design.on = Clause and Tool.kind = Spec and not NoNoise[Run] } for 3
Rest_NoNoise__TieSees: run { Sure.on = Assumption - TieSees and Design.on = Clause and Tool.kind = Spec and not NoNoise[Run] } for 3
Rest_NoNoise__OneMeaning: run { Sure.on = Assumption - OneMeaning and Design.on = Clause and Tool.kind = Spec and not NoNoise[Run] } for 3
Rest_NoNoise__PinIsA3: run { Sure.on = Assumption - PinIsA3 and Design.on = Clause and Tool.kind = Spec and not NoNoise[Run] } for 3
Rest_NoNoise__History: run { Sure.on = Assumption - History and Design.on = Clause and Tool.kind = Spec and not NoNoise[Run] } for 3
Rest_NoNoise__Stored: run { Sure.on = Assumption - Stored and Design.on = Clause and Tool.kind = Spec and not NoNoise[Run] } for 3
Rest_NoNoise__NoReleaseBetween: run { Sure.on = Assumption - NoReleaseBetween and Design.on = Clause and Tool.kind = Spec and not NoNoise[Run] } for 3
Rest_NoNoise__ServerRuns: run { Sure.on = Assumption - ServerRuns and Design.on = Clause and Tool.kind = Spec and not NoNoise[Run] } for 3
Rest_NoNoise__NoError: run { Sure.on = Assumption and Design.on = Clause - NoError and Tool.kind = Spec and not NoNoise[Run] } for 3
Rest_NoNoise__Concluded: run { Sure.on = Assumption and Design.on = Clause - Concluded and Tool.kind = Spec and not NoNoise[Run] } for 3
Rest_NoNoise__Agree: run { Sure.on = Assumption and Design.on = Clause - Agree and Tool.kind = Spec and not NoNoise[Run] } for 3
Rest_NoNoise__Asked: run { Sure.on = Assumption and Design.on = Clause - Asked and Tool.kind = Spec and not NoNoise[Run] } for 3
Rest_NoNoise__NotRefuted: run { Sure.on = Assumption and Design.on = Clause - NotRefuted and Tool.kind = Spec and not NoNoise[Run] } for 3
Rest_NoNoise__Meets: run { Sure.on = Assumption and Design.on = Clause - Meets and Tool.kind = Spec and not NoNoise[Run] } for 3
Rest_NoNoise__DerivesLaw: run { Sure.on = Assumption and Design.on = Clause - DerivesLaw and Tool.kind = Spec and not NoNoise[Run] } for 3
Rest_NoNoise__DerivesGrade: run { Sure.on = Assumption and Design.on = Clause - DerivesGrade and Tool.kind = Spec and not NoNoise[Run] } for 3
Rest_NoNoise__PrintsRelax: run { Sure.on = Assumption and Design.on = Clause - PrintsRelax and Tool.kind = Spec and not NoNoise[Run] } for 3
Rest_NoNoise__PrintsUntied: run { Sure.on = Assumption and Design.on = Clause - PrintsUntied and Tool.kind = Spec and not NoNoise[Run] } for 3
Rest_NoNoise__PrintsPlain: run { Sure.on = Assumption and Design.on = Clause - PrintsPlain and Tool.kind = Spec and not NoNoise[Run] } for 3
Rest_NoNoise__SaysRecords: run { Sure.on = Assumption and Design.on = Clause - SaysRecords and Tool.kind = Spec and not NoNoise[Run] } for 3
Rest_NoNoise__CountsPromise: run { Sure.on = Assumption and Design.on = Clause - CountsPromise and Tool.kind = Spec and not NoNoise[Run] } for 3
Rest_NoNoise__CountsRelax: run { Sure.on = Assumption and Design.on = Clause - CountsRelax and Tool.kind = Spec and not NoNoise[Run] } for 3
Rest_NoNoise__CountsTie: run { Sure.on = Assumption and Design.on = Clause - CountsTie and Tool.kind = Spec and not NoNoise[Run] } for 3
Rest_NoNoise__CountsShown: run { Sure.on = Assumption and Design.on = Clause - CountsShown and Tool.kind = Spec and not NoNoise[Run] } for 3
Rest_NoNoise__CountsPin: run { Sure.on = Assumption and Design.on = Clause - CountsPin and Tool.kind = Spec and not NoNoise[Run] } for 3
Rest_NoNoise__CountsBoth: run { Sure.on = Assumption and Design.on = Clause - CountsBoth and Tool.kind = Spec and not NoNoise[Run] } for 3
Rest_NoNoise__GateGreen: run { Sure.on = Assumption and Design.on = Clause - GateGreen and Tool.kind = Spec and not NoNoise[Run] } for 3
