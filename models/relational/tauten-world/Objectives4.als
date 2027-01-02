/*
 * The charter's objectives O1 to O3, asked of tauten 3.0 again. Definitions: Defs4 (Lean at `30a9845`, the same at
 * `ead1a11`), pages 4, 6 to 9 at `ead1a11`, and the accepted wording of the rule of publication (Protocol4).
 *
 * The tool puts out typed things: a colour, a word for each claim, what it left out by topic, what it counts by base and
 * kind. `Ought` says what each of them has to be, from the facts of the commit and the records, and calls no function
 * of the tool. Every assert is an equality, so a tool that prints or counts everything fails as one that prints nothing.
 * `Sure` switches the assumptions, `Design` the clauses of the design, `Tool` chooses the tool.
 */
module Objectives4
open Defs4

sig Fn {} sig File {}
sig Commit {
  fns, decides, owesLaw: set Fn,          // in truth, as the compiler has it
  seenFns, seenDecides, seenOwes: set Fn, // the rows of the reader
  promise: Claim -> lone Promise, tasks: Claim -> Task,
  subj: Claim -> lone Fn,
  grade: Claim -> lone Fn,                // the claim that the laws of a function determine it
  real: Claim -> Point,                   // where the claim is true
  looks: set Claim,                       // the law depends on its function
  relaxed: Claim -> lone Hash,            // a relaxation of a claim, by its content
  files, tied, drifted, caught: set File,
  rests: Claim -> File,                   // the files beside the Rust that a claim rests on
  pin: one Pin
}
abstract sig Pin {} one sig A3, Another extends Pin {}
abstract sig Which {} one sig Fork, Last extends Which {}
abstract sig Topic {} one sig Relaxed, Lowered, Untied, Plain, Unmet extends Topic {}
abstract sig More {} one sig KTie, KPin extends More {}              // kinds of entry that Defs4 has not
sig Run {
  on: one Commit, records: Claim -> Task -> Ev, errs: set Err,
  base: Which -> lone Run,                // in truth: the qualified run where the change began, and that of the last release
  seen: Which -> lone Run,                // whose manifests the server gave
  says: Claim -> Ev, prints: Topic -> (Claim + File + Fn), counts: Which -> (Kind + More) -> (Claim + File + Pin)
}
sig Good in Run {}
sig Release { commit: one Commit, evidence: one Run, last: lone Run, lists: (Kind + More) -> (Claim + File + Pin) }

abstract sig Assumption {}
one sig EngineRight, Reader, GradeEach, GradeAll, TieSees, PinIsA3, History, Stored, ServerRuns extends Assumption {}
one sig Sure { on: set Assumption }
abstract sig Clause {}
one sig NoError, Concluded, Agree, Asked, NotRefuted, Meets, DerivesLaw, DerivesGrade, TieRed, PrintsRelaxed, PrintsLowered, PrintsUntied,
  PrintsPlain, PrintsUnmet, SaysRecords, SaysTied, SaysPassed, CountsPromise, CountsTasks, CountsShown, CountsRelaxed, CountsTie, CountsPin, GateGreen, GateBase
  extends Clause {}
one sig Design { on: set Clause }
abstract sig Kinds {}
one sig Spec, DoesNothing, AlwaysRed, AlwaysGreen, AnyRecord, CountsAll, SaysAll, IgnoresBad, ListsNothing extends Kinds {}
one sig Tool { kind: one Kinds }

// ---------------------------------------------------------------- the world
fact World {
  all c: Commit {
    c.decides in c.owesLaw and c.owesLaw in c.fns
    c.subj.Fn = c.promise.Promise and c.subj[Claim] in c.fns and c.grade in c.subj
    c.tasks.Task + c.real.Point + c.looks + c.relaxed.Hash + c.rests.File in c.promise.Promise
    no c.tasks[Claim].purpose & Replay
    c.rests[Claim] + c.tied + c.drifted in c.files and c.caught in c.drifted & c.tied
    { k: Claim | k.(c.promise).min = Waived } in c.relaxed.Hash              // a waiver is a relaxation
  }
  all r: Run, w: Which | r.on not in w.(r.base).on
}
fun owed[c: Commit]: Claim -> Min { { k: Claim, m: Min | some k.(c.promise) and m = k.(c.promise).min } }
fun needs[c: Commit]: set Claim { owed[c].Need }
fun lowered[c: Commit]: set Claim { owed[c].(Waived + Structural) }
fun planned[c: Commit]: Claim -> Task { { k: needs[c], t: Task | t in k.(c.tasks) } }
fun laws[c: Commit, f: Fn]: set Claim { c.subj.f - c.grade.Fn }

// ---------------------------------------------------------------- the assumptions
fact A_Engine { EngineRight in Sure.on implies all r: Run, k: Claim, e: k.(r.records)[Task] & Held | e.cover in k.(r.on.real) }
fact A_Reader { Reader in Sure.on implies all c: Commit | c.seenFns = c.fns and c.seenDecides = c.decides and c.seenOwes = c.owesLaw }
/* the strong one of round 3: a grade that holds somewhere means that no law of the function is idle */
fact A_GradeEach { GradeEach in Sure.on implies all c: Commit, k: c.grade.Fn | some k.(c.real) implies laws[c, k.(c.subj)] in c.looks }
/* what page 4 and the runs of mutants give: the laws together depend on the function, so some law does */
fact A_GradeAll { GradeAll in Sure.on implies all c: Commit, k: c.grade.Fn | some k.(c.real) implies some laws[c, k.(c.subj)] & c.looks }
fact A_Tie { TieSees in Sure.on implies all c: Commit | c.drifted & c.tied in c.caught }
fact A_Pin { PinIsA3 in Sure.on implies all r: Run | r.on.pin = A3 }
fact A_History { History in Sure.on implies all r: Run | Fork.(r.seen) = Fork.(r.base) }
fact A_Stored { Stored in Sure.on implies all r: Run | Last.(r.seen) = Last.(r.base) }
fact A_Server { ServerRuns in Sure.on implies {
  all r: Run | r.records.Ev in planned[r.on] and all t: Task, e: t.(Claim.(r.records)) & Held | e.base = t.engine
  all e: Release | e.evidence.on = e.commit
} }
fact Bases { all r: Run | Which.(r.seen) + Which.(r.base) in Good and r not in Which.(r.seen + r.base) }

// ---------------------------------------------------------------- the tool
pred colour[r: Run] { let obs = owed[r.on], J = planned[r.on], R = r.records {
  NoError in Design.on implies no r.errs
  Concluded in Design.on implies all k: Claim, t: k.J | some t.(k.R)
  Agree in Design.on implies all k: Claim, t: Task | lone t.(k.R)
  Asked in Design.on implies some Claim.obs - Waived
  NotRefuted in Design.on implies all k: obs.Min | not refutes[R, k]
  Meets in Design.on implies all k: Claim, m: k.obs & Need | some e: k.R[Task] | meets[e, m]
  DerivesLaw in Design.on implies all f: r.on.seenOwes | some laws[r.on, f]
  DerivesGrade in Design.on implies all f: r.on.seenDecides | some r.on.grade.f
  TieRed in Design.on implies no r.on.caught
} }
/* page 8.5, `word.tied`: a strength is printed only where every file under the claim is tied. `SaysPassed` is in no page: and
 * none of those ties is red in this run. */
fun said[r: Run]: Claim -> Ev { { k: owed[r.on].Min, e: k.(r.records)[Task] & Held |
  (SaysTied in Design.on implies k.(r.on.rests) in r.on.tied) and (SaysPassed in Design.on implies no k.(r.on.rests) & r.on.caught) } }
fun topics[r: Run]: Topic -> (Claim + File + Fn) {
  (PrintsRelaxed in Design.on => Relaxed -> r.on.relaxed.Hash else none -> none)
  + (PrintsLowered in Design.on => Lowered -> lowered[r.on] else none -> none)
  + (PrintsUntied in Design.on => Untied -> (r.on.files - r.on.tied) else none -> none)
  + (PrintsPlain in Design.on => Plain -> unchecked[r.on.seenFns, r.on.subj, owed[r.on]] else none -> none)
  + (PrintsUnmet in Design.on => Unmet -> { k: needs[r.on] | not sat[r.records, k, k.(owed[r.on])] } else none -> none)
}
/* against one base, by the tool of the base. With no base: every relaxation, every file without a tie, the pin. */
fun entries[r: Run, b: lone Run]: (Kind + More) -> (Claim + File + Pin) {
  (CountsPromise in Design.on => KPromise -> { k: Claim | some b and k in lostPromises[r.on.promise, b.on.promise] } else none -> none)
  + (CountsTasks in Design.on => KTasks -> { k: Claim | some b and k in lostTasks[r.on.promise, b.on.promise, r.on.tasks, b.on.tasks] } else none -> none)
  + (CountsShown in Design.on => KShown -> { k: Claim | some b and k in lostShown[r.on.promise, b.on.promise, lasting[r.records], lasting[b.records]] } else none -> none)
  + (CountsRelaxed in Design.on => KRelaxation -> newRelaxations[r.on.relaxed, b.on.relaxed] else none -> none)
  + (CountsTie in Design.on => KTie -> ((r.on.files - r.on.tied) - (b.on.files - b.on.tied)) else none -> none)
  + (CountsPin in Design.on => KPin -> (r.on.pin - b.on.pin) else none -> none)
}
fact TheTool { all r: Run {
  r.on.pin = A3 implies {
    Tool.kind in Spec + CountsAll + SaysAll + ListsNothing implies (r in Good iff colour[r])
    Tool.kind in DoesNothing + AlwaysRed implies r not in Good
    Tool.kind = AlwaysGreen implies r in Good
    Tool.kind = AnyRecord implies (r in Good iff (no r.errs and some Claim.(owed[r.on]) - Waived and all k: needs[r.on] | some k.(r.records)[Task]))
    Tool.kind = IgnoresBad implies (r in Good iff (some Claim.(owed[r.on]) - Waived
      and (all k: Claim, m: k.(owed[r.on]) & Need | some e: k.(r.records)[Task] | meets[e, m])
      and (all f: r.on.seenOwes | some laws[r.on, f]) and (all f: r.on.seenDecides | some r.on.grade.f) and no r.on.caught))
    Tool.kind in DoesNothing + AlwaysGreen implies no r.says and no r.prints
    Tool.kind = IgnoresBad implies no r.says and r.prints = Topic -> (Claim + File + Fn)
    Tool.kind in Spec + AlwaysRed + AnyRecord + CountsAll + ListsNothing implies (SaysRecords in Design.on implies r.says = said[r])
    Tool.kind = SaysAll implies r.says = needs[r.on] -> { e: Held | e.cover = Point }
    Tool.kind in Spec + AlwaysRed + AnyRecord + CountsAll + SaysAll + ListsNothing implies r.prints = topics[r]
  }
  Tool.kind in Spec + AlwaysRed + AnyRecord + SaysAll + IgnoresBad + ListsNothing implies all w: Which | w.(r.counts) = entries[r, w.(r.seen)]
  Tool.kind in DoesNothing + AlwaysGreen implies no r.counts
  Tool.kind = CountsAll implies all w: Which | w.(r.counts) = (Kind + More) -> (Claim + File + Pin)
} }
fact Releases { all e: Release {
  GateGreen in Design.on implies e.evidence in Good
  GateBase in Design.on implies Last.(e.evidence.seen) = e.last        // the rule of publication, else it is qualified again
  e.last in Good and e.last.on != e.commit
  Tool.kind in Spec + AlwaysRed + AnyRecord + CountsAll + SaysAll + IgnoresBad implies e.lists = Last.(e.evidence.counts)
  Tool.kind in DoesNothing + AlwaysGreen + ListsNothing implies no e.lists
} }

// ---------------------------------------------------------------- what each of them has to be
/* No function of the tool or of Defs4 is called below this line, up to the asserts. */
pred isOwed[c: Commit, k: Claim] { some k.(c.promise) }
pred asks[c: Commit, k: Claim] { some k.(c.promise).min & Need }
pred enough[e: Ev, n: Need] { e in Held and no n.owes - e.cover and e.base in n.admits and no e.assumes - n.allows }
pred lawOf[c: Commit, k: Claim, f: Fn] { k.(c.subj) = f and no k.(c.grade) }
/* green, both ways: nothing went wrong, everything asked has one answer, everything owed is met, nothing owed is missing */
pred oughtGreen[r: Run] { let c = r.on {
  #r.errs = 0
  some k: Claim | isOwed[c, k] and k.(c.promise).min != Waived
  all k: Claim | asks[c, k] implies all t: k.(c.tasks) | one t.(k.(r.records))
  all k: Claim, t: Task | not (#t.(k.(r.records)) > 1)
  no k: Claim, t: Task, e: Refuted | isOwed[c, k] and k -> t -> e in r.records
  all k: Claim | asks[c, k] implies some t: Task, e: t.(k.(r.records)) | enough[e, k.(c.promise).min]
  all f: c.owesLaw | some k: Claim | lawOf[c, k, f]
  all f: c.decides | some c.grade.f
  no c.drifted & c.caught
} }
pred O1_green[R: set Run] { all r: R | r in Good iff oughtGreen[r] }
/* what a green says of the product: what was owed is true where it was owed, and for each function that decides, a law
 * that looks at it was met at its minimum, or its claims are printed as lowered */
pred O1_true[R: set Run] { all r: R & Good | let c = r.on {
  all k: Claim | asks[c, k] implies k.(c.promise).min.owes in k.(c.real)
  all f: c.decides | (some k: c.looks | lawOf[c, k, f] and asks[c, k] and k.(c.promise).min.owes in k.(c.real))
    or (some k: Claim | k.(c.subj) = f and not asks[c, k] and Lowered -> k in r.prints)
  all f: c.owesLaw | some k: Claim | lawOf[c, k, f] and (asks[c, k] or Lowered -> k in r.prints)
} }
/* the word for a claim: every record that held and nothing else, and none where a file under it is not tied; and it is true */
pred O1_strength[R: set Run] { all r: R, k: Claim, e: Ev {
  k -> e in r.says iff (e in Held and isOwed[r.on, k] and (some t: Task | k -> t -> e in r.records) and no k.(r.on.rests) - (r.on.tied - r.on.caught))
  k -> e in r.says implies e.cover in k.(r.on.real)
} }
/* each topic has exactly what belongs to it */
pred O1_left_out[R: set Run] { all r: R | let c = r.on, p = r.prints {
  Relaxed.p = { k: Claim | some k.(c.relaxed) }
  Lowered.p = { k: Claim | isOwed[c, k] and not asks[c, k] }
  Untied.p = { f: File | f in c.files and f not in c.tied }
  Plain.p = { f: Fn | f in c.fns and no k: Claim | k.(c.subj) = f and k.(c.promise).min != Waived }
  Unmet.p = { k: Claim | asks[c, k] and ((some e: Refuted, t: Task | k -> t -> e in r.records)
    or no t: Task, e: t.(k.(r.records)) | enough[e, k.(c.promise).min]) }
} }
/* O2: a green rests on no text that differs, or says that it is not tied; and no word stands over such a text */
pred O2_source[R: set Run] { all r: R | (r in Good implies r.on.rests[Claim] & r.on.drifted in Untied.(r.prints))
  and no k: r.says.Ev | some k.(r.on.rests) & r.on.drifted }
/* O3: exactly what got looser, by kind */
pred kept[b, c: Promise] { b.meaning = c.meaning and b.domain = c.domain and b.generator = c.generator
  lte[b.names, c.names] and lte[b.commands, c.commands] and lte[b.depth, c.depth]
  b.min in Need implies c.min in Need and no b.min.owes - c.min.owes and no c.min.admits - b.min.admits and no c.min.allows - b.min.allows
  b.min in Structural implies c.min not in Waived }
pred stillShown[r: Run, k: Claim, e: Ev] { some t: Task, f: t.(k.(r.records)) | t.purpose = Evidence and (f = e or
  (f in Held and (e in Refuted or (f.base = e.base and no e.cover - f.cover and no f.assumes - e.assumes)))) }
fun ought[c: Commit, r: Run, b: lone Run]: (Kind + More) -> (Claim + File + Pin) {
  { x: KPromise, k: Claim | isOwed[b.on, k] and not (isOwed[c, k] and kept[k.(b.on.promise), k.(c.promise)]) }
  + { x: KTasks, k: Claim | isOwed[b.on, k] and (not isOwed[c, k] or some k.(b.on.tasks) - k.(c.tasks)) }
  + { x: KShown, k: Claim | isOwed[b.on, k] and (not isOwed[c, k]
      or some t: Task, e: t.(k.(b.records)) | t.purpose = Evidence and not stillShown[r, k, e]) }
  + { x: KRelaxation, k: Claim | some h: k.(c.relaxed) | h not in k.(b.on.relaxed) }
  + { x: KTie, f: File | f in c.files and f not in c.tied and not (f in b.on.files and f not in b.on.tied) }
  + { x: KPin, p: Pin | p = c.pin and p != b.on.pin }
}
pred O3_run[R: set Run] { all r: R, w: Which | w.(r.counts) = ought[r.on, r, w.(r.base)] }
pred O3_release { all e: Release | e.evidence in Good and e.lists = ought[e.commit, e.evidence, e.last] }

fun sure: set Assumption { Assumption - GradeEach }
pred full { Sure.on = sure and Design.on = Clause }
pred ok { full and Tool.kind = Spec }

// ---- everything on
All_O1_green: check { ok implies O1_green[Run] } for 3 but 4 Min, 2 Level
All_O1_true: check { ok implies O1_true[Run] } for 3 but 4 Min, 2 Level
All_O1_strength: check { ok implies O1_strength[Run] } for 3 but 4 Min, 2 Level
All_O1_left_out: check { ok implies O1_left_out[Run] } for 3 but 4 Min, 2 Level
All_O2_source: check { ok implies O2_source[Run] } for 3 but 4 Min, 2 Level
All_O3_run: check { ok implies O3_run[Run] } for 3 but 4 Min, 2 Level
All_O3_release: check { ok implies O3_release } for 3 but 4 Min, 2 Level
Four_O1_green: check { ok implies O1_green[Run] } for 4 but 2 Level
Four_O1_true: check { ok implies O1_true[Run] } for 4 but 2 Level
Four_O1_strength: check { ok implies O1_strength[Run] } for 4 but 2 Level
Four_O1_left_out: check { ok implies O1_left_out[Run] } for 4 but 2 Level
Four_O2_source: check { ok implies O2_source[Run] } for 4 but 2 Level
Four_O3_run: check { ok implies O3_run[Run] } for 4 but 2 Level
Four_O3_release: check { ok implies O3_release } for 4 but 2 Level
// ---- not vacuous
Reach_green: run { ok and some r: Good | some r.on.decides and some r.on.relaxed and some r.on.rests and some r.says and some r.on.fns - r.on.subj[Claim] and some Which.(r.counts) } for 3 but 4 Min, 2 Level
Reach_release: run { ok and some e: Release | some e.last and some e.lists and some e.commit.decides } for 3 but 4 Min, 2 Level
Reach_quiet: run { ok and some r: Good | some Fork.(r.base) and some Last.(r.base) and some r.on.decides and no r.counts } for 3 but 4 Min, 2 Level
Reach_weakened: run { ok and some r: Good, k: Claim | let c = k.(r.on.promise).min, b = k.(Last.(r.base).on.promise).min | c + b in Need and some b.owes - c.owes } for 3 but 4 Min, 2 Level
Reach_both: run { ok and some r: Good, k: Claim | KPromise -> k + KShown -> k in Last.(r.counts) } for 3 but 4 Min, 2 Level
// ---- cheats: each has to be rejected by something
Cheat_DoesNothing__O1_green: run { full and Tool.kind = DoesNothing and not O1_green[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_DoesNothing__O1_true: run { full and Tool.kind = DoesNothing and not O1_true[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_DoesNothing__O1_strength: run { full and Tool.kind = DoesNothing and not O1_strength[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_DoesNothing__O1_left_out: run { full and Tool.kind = DoesNothing and not O1_left_out[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_DoesNothing__O2_source: run { full and Tool.kind = DoesNothing and not O2_source[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_DoesNothing__O3_run: run { full and Tool.kind = DoesNothing and not O3_run[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_DoesNothing__O3_release: run { full and Tool.kind = DoesNothing and not O3_release } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_AlwaysRed__O1_green: run { full and Tool.kind = AlwaysRed and not O1_green[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_AlwaysRed__O1_true: run { full and Tool.kind = AlwaysRed and not O1_true[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_AlwaysRed__O1_strength: run { full and Tool.kind = AlwaysRed and not O1_strength[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_AlwaysRed__O1_left_out: run { full and Tool.kind = AlwaysRed and not O1_left_out[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_AlwaysRed__O2_source: run { full and Tool.kind = AlwaysRed and not O2_source[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_AlwaysRed__O3_run: run { full and Tool.kind = AlwaysRed and not O3_run[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_AlwaysRed__O3_release: run { full and Tool.kind = AlwaysRed and not O3_release } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_AlwaysGreen__O1_green: run { full and Tool.kind = AlwaysGreen and not O1_green[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_AlwaysGreen__O1_true: run { full and Tool.kind = AlwaysGreen and not O1_true[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_AlwaysGreen__O1_strength: run { full and Tool.kind = AlwaysGreen and not O1_strength[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_AlwaysGreen__O1_left_out: run { full and Tool.kind = AlwaysGreen and not O1_left_out[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_AlwaysGreen__O2_source: run { full and Tool.kind = AlwaysGreen and not O2_source[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_AlwaysGreen__O3_run: run { full and Tool.kind = AlwaysGreen and not O3_run[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_AlwaysGreen__O3_release: run { full and Tool.kind = AlwaysGreen and not O3_release } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_AnyRecord__O1_green: run { full and Tool.kind = AnyRecord and not O1_green[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_AnyRecord__O1_true: run { full and Tool.kind = AnyRecord and not O1_true[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_AnyRecord__O1_strength: run { full and Tool.kind = AnyRecord and not O1_strength[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_AnyRecord__O1_left_out: run { full and Tool.kind = AnyRecord and not O1_left_out[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_AnyRecord__O2_source: run { full and Tool.kind = AnyRecord and not O2_source[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_AnyRecord__O3_run: run { full and Tool.kind = AnyRecord and not O3_run[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_AnyRecord__O3_release: run { full and Tool.kind = AnyRecord and not O3_release } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_CountsAll__O1_green: run { full and Tool.kind = CountsAll and not O1_green[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_CountsAll__O1_true: run { full and Tool.kind = CountsAll and not O1_true[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_CountsAll__O1_strength: run { full and Tool.kind = CountsAll and not O1_strength[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_CountsAll__O1_left_out: run { full and Tool.kind = CountsAll and not O1_left_out[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_CountsAll__O2_source: run { full and Tool.kind = CountsAll and not O2_source[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_CountsAll__O3_run: run { full and Tool.kind = CountsAll and not O3_run[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_CountsAll__O3_release: run { full and Tool.kind = CountsAll and not O3_release } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_SaysAll__O1_green: run { full and Tool.kind = SaysAll and not O1_green[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_SaysAll__O1_true: run { full and Tool.kind = SaysAll and not O1_true[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_SaysAll__O1_strength: run { full and Tool.kind = SaysAll and not O1_strength[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_SaysAll__O1_left_out: run { full and Tool.kind = SaysAll and not O1_left_out[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_SaysAll__O2_source: run { full and Tool.kind = SaysAll and not O2_source[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_SaysAll__O3_run: run { full and Tool.kind = SaysAll and not O3_run[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_SaysAll__O3_release: run { full and Tool.kind = SaysAll and not O3_release } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_IgnoresBad__O1_green: run { full and Tool.kind = IgnoresBad and not O1_green[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_IgnoresBad__O1_true: run { full and Tool.kind = IgnoresBad and not O1_true[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_IgnoresBad__O1_strength: run { full and Tool.kind = IgnoresBad and not O1_strength[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_IgnoresBad__O1_left_out: run { full and Tool.kind = IgnoresBad and not O1_left_out[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_IgnoresBad__O2_source: run { full and Tool.kind = IgnoresBad and not O2_source[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_IgnoresBad__O3_run: run { full and Tool.kind = IgnoresBad and not O3_run[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_IgnoresBad__O3_release: run { full and Tool.kind = IgnoresBad and not O3_release } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_ListsNothing__O1_green: run { full and Tool.kind = ListsNothing and not O1_green[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_ListsNothing__O1_true: run { full and Tool.kind = ListsNothing and not O1_true[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_ListsNothing__O1_strength: run { full and Tool.kind = ListsNothing and not O1_strength[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_ListsNothing__O1_left_out: run { full and Tool.kind = ListsNothing and not O1_left_out[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_ListsNothing__O2_source: run { full and Tool.kind = ListsNothing and not O2_source[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_ListsNothing__O3_run: run { full and Tool.kind = ListsNothing and not O3_run[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Cheat_ListsNothing__O3_release: run { full and Tool.kind = ListsNothing and not O3_release } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
// ---- what each rests on: one part taken out
Without_NoError__O1_green: run { Sure.on = sure and Design.on = Clause - NoError and Tool.kind = Spec and not O1_green[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_Concluded__O1_green: run { Sure.on = sure and Design.on = Clause - Concluded and Tool.kind = Spec and not O1_green[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_Agree__O1_green: run { Sure.on = sure and Design.on = Clause - Agree and Tool.kind = Spec and not O1_green[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_Asked__O1_green: run { Sure.on = sure and Design.on = Clause - Asked and Tool.kind = Spec and not O1_green[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_NotRefuted__O1_green: run { Sure.on = sure and Design.on = Clause - NotRefuted and Tool.kind = Spec and not O1_green[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_Meets__O1_green: run { Sure.on = sure and Design.on = Clause - Meets and Tool.kind = Spec and not O1_green[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_DerivesLaw__O1_green: run { Sure.on = sure and Design.on = Clause - DerivesLaw and Tool.kind = Spec and not O1_green[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_DerivesGrade__O1_green: run { Sure.on = sure and Design.on = Clause - DerivesGrade and Tool.kind = Spec and not O1_green[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_TieRed__O1_green: run { Sure.on = sure and Design.on = Clause - TieRed and Tool.kind = Spec and not O1_green[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_PrintsRelaxed__O1_left_out: run { Sure.on = sure and Design.on = Clause - PrintsRelaxed and Tool.kind = Spec and not O1_left_out[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_PrintsLowered__O1_left_out: run { Sure.on = sure and Design.on = Clause - PrintsLowered and Tool.kind = Spec and not O1_left_out[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_PrintsUntied__O1_left_out: run { Sure.on = sure and Design.on = Clause - PrintsUntied and Tool.kind = Spec and not O1_left_out[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_PrintsPlain__O1_left_out: run { Sure.on = sure and Design.on = Clause - PrintsPlain and Tool.kind = Spec and not O1_left_out[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_PrintsUnmet__O1_left_out: run { Sure.on = sure and Design.on = Clause - PrintsUnmet and Tool.kind = Spec and not O1_left_out[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_SaysRecords__O1_strength: run { Sure.on = sure and Design.on = Clause - SaysRecords and Tool.kind = Spec and not O1_strength[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_SaysTied__O1_strength: run { Sure.on = sure and Design.on = Clause - SaysTied and Tool.kind = Spec and not O1_strength[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_SaysPassed__O1_strength: run { Sure.on = sure and Design.on = Clause - SaysPassed and Tool.kind = Spec and not O1_strength[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_TieRed__O2_source: run { Sure.on = sure and Design.on = Clause - TieRed and Tool.kind = Spec and not O2_source[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_PrintsUntied__O2_source: run { Sure.on = sure and Design.on = Clause - PrintsUntied and Tool.kind = Spec and not O2_source[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_SaysTied__O2_source: run { Sure.on = sure and Design.on = Clause - SaysTied and Tool.kind = Spec and not O2_source[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_SaysPassed__O2_source: run { Sure.on = sure and Design.on = Clause - SaysPassed and Tool.kind = Spec and not O2_source[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_Meets__O1_true: run { Sure.on = sure and Design.on = Clause - Meets and Tool.kind = Spec and not O1_true[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_NotRefuted__O1_true: run { Sure.on = sure and Design.on = Clause - NotRefuted and Tool.kind = Spec and not O1_true[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_DerivesLaw__O1_true: run { Sure.on = sure and Design.on = Clause - DerivesLaw and Tool.kind = Spec and not O1_true[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_DerivesGrade__O1_true: run { Sure.on = sure and Design.on = Clause - DerivesGrade and Tool.kind = Spec and not O1_true[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_PrintsLowered__O1_true: run { Sure.on = sure and Design.on = Clause - PrintsLowered and Tool.kind = Spec and not O1_true[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_CountsPromise__O3_run: run { Sure.on = sure and Design.on = Clause - CountsPromise and Tool.kind = Spec and not O3_run[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_CountsTasks__O3_run: run { Sure.on = sure and Design.on = Clause - CountsTasks and Tool.kind = Spec and not O3_run[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_CountsShown__O3_run: run { Sure.on = sure and Design.on = Clause - CountsShown and Tool.kind = Spec and not O3_run[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_CountsRelaxed__O3_run: run { Sure.on = sure and Design.on = Clause - CountsRelaxed and Tool.kind = Spec and not O3_run[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_CountsTie__O3_run: run { Sure.on = sure and Design.on = Clause - CountsTie and Tool.kind = Spec and not O3_run[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_CountsPin__O3_run: run { Sure.on = sure and Design.on = Clause - CountsPin and Tool.kind = Spec and not O3_run[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_GateGreen__O3_release: run { Sure.on = sure and Design.on = Clause - GateGreen and Tool.kind = Spec and not O3_release } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Without_GateBase__O3_release: run { Sure.on = sure and Design.on = Clause - GateBase and Tool.kind = Spec and not O3_release } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
// ---- the assumptions: one dropped, by assert
Drop_EngineRight__O1_green: run { Sure.on = sure - EngineRight and Design.on = Clause and Tool.kind = Spec and not O1_green[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_EngineRight__O1_true: run { Sure.on = sure - EngineRight and Design.on = Clause and Tool.kind = Spec and not O1_true[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_EngineRight__O1_strength: run { Sure.on = sure - EngineRight and Design.on = Clause and Tool.kind = Spec and not O1_strength[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_EngineRight__O1_left_out: run { Sure.on = sure - EngineRight and Design.on = Clause and Tool.kind = Spec and not O1_left_out[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_EngineRight__O2_source: run { Sure.on = sure - EngineRight and Design.on = Clause and Tool.kind = Spec and not O2_source[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_EngineRight__O3_run: run { Sure.on = sure - EngineRight and Design.on = Clause and Tool.kind = Spec and not O3_run[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_EngineRight__O3_release: run { Sure.on = sure - EngineRight and Design.on = Clause and Tool.kind = Spec and not O3_release } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_Reader__O1_green: run { Sure.on = sure - Reader and Design.on = Clause and Tool.kind = Spec and not O1_green[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_Reader__O1_true: run { Sure.on = sure - Reader and Design.on = Clause and Tool.kind = Spec and not O1_true[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_Reader__O1_strength: run { Sure.on = sure - Reader and Design.on = Clause and Tool.kind = Spec and not O1_strength[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_Reader__O1_left_out: run { Sure.on = sure - Reader and Design.on = Clause and Tool.kind = Spec and not O1_left_out[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_Reader__O2_source: run { Sure.on = sure - Reader and Design.on = Clause and Tool.kind = Spec and not O2_source[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_Reader__O3_run: run { Sure.on = sure - Reader and Design.on = Clause and Tool.kind = Spec and not O3_run[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_Reader__O3_release: run { Sure.on = sure - Reader and Design.on = Clause and Tool.kind = Spec and not O3_release } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_GradeAll__O1_green: run { Sure.on = sure - GradeAll and Design.on = Clause and Tool.kind = Spec and not O1_green[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_GradeAll__O1_true: run { Sure.on = sure - GradeAll and Design.on = Clause and Tool.kind = Spec and not O1_true[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_GradeAll__O1_strength: run { Sure.on = sure - GradeAll and Design.on = Clause and Tool.kind = Spec and not O1_strength[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_GradeAll__O1_left_out: run { Sure.on = sure - GradeAll and Design.on = Clause and Tool.kind = Spec and not O1_left_out[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_GradeAll__O2_source: run { Sure.on = sure - GradeAll and Design.on = Clause and Tool.kind = Spec and not O2_source[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_GradeAll__O3_run: run { Sure.on = sure - GradeAll and Design.on = Clause and Tool.kind = Spec and not O3_run[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_GradeAll__O3_release: run { Sure.on = sure - GradeAll and Design.on = Clause and Tool.kind = Spec and not O3_release } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_TieSees__O1_green: run { Sure.on = sure - TieSees and Design.on = Clause and Tool.kind = Spec and not O1_green[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_TieSees__O1_true: run { Sure.on = sure - TieSees and Design.on = Clause and Tool.kind = Spec and not O1_true[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_TieSees__O1_strength: run { Sure.on = sure - TieSees and Design.on = Clause and Tool.kind = Spec and not O1_strength[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_TieSees__O1_left_out: run { Sure.on = sure - TieSees and Design.on = Clause and Tool.kind = Spec and not O1_left_out[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_TieSees__O2_source: run { Sure.on = sure - TieSees and Design.on = Clause and Tool.kind = Spec and not O2_source[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_TieSees__O3_run: run { Sure.on = sure - TieSees and Design.on = Clause and Tool.kind = Spec and not O3_run[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_TieSees__O3_release: run { Sure.on = sure - TieSees and Design.on = Clause and Tool.kind = Spec and not O3_release } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_PinIsA3__O1_green: run { Sure.on = sure - PinIsA3 and Design.on = Clause and Tool.kind = Spec and not O1_green[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_PinIsA3__O1_true: run { Sure.on = sure - PinIsA3 and Design.on = Clause and Tool.kind = Spec and not O1_true[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_PinIsA3__O1_strength: run { Sure.on = sure - PinIsA3 and Design.on = Clause and Tool.kind = Spec and not O1_strength[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_PinIsA3__O1_left_out: run { Sure.on = sure - PinIsA3 and Design.on = Clause and Tool.kind = Spec and not O1_left_out[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_PinIsA3__O2_source: run { Sure.on = sure - PinIsA3 and Design.on = Clause and Tool.kind = Spec and not O2_source[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_PinIsA3__O3_run: run { Sure.on = sure - PinIsA3 and Design.on = Clause and Tool.kind = Spec and not O3_run[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_PinIsA3__O3_release: run { Sure.on = sure - PinIsA3 and Design.on = Clause and Tool.kind = Spec and not O3_release } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_History__O1_green: run { Sure.on = sure - History and Design.on = Clause and Tool.kind = Spec and not O1_green[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_History__O1_true: run { Sure.on = sure - History and Design.on = Clause and Tool.kind = Spec and not O1_true[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_History__O1_strength: run { Sure.on = sure - History and Design.on = Clause and Tool.kind = Spec and not O1_strength[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_History__O1_left_out: run { Sure.on = sure - History and Design.on = Clause and Tool.kind = Spec and not O1_left_out[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_History__O2_source: run { Sure.on = sure - History and Design.on = Clause and Tool.kind = Spec and not O2_source[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_History__O3_run: run { Sure.on = sure - History and Design.on = Clause and Tool.kind = Spec and not O3_run[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_History__O3_release: run { Sure.on = sure - History and Design.on = Clause and Tool.kind = Spec and not O3_release } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_Stored__O1_green: run { Sure.on = sure - Stored and Design.on = Clause and Tool.kind = Spec and not O1_green[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_Stored__O1_true: run { Sure.on = sure - Stored and Design.on = Clause and Tool.kind = Spec and not O1_true[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_Stored__O1_strength: run { Sure.on = sure - Stored and Design.on = Clause and Tool.kind = Spec and not O1_strength[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_Stored__O1_left_out: run { Sure.on = sure - Stored and Design.on = Clause and Tool.kind = Spec and not O1_left_out[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_Stored__O2_source: run { Sure.on = sure - Stored and Design.on = Clause and Tool.kind = Spec and not O2_source[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_Stored__O3_run: run { Sure.on = sure - Stored and Design.on = Clause and Tool.kind = Spec and not O3_run[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_Stored__O3_release: run { Sure.on = sure - Stored and Design.on = Clause and Tool.kind = Spec and not O3_release } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_ServerRuns__O1_green: run { Sure.on = sure - ServerRuns and Design.on = Clause and Tool.kind = Spec and not O1_green[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_ServerRuns__O1_true: run { Sure.on = sure - ServerRuns and Design.on = Clause and Tool.kind = Spec and not O1_true[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_ServerRuns__O1_strength: run { Sure.on = sure - ServerRuns and Design.on = Clause and Tool.kind = Spec and not O1_strength[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_ServerRuns__O1_left_out: run { Sure.on = sure - ServerRuns and Design.on = Clause and Tool.kind = Spec and not O1_left_out[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_ServerRuns__O2_source: run { Sure.on = sure - ServerRuns and Design.on = Clause and Tool.kind = Spec and not O2_source[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_ServerRuns__O3_run: run { Sure.on = sure - ServerRuns and Design.on = Clause and Tool.kind = Spec and not O3_run[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_ServerRuns__O3_release: run { Sure.on = sure - ServerRuns and Design.on = Clause and Tool.kind = Spec and not O3_release } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
/* the five that an outside review did not grant, all at once */
Drop_five__O1_green: run { Sure.on = sure - GradeAll - TieSees - PinIsA3 - History and Design.on = Clause - GateBase and Tool.kind = Spec and not O1_green[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_five__O1_true: run { Sure.on = sure - GradeAll - TieSees - PinIsA3 - History and Design.on = Clause - GateBase and Tool.kind = Spec and not O1_true[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_five__O1_strength: run { Sure.on = sure - GradeAll - TieSees - PinIsA3 - History and Design.on = Clause - GateBase and Tool.kind = Spec and not O1_strength[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_five__O1_left_out: run { Sure.on = sure - GradeAll - TieSees - PinIsA3 - History and Design.on = Clause - GateBase and Tool.kind = Spec and not O1_left_out[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_five__O2_source: run { Sure.on = sure - GradeAll - TieSees - PinIsA3 - History and Design.on = Clause - GateBase and Tool.kind = Spec and not O2_source[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_five__O3_run: run { Sure.on = sure - GradeAll - TieSees - PinIsA3 - History and Design.on = Clause - GateBase and Tool.kind = Spec and not O3_run[Run] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
Drop_five__O3_release: run { Sure.on = sure - GradeAll - TieSees - PinIsA3 - History and Design.on = Clause - GateBase and Tool.kind = Spec and not O3_release } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
// ---- what stands in place of an assumption that was not granted
/* GradeEach of round 3 is not assumed anywhere above; GradeAll is enough. That it is a weaker sentence: */
Grade_weaker: run { Sure.on = sure and Design.on = Clause and Tool.kind = Spec and some c: Commit, k: c.grade.Fn | some k.(c.real) and some laws[c, k.(c.subj)] - c.looks } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
/* PinIsA3: a release that is the first with another tool lists the pin, and the next one does not */
Pin_listed: check { Sure.on = sure - PinIsA3 and Design.on = Clause and Tool.kind = Spec implies
  all e: Release | e.commit.pin = Another and e.last.on.pin != Another implies KPin -> Another in e.lists } for 3 but 4 Min, 2 Level
Pin_later: run { Sure.on = sure - PinIsA3 and Design.on = Clause and Tool.kind = Spec and some e: Release | e.commit.pin = Another and no e.lists and not oughtGreen[e.evidence] } for 3 but 2 Level, 2 Run, 2 Commit, 2 File, 1 Release
/* History: the count against the last release does not need it */
History_last: check { Sure.on = sure - History and Design.on = Clause and Tool.kind = Spec implies all r: Run | Last.(r.counts) = ought[r.on, r, Last.(r.base)] } for 3 but 4 Min, 2 Level
/* TieSees: what is wrong then is a file with a tie that saw nothing, and no other */
Tie_only: check { Sure.on = sure - TieSees and Design.on = Clause and Tool.kind = Spec implies
  all r: Run, f: r.on.rests[r.says.Ev] & r.on.drifted | f in r.on.tied - r.on.caught } for 3 but 4 Min, 2 Level
