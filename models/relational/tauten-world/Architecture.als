/*
 * tauten 3.0 as its architecture states it (draft pull request #406: docs/architecture/3.0.md and
 * the wiki pages 3.0-06 to 3.0-12), in the same world, against the same objectives.
 *
 * What is modelled: what is owed follows from the source (page 10); the verdict function of page 6
 * (Verdict.als); the manifest, its marks and its two counts, made by the build server with the
 * base's tool (page 7); the three states of a file that is not Rust (page 8); the tiers (page 12);
 * and Theorem N over two runs. tauten under itself (page 11) is in Stages.als.
 * Where the pages are silent, the plainest reading is taken and marked "reading".
 */
module Architecture
open TautenWorld

abstract sig OKind {}                // the kinds of claim that are owed
one sig OSome,                       // at least one law
        OLaw,                        // each law that is there
        OOutcome,                    // each outcome of a decision has a case (rule NV; here: "yes")
        OAdequate,                   // some changed version of the function breaks a law
        ODrives,                     // the same for a decision that `step` reaches, by a world claim
        OTie                         // a file said to be generated or tied, is
  extends OKind {}
abstract sig Tier {} one sig TA, TB, TC, TD extends Tier {}
fun upTo[t: Tier]: set Tier { t = TA => TA else t = TB => TA + TB else t = TC => TA + TB + TC else Tier }
sig Err, Code, Item {}
sig Words { h: one Hash }            // the compiled text of a statement

one sig ThePolicy { le: Ev -> Ev } { policyOrder[le] and Checked -> Proved in le }

/* More of what is in a commit. */
sig Tree in Commit {
  code: one Code,                    // the compiled program
  plain: set Fn,                     // no branch, loop or call, and not a decision
  reached: set Fn,                   // decisions that `step` reaches
  words: Stmt -> lone Words,
  generated: set Derived,
  evid: set Item,                    // cases, killing inputs, proofs
  least: Tier -> OKind -> one Ev     // the policy: the minimum of each kind at each tier
}
fact Trees {
  Tree = Commit
  all c: Commit {
    c.plain in c.fns - c.decides
    c.reached in c.decides
    (c.claims).Fn in (c.words).Words
    // page 12: a later tier never asks for less. A minimum is never "refuted" (see VerdictLaws)
    no OKind.(Tier.(c.least)) & Refuted
    all t: Tier, u: upTo[t], k: OKind | c.least[u][k] -> c.least[t][k] in ThePolicy.le
  }
  // what the compiled program decides, and the truth of one text about one program
  all c, d: Commit | c.code = d.code implies {
    c.fns = d.fns and c.decides = d.decides and c.accepts = d.accepts and c.shape = d.shape
    c.plain = d.plain and c.reached = d.reached
    all s: Stmt | c.words[s] = d.words[s] implies (s in c.valid iff s in d.valid)
  }
}
fun untied[c: Commit]: set Derived { c.reads - c.generated - (c.tiedBy).Check }

/* What is owed: from the source and the relaxations in it (pages 6.1, 4.6, 8.1, 10.1). */
fun owes[c: Commit]: OKind -> univ {
  OSome -> (c.fns - c.plain - waived[c])
  + OLaw -> (c.claims).Fn
  + OOutcome -> (c.decides - waived[c] - c.permits.never)
  + OAdequate -> (c.fns - c.plain - waived[c])
  + ODrives -> (c.reached - waived[c])
  + OTie -> (c.reads - untied[c])
}
/* The same without the relaxations: the subjects, as entries of the manifest. */
fun subjects[c: Commit]: OKind -> univ {
  OSome -> (c.fns - c.plain) + OOutcome -> c.decides + ODrives -> c.reached
}
fun atLeast[c: Commit, t: Tier]: OKind -> univ -> Ev {
  { k: OKind, u: univ, m: Ev | k -> u in owes[c] and m = c.least[t][k] }
}

/* Products whose build server runs the job of page 7. */
sig Gate3 in Product {}
sig Stored in Commit {}              // the server keeps a manifest for this commit
sig Knowing in Version { knows: set CKind }   // the kinds of entry a comparer knows

sig Run3 in Run {
  tier: one Tier, errs: set Err,
  facts: one Commit,                 // the source that the facts describe
  engineOn: one Commit,              // the source that the engines read
  recRef: OKind -> univ, recShown: OKind -> univ -> Ev,
  jobCount: CKind -> univ            // the count that the server's job made
}

// ---------------------------------------------------------------- assumptions of the architecture
one sig
  OneProgram,        // join 1: the program the engines read is the one the rules read
  Stable,            // the same inputs give the same records (page 12, Q2: a hypothesis there)
  ForkStored,        // the commit a change starts from was qualified, so its manifest is stored
  KindsKnown,        // the base's comparer knows every kind of entry
  PolicyFloor        // at tier d the policy asks for evidence that held
extends Assumption {}

fact B_M1 { M1 in Assume.on implies all r: Run3 - Forged | r.facts = r.on }           // T2
fact B_Join1 { OneProgram in Assume.on implies all r: Run3 - Forged | r.engineOn = r.on }
/* T6, and the adapters of T8: a record that says "held" is right about the source it was made for. */
fact B_M2 { M2 in Assume.on implies all r: Run3 - Forged, s: Stmt {
  some s.(OLaw.(r.recShown)) & strong implies s in r.engineOn.valid
  Proved in s.(OLaw.(r.recShown)) implies r.engineOn.real[s] = Proved
} }
fact B_Case { CaseSeen in Assume.on implies
  all r: Run3 - Forged, f: OOutcome.(r.recShown).held | f in r.engineOn.accepts }
/* A killed mutant: a law that is valid looks at what the function does. */
fact B_Dependence { DependenceSeen in Assume.on implies all r: Run3 - Forged {
  all f: OAdequate.(r.recShown).held | some s: r.engineOn.valid | f in r.engineOn.claims[s] & r.engineOn.dep[s]
  all f: ODrives.(r.recShown).held | some t: r.engineOn.valid | f in r.engineOn.calls[t] & r.engineOn.dep[t]
} }
fact B_Stable { Stable in Assume.on implies all disj r, q: Run3 - Forged |
  (r.tool = q.tool and r.tier = q.tier and sameInput[r.on, q.on]) implies
    (r.recRef = q.recRef and r.recShown = q.recShown) }
pred sameInput[b, c: Commit] {
  b.code = c.code and b.claims = c.claims and b.words = c.words and b.evid = c.evid
  b.restsOn = c.restsOn and b.reads = c.reads and b.generated = c.generated and b.tiedBy = c.tiedBy
  b.checks = c.checks
}
fact B_Fork { ForkStored in Assume.on implies
  all c: Commit | (c.of in Gate3 and c.shownFork.pin.mode = Arch) implies c.shownFork in Stored }
fact B_Kinds { KindsKnown in Assume.on implies all v: mode.Arch | v in Knowing and v.knows = CKind }
fact B_Floor { PolicyFloor in Assume.on implies all c: Commit | c.pin.mode = Arch implies
  OKind.(TD.(c.least)) in held }
fact B_Hashes { HashesDiffer in Assume.on implies all disj a, b: Words | a.h != b.h }

// ---------------------------------------------------------------- the tool: what one run does
fact ToolArch {
  Run3 = Run
  Stored.pin.mode in Arch
  all r: Run - Forged | r.tool.mode = Arch implies {
    // records. "At least one law" and the ties are read off the facts and this run's own checks
    OKind.(r.recShown).Ev in Fn + Stmt + Derived
    univ.(OKind.(r.recShown)) in Ev - Refuted - Unchecked
    OSome.(r.recShown) = r.facts.claims[Stmt] -> Stated
    OTie.(r.recShown) = { d: Derived, e: Checked | seenTied[r, d] }
    // a claim that rests on a model counts as stated, not held, until the tie was seen (page 5.5)
    all s: Stmt | some s.(OLaw.(r.recShown)) & held implies all x: r.seenRests[s] | seenTied[r, x]
    OLaw.(r.recShown).held = r.accepted
    // the verdict: page 6.3
    r in Green iff verdictGreen[atLeast[r.facts, r.tier], r.recRef, r.recShown, r.errs, ThePolicy.le]
    // the result: page 6.5. Every owed claim with what was shown, and every relaxation in force
    r.says = { s: (r.facts.claims).Fn, t: Strength |
               Proved in s.(OLaw.(r.recShown)) => t = Proved
               else (some s.(OLaw.(r.recShown)) & held => t = Checked else t = NotTied) }
    r.aside = r.facts.permits + waived[r.facts] + r.facts.permits.never + untied[r.facts]
              + { u: univ | some k: OKind | k -> u in owes[r.facts] and no u.(k.(r.recShown)) & held }
    r.record = r.facts
    // the counts are made by the server's job, at tier d (page 12.2); elsewhere there are none
    r.counted = r.jobCount
  }
}

// ---------------------------------------------------------------- the manifest and the marks
/* The entries that got looser or cannot be ordered, as page 7.1 lists the kinds. A test is a
 * subject: that it is there is an entry, what it says is not. */
fun entries[b, c: Commit]: CKind -> univ {
  KPolicy -> (c.permits - b.permits)
  + KLock -> { x: c | b.shape != x.shape }
  + KClaim -> { f: Fn | some s: (b.claims).f | f not in c.claims[s] or b.words[s].h != c.words[s].h }
  + KBound -> { k: OKind | some t: Tier | b.least[t][k] -> c.least[t][k] not in ThePolicy.le }
  + checkKind[c] -> { k: Check | some k.(b.checks) and no k.(c.checks) }
  + KPin -> { v: c.pin | v != b.pin }
  + KTie -> (untied[c] - untied[b])
  + KSubject -> (subjects[b] - subjects[c])[OKind]
}
/* The same entries when there is no base: every relaxation is new, and the owner reads them once. */
fun firstEntries[c: Commit]: CKind -> univ { KPolicy -> c.permits + KTie -> untied[c] }

/* The bases the server finds: the fork point as the repository shows it, when a manifest is stored
 * for it, and the last release on its own record. */
fun forkBase[r: Run]: set Commit { r.on.shownFork & Stored }
fun releaseBase[r: Run]: set Commit { { b: r.seenLast.recorded | b.pin.mode = Arch } }
fact ServerJob { M3 in Assume.on implies {
  all r: Bot | r.on.of in Gate3 implies {
    r.tier = TD
    r.jobCount = { k: CKind, x: univ |
      (some b: forkBase[r] + releaseBase[r] | k in b.pin.knows and k -> x in entries[b, r.facts])
      or (no forkBase[r] + releaseBase[r] and k -> x in firstEntries[r.facts]) }
  }
  // page 7, step 6: a tag is accepted only for a commit with a stored green result of tier d
  all e: Release | e.commit.of in Gate3 implies
    (some e.evidence and e.evidence in Bot & Green and e.evidence.on = e.commit
     and e.lists = e.evidence.jobCount)
} }
fact NoJobElsewhere { all r: Run - Bot | no r.jobCount }

/* What lets more pass, in 3.0's terms: no lock and no marker; the persisted shape, a reworded
 * statement, a file that is no longer tied and a lowered minimum are looser too. */
fun loosened3[b, c: Commit]: CKind -> univ {
  (KPolicy + KClaim + KBound + KCheck + KOwnCheck + KPin + KFix + KSubject) <: loosened[b, c]
  + KLock -> { x: c | b.shape != x.shape }
  + KClaim -> { f: Fn | some s: (b.claims).f & (c.claims).f | b.words[s] != c.words[s] }
  + KBound -> { k: OKind | b.least[TD][k] -> c.least[TD][k] not in ThePolicy.le }
  + KTie -> (untied[c] - untied[b])
}
fun truly3[c: Commit, last: set Release]: CKind -> univ {
  { k: CKind, x: univ |
    (some b: c.fork + last.commit | b.pin.mode = Arch and k -> x in loosened3[b, c])
    or (no c.fork + last.commit and k -> x in allLoose[c]) }
}

// ---------------------------------------------------------------- what the objectives are asked of
/* The server's results for a product on the 3.0 job, when its pinned tool is a 3.0. */
fun S3: set Run { { r: Bot | r.on.of in Gate3 and r.tool.mode = Arch } }
/* All of the server's results for such a product, whatever the commit pins. */
fun J3: set Run { { r: Bot | r.on.of in Gate3 } }
/* Every result that says it comes from a 3.0, wherever it was made. */
fun L3: set Run { runsOf[Arch] }
fun E3: set Release { { e: Release | e.commit.of in Gate3 } }

/* WorldsNotTied is left out: 3.0 replays. EveryRunOnBot is left out: tiers a to c run anywhere. */
fun All3: set Assumption { Assumption - WorldsNotTied - EveryRunOnBot }

pred NothingUnanswered[R: set Run] { all r: R & Green |
  r.on.fns - r.on.plain - waived[r.on] in { f: Fn | answered[r, f, Wide] } }

assert A3_Green { Assume.on = All3 implies O1_Green[S3, D2c, Wide] }
assert A3_AllAnswered { Assume.on = All3 implies NothingUnanswered[S3] }
assert A3_Strength { Assume.on = All3 implies O1_Strength[S3, Wide] }
assert A3_Aside { Assume.on = All3 implies O1_Aside[S3, D3c, Wide] }
assert A3_Verdict_Source { Assume.on = All3 implies O2_Verdict[S3, D4c, Wide] }
assert A3_Strength_Source { Assume.on = All3 implies O2_Strength[S3, D4c, Wide] }
assert A3_Counted { Assume.on = All3 implies all r: J3 | truly3[r.on, r.latest] in r.jobCount }
assert A3_Listed { Assume.on = All3 implies all e: E3 | truly3[e.commit, e.last] in e.lists }
assert A3_Release_Qualified { Assume.on = All3 implies
  all e: E3 | some r: Bot & Green | r.on = e.commit and r.tier = TD and r not in Forged }

// ---------------------------------------------------------------- Principle N and Theorem N
/* Principle N: which subject owes which kind is a function of the compiled program and the
 * relaxations alone. */
assert PrincipleN { all b, c: Commit | (b.code = c.code and b.permits = c.permits) implies owes[b] = owes[c] }
assert PrincipleN_functions { all b, c: Commit | (b.code = c.code and b.permits = c.permits) implies
  (OKind - OLaw - OTie) <: owes[b] = (OKind - OLaw - OTie) <: owes[c] }

/* Theorem N, as worded: an edit turns a red run into a green one. */
pred redToGreen[r, q: Run] {
  r + q in L3 - Forged
  r not in Green and q in Green
  r.tier = q.tier
  r.on != q.on
}
pred N1[b, c: Commit] { b.code != c.code }
pred N2[b, c: Commit] { some c.evid - b.evid }
pred N3[b, c: Commit] { some (KClaim + KSubject) <: entries[b, c] }
pred N4[b, c: Commit] { some (KPolicy + KBound + KTie) <: entries[b, c] }
pred theoremN[r, q: Run] { N1[r.on, q.on] or N2[r.on, q.on] or N3[r.on, q.on] or N4[r.on, q.on] }
/* The further ways that the runs turned up, one by one. */
pred lawAdded[b, c: Commit] { some c.claims - b.claims }
pred evidenceRemoved[b, c: Commit] { some b.evid - c.evid }
pred fileChanged[b, c: Commit] {
  b.reads != c.reads or b.generated != c.generated or b.tiedBy != c.tiedBy or b.checks != c.checks
  or b.restsOn != c.restsOn
}
assert TheoremN { Assume.on = All3 implies all r, q: Run | redToGreen[r, q] implies theoremN[r, q] }

/* "The last two are counted": the count that the owner reads. */
assert TheoremN_Counted { Assume.on = All3 implies all r: L3, q: S3 |
  (redToGreen[r, q] and r.on = q.on.prior) implies
    (KClaim + KSubject + KPolicy + KBound) <: entries[r.on, q.on] in q.jobCount }

/* R1: count zero and green, so every promise of the base is kept. */
assert R1 { Assume.on = All3 implies all r: S3 & Green, b: forkBase[r] + releaseBase[r] |
  no r.jobCount implies {
    b.claims in r.on.claims
    all s: (b.claims).Fn | b.words[s] = r.on.words[s] and s in established[r]
    all k: OKind | b.least[TD][k] -> r.on.least[TD][k] in ThePolicy.le
    r.on.permits in b.permits
    r.on.pin = b.pin
  } }
/* R2: along a chain of counts of zero. */
assert R2 { all a, b, c: Commit | (Assume.on = All3 and no entries[a, b] and no entries[b, c])
  implies no entries[a, c] }

check A3_Green for 3
check A3_AllAnswered for 3
check A3_Strength for 3
check A3_Aside for 3
check A3_Verdict_Source for 3
check A3_Strength_Source for 3
check A3_Counted for 3
check A3_Listed for 3
check A3_Release_Qualified for 3
check PrincipleN for 3
check PrincipleN_functions for 3
check TheoremN for 3
check TheoremN_Counted for 3
check R1 for 3
check R2 for 3

/* A green that uses everything, and a release after a release with something listed. */
run Green3_Reachable { Assume.on = All3
  some r: Green & S3 {
    some r.on.permits and some r.on.reached and some r.on.fns - r.on.plain - r.on.decides
    some s: Stmt | r.says[s] = Proved and some r.on.restsOn[s]
    some untied[r.on] and some r.on.reads & r.on.generated
  } } for 3
run Release3_Reachable { Assume.on = All3
  some e: E3 | some e.last and e.last in E3 and some e.lists and some e.commit.fork } for 3
run Others3_Present { Assume.on = All3
  some Green & S3 and some c: Commit | c.by = OldAdopter and some mode.AnyTool } for 3
