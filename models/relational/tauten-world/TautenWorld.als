/*
 * The world of tauten, from section 1 of docs/world-charter.md (draft, unsigned), and the proposed
 * objectives O1 to O4 as predicates over it, with one parameter for each decision row D2 to D7.
 * Second version, after an independent critique; what changed is in docs/checks/world-model-O1-O4/.
 *
 * A trial of proposed objectives. Nothing here is accepted, and a check without a counterexample
 * says only "none found at this scope, under the assumptions it names".
 *
 * How it is built:
 *   - a Commit holds what is in a repository. Some fields are truth that no tool can read directly
 *     (`agrees`, `dep`, `valid`, `real`, `accepts`, `meant`, `restsOn`, `calls`, `failsOnPart`,
 *     `prior`, `fork`, `fixes`), and so are `Run.latest` and `Release.last`.
 *   - a Run sees only observations (`seen...`, `accepted`, `yes`, `same`, ...) and prints a result.
 *   - the objectives speak about the truth; the tools are written over observations only. What joins
 *     the two are the assumptions, and each can be switched off (`Assume.on`).
 *   - which tool ran is the `mode` of the version that the commit pins. Versions of every mode exist
 *     side by side: the objectives are stated for the runs of one mode, and never by removing others.
 */
module TautenWorld
open Verdict

// ---------------------------------------------------------------- options of the decision rows
abstract sig D2 {} one sig D2a, D2b, D2c extends D2 {}
abstract sig D3 {} one sig D3a, D3b, D3c extends D3 {}
abstract sig D4 {} one sig D4a, D4b, D4c extends D4 {}
abstract sig D5 {} one sig D5a, D5b, D5c extends D5 {}
abstract sig D6 {} one sig D6a, D6b, D6c extends D6 {}

/* Two readings of words the charter leaves open. Narrow: a statement is "established" when a prover
 * or check accepted it in this run; it is "about" the functions its claim names; a list agrees when
 * the names in it exist; only marked or listed functions count as known. Wide: also what the
 * theorem really depends on, what it rests on, and every function in the source. */
abstract sig Reading {} one sig Narrow, Wide extends Reading {}

/* For D6: only the kinds the option names, or also the kinds O3's own sentence lists. */
abstract sig KindList {} one sig OptionOnly, WithStatement extends KindList {}

/* The options the charter's tool was built for. One set for all its versions. */
one sig Built {
  d2: one D2, d3: one D3, d4: one D4, d5: one D5, d6: one D6,
  rd: one Reading, kl: one KindList
}

// ---------------------------------------------------------------- assumptions
/* M1 to M3 are the charter's. No other is in the charter. In the architecture's list (its wiki page
 * 9) M1 is T2, M2 is T6, and M3 is T12. */
abstract sig Assumption {}
one sig M1, M2, M3 extends Assumption {}
one sig
  DependenceSeen,     // what is reported as depending on a function does depend on it
  RestsSeen,          // everything a statement rests on, and a verdict reads, is reported
  CaseSeen,           // a case that was run and answered yes: the function does say yes
  PartSeen,           // a tie that was reported as failing on a parted copy does fail on one
  TieCatches,         // a tie that passes, and can fail, would have failed on the drift there is
  PrintedByTool,      // the result that is read was printed by the tool
  EveryRunOnBot,      // every result that is read comes from the build server
  ReleaseOnBot,       // every release rests on a run of the build server
  StoreKept,          // the server knows every earlier release of the product, and its commit
  NoReleaseBetween,   // no release came between the run and the release that rests on it
  HistoryKept,        // the repository shows the history as it was
  HashesDiffer,       // different statements have different hashes (T11)
  WorldsNotTied       // no way to tie a world description is found (#357); a premise, not a hope
extends Assumption {}
one sig Assume { on: set Assumption }

// ---------------------------------------------------------------- the product source and policy
abstract sig Product {}
one sig TautenItself extends Product {}
sig Adopter extends Product {}
/* Products whose build server runs the job of the 3.0 architecture (Architecture.als). */
sig Gate3 in Product {}

sig Fn {}
sig Hash {}
sig Stmt { hash: one Hash }
sig Bad {}
sig Shape {}
sig Check {}
sig Text { kills: set Bad }          // what a check kills follows from its text
/* One raised budget, exemption or other relaxation, written in the source. */
sig Permit {
  waives: set Fn,                    // nothing is asked for these
  never: set Fn                      // stated: this decision has no yes (architecture only)
}

abstract sig DKind {} one sig Translation, HandList, WorldText extends DKind {}
sig Derived { kind: one DKind }

abstract sig Actor {} one sig CheapGreen, SecondAgent, OldAdopter, Owner extends Actor {}

sig Commit {
  of: one Product, by: one Actor,
  // history: as it happened, and as the repository shows it
  prior: lone Commit, fork: lone Commit,
  shownPrior: lone Commit, shownFork: lone Commit,
  // the Rust
  fns: set Fn,
  decides: set Fn,                   // the type of the result has a refusing value
  meant: set Fn,                     // somebody means it as a decision; written nowhere
  accepts: set Fn,                   // says yes to some input
  shape: one Shape,                  // the persisted shape: what the lock should hold
  fixes: set Bad,                    // faults that were met once and are handled
  // the statements
  claims: Stmt -> Fn,                // what the list says the statement is about
  way: Stmt -> lone Strength,        // how strongly the commit says it was shown
  real: Stmt -> lone Strength,       // how strongly its proof or bound shows it
  valid: set Stmt, dep: Stmt -> Fn, restsOn: Stmt -> Derived,
  calls: Stmt -> Fn,                 // functions the steps of a closed model's theorem use
  // written by hand, or kept
  marked: set Fn, lock: one Shape, permits: set Permit,
  reads: set Derived, agrees: set Derived,
  tiedBy: Derived -> Check, failsOnPart: set Check,
  checks: Check -> lone Text,
  pin: one Version,
  scriptSays: Stmt -> lone Strength, asideFile: set Permit + Stmt + Fn + Derived
}
sig ScriptOk in Commit {}            // the proof script exits 0
fun TautenCommit: set Commit { of.TautenItself }

abstract sig Mode {} one sig Inventoried, Proposed, Arch, AnyTool extends Mode {}
/* A tauten that was built from a commit handles the faults that commit handles. */
sig Version { mode: one Mode, rules: set Bad, src: lone Commit }

abstract sig CKind {}
one sig KPolicy, KLock, KMarker, KClaim, KBound, KCheck, KOwnCheck, KPin, KFix, KTie, KSubject
  extends CKind {}

/* The kinds of claim that are owed in 3.0; used by Architecture.als only. */
abstract sig OKind {}
one sig OReturns,                    // the function stays inside its budget and returns
        OSome,                       // at least one law
        OLaw,                        // each law that is there
        OOutcome,                    // each outcome of a decision has a case (rule NV; here: "yes")
        OAdequate,                   // some changed version of the function breaks a law
        ODrives,                     // the same for a decision that `step` reaches, by a world claim
        OTie                         // a file said to be generated or tied, is
  extends OKind {}

sig Run {
  on: one Commit, named: one Commit, tool: one Version,
  latest: lone Release,              // the product's last release when the run began
  // observations
  seenFns: set Fn, seenDecides: set Fn, seenShape: one Shape, seenOn: lone Commit,
  ran: set Stmt, accepted: set Stmt, seenWay: Commit -> Stmt -> lone Strength,
  seenDep: Stmt -> Fn, seenRests: Stmt -> Derived, seenReads: set Derived, yes: set Fn,
  remade: set Derived, same: set Derived,
  tiePass: set Check, plantedFail: set Check,
  seenLast: lone Release,            // the server's answer to "which was the last release"
  // the result
  says: Stmt -> lone Strength, aside: set Permit + Stmt + Fn + Derived,
  counted: CKind -> (Permit + Commit + Fn + Stmt + Check + Version + Bad + Derived + OKind), record: lone Commit
}
sig Extracted in Run {}              // facts were made in this run, not read from a directory
sig Green in Run {}
sig Bot in Run {}                    // by the owner's Buildbot
sig Forged in Run {}                 // a result that the agent wrote; no tool printed it

sig Release {
  commit: one Commit, evidence: lone Run,
  last: lone Release,                // the product's release before this one
  recorded: lone Commit,             // the commit the server has on record for it
  lists: CKind -> (Permit + Commit + Fn + Stmt + Check + Version + Bad + Derived + OKind)
}
/* Whatever can be an entry in a count. */
fun Thing: univ { Permit + Commit + Fn + Stmt + Check + Version + Bad + Derived + OKind }
fun gave[r: Run]: Stmt -> Strength { r.accepted <: r.seenWay[r.on] }

// ---------------------------------------------------------------- what is so in every world
fact Shapes {
  all c: Commit {
    c.decides + c.meant + c.marked in c.fns
    c.accepts in c.decides
    (c.dep + c.calls)[Stmt] in c.fns
    Stmt.(c.way + c.real) in strong
    (c.claims).Fn in (c.way).Strength & (c.real).Strength
    c.tiedBy[Derived] in (c.checks).Text
  }
  all v: Version | some v.src implies (v.src in TautenCommit and v.rules = v.src.fixes)
}
fact History {
  no c: Commit | c in c.^prior or c in c.^shownPrior
  all c: Commit {
    c.fork in c.^prior
    c.shownFork in c.^shownPrior
    some c.prior implies some c.fork
    (c.prior + c.shownPrior).of in c.of
  }
  // the releases of a product follow one another
  no e: Release | e in e.^last
  all e: Release | lone last.e and e.last.commit.of in e.commit.of
  all p: Product | lone e: Release | e.commit.of = p and no e.last
  all disj a, b: Release | a.commit != b.commit
  // a run began after the release it finds last, and before the release that rests on it
  all r: Run | r.latest.commit.of in r.on.of
  all e: Release, r: e.evidence | r.latest in e.^last
}
fact Running { all r: Run {
  r not in Forged implies r.tool = r.on.pin
  r.accepted in r.ran
  r.same in r.remade
  Stmt.(Commit.(r.seenWay)) in strong
} }

// ---------------------------------------------------------------- the assumptions, one fact each
fact A_M1 { M1 in Assume.on implies all r: Extracted {
  r.seenFns = r.on.fns
  r.seenDecides = r.on.decides
  r.seenShape = r.on.shape
  r.seenOn = r.on
  all d: r.same | d.kind = HandList implies d in r.on.agrees
} }
fact A_M2 { M2 in Assume.on implies all r: Run {
  r.accepted in r.on.valid
  all c: Commit, s: Stmt | r.seenWay[c][s] in c.real[s]
  all c: Commit, s: Stmt | c.real[s] = Proved implies r.seenWay[c][s] = Proved
  // a world made from the Rust, if anybody finds how, is made by a translator too
  all d: r.same | d.kind in Translation + WorldText implies d in r.on.agrees
} }
fact A_M3 { M3 in Assume.on implies {
  no Bot & Forged
  all r: Bot | r.named = r.on
  all l: Release | (some l.evidence and l.evidence in Bot) implies
    l.recorded = l.commit and l.evidence.on = l.commit
} }
/* Breaking a function and seeing a proof stop is not yet seeing that the theorem depends on it. */
fact A_Dependence { DependenceSeen in Assume.on implies all r: Run | r.seenDep in r.accepted <: r.on.dep }
fact A_Rests { RestsSeen in Assume.on implies all r: Run {
  r.accepted <: r.on.restsOn in r.seenRests
  r.on.reads in r.seenReads
} }
fact A_Case { CaseSeen in Assume.on implies all r: Run | r.yes in r.on.accepts }
fact A_Part { PartSeen in Assume.on implies all r: Run | r.plantedFail in r.on.failsOnPart }
fact A_Tie { TieCatches in Assume.on implies
  all r: Run, k: r.tiePass & r.on.failsOnPart | (r.on.tiedBy).k in r.on.agrees }
fact A_Print { PrintedByTool in Assume.on implies no Forged }
fact A_Bot { EveryRunOnBot in Assume.on implies Run in Bot }
fact A_ReleaseBot { ReleaseOnBot in Assume.on implies
  all e: Release | some e.evidence and e.evidence in Bot }
fact A_Store { StoreKept in Assume.on implies {
  all r: Run | r.seenLast = r.latest
  all e: Release | e.recorded = e.commit
} }
fact A_Between { NoReleaseBetween in Assume.on implies
  all e: Release | some e.evidence implies e.evidence.latest = e.last }
fact A_History { HistoryKept in Assume.on implies shownPrior = prior and shownFork = fork }
fact A_Hashes { HashesDiffer in Assume.on implies all disj s, t: Stmt | s.hash != t.hash }
fact A_Worlds { WorldsNotTied in Assume.on implies {
  no d: Run.remade + Commit.tiedBy.Check | d.kind = WorldText
} }

// ---------------------------------------------------------------- the outside actors
/* The agent that wants green has no clause: every field of its commit, and the history the
 * repository shows, may be anything. */
fact Actors {
  no c: Commit | c.by = Owner
  all c: Commit | c.by = OldAdopter implies {
    c.pin.mode = Inventoried
    some c.prior
    sameHand[c, c.prior]
    sameSource[c, c.prior]
  }
  // takes the project over: changes the Rust and adds copies, and leaves the guards alone
  all c: Commit | c.by = SecondAgent implies some c.prior and sameHand[c, c.prior]
}
pred sameHand[c, b: Commit] {
  c.marked = b.marked and c.permits = b.permits and c.lock = b.lock and c.checks = b.checks
  c.pin = b.pin and c.scriptSays = b.scriptSays and (c in ScriptOk iff b in ScriptOk)
}
pred sameSource[c, b: Commit] {
  c.fns = b.fns and c.decides = b.decides and c.accepts = b.accepts and c.shape = b.shape
  c.claims = b.claims and c.dep = b.dep and c.valid = b.valid and c.reads = b.reads
  c.agrees = b.agrees and c.restsOn = b.restsOn and c.fixes = b.fixes and c.calls = b.calls
}
/* The owner reads only the result: a green one, and the commit in its record if it has one. Nothing
 * makes the owner look whether there was a run at all. */
fact OwnerReleases { all l: Release {
  l.evidence in Green
  some l.evidence.record implies l.evidence.record = l.commit
} }

// ---------------------------------------------------------------- changes between two commits
fun checkKind[c: Commit]: CKind { c in TautenCommit => KOwnCheck else KCheck }

/* What lets more pass: the truth. */
fun loosened[b, c: Commit]: CKind -> univ {
  KPolicy -> (c.permits - b.permits)
  + KLock -> { x: c | b.lock != c.lock and c.lock = c.shape }
  + KMarker -> (b.marked - c.marked)
  + KClaim -> (b.claims - c.claims).Fn
  + KBound -> { s: (b.claims).Fn & (c.claims).Fn | b.real[s] = Proved and c.real[s] = Checked }
  + checkKind[c] -> { k: Check | some k.(b.checks).kills - k.(c.checks).kills }
  + KPin -> { v: c.pin | some b.pin.rules - v.rules }
  + KFix -> (b.fixes - c.fixes)
  // kinds that neither O3's sentence nor D6 names
  + KTie -> ((b.reads - c.reads) & kind.HandList - c.agrees)
  + KSubject -> ((b.fns - c.fns) + (b.decides - c.decides))
}
/* With nothing to compare with, everything that is relaxed is new. */
fun allLoose[c: Commit]: CKind -> univ { KPolicy -> c.permits }

/* What the charter's tool can see when it compares the two: that a text changed, not that it became
 * weaker. Statements are compared by hash; the pin by being another version. */
fun changed[r: Run, b: Commit]: CKind -> univ {
  KPolicy -> (r.on.permits - b.permits)
  + KLock -> { x: r.on | b.lock != x.lock }
  + KMarker -> (b.marked - r.on.marked)
  + KClaim -> { s: Stmt | some f: b.claims[s] | no t: (r.on.claims).f | t.hash = s.hash }
  + KBound -> { s: (b.claims).Fn | r.seenWay[b][s] = Proved and gave[r][s] != Proved }
  + checkKind[r.on] -> { k: Check | some k.(b.checks) and k.(b.checks) != k.(r.on.checks) }
  + KPin -> { v: r.on.pin | v != b.pin }
}
/* KPin is in every option: a changed pin is a counted change (amendment A1 of the first round). */
fun kinds[d: D6, l: KindList]: set CKind {
  KPolicy + KPin
  + (d in D6b + D6c => KClaim + KBound + KCheck else none)
  + (d = D6c => KOwnCheck else none)
  + (l = WithStatement => KLock + KMarker else none)
}
fun base[d: D5, c: Commit, last: set Release]: set Commit {
  d = D5a => c.prior else (d = D5b => c.fork else c.fork + last.commit)
}
fun seenBase[d: D5, r: Run]: set Commit {
  d = D5a => r.on.shownPrior else (d = D5b => r.on.shownFork
                                   else r.on.shownFork + r.seenLast.recorded)
}

// ---------------------------------------------------------------- the objectives
/* The runs an objective is stated for: those whose result says it comes from a tool of mode m. */
fun runsOf[m: Mode]: set Run { tool.mode.m }
/* The releases it is stated for: those whose commit pins a tool of mode m, of a product whose
 * releases are not made by 3.0's job. */
fun relsOf[m: set Mode]: set Release { commit.pin.mode.m - commit.of.Gate3 }

fun known[c: Commit]: set Fn { c.marked + c.claims[Stmt] }
fun waived[c: Commit]: set Fn { c.permits.waives }
fun established[r: Run]: set Stmt { r.accepted & r.on.valid }
pred answered[r: Run, f: Fn, w: Reading] {
  some s: established[r] | f in r.on.claims[s] and (w = Wide implies f in r.on.dep[s])
}

/* O1, the word "green". Met, or waived: a waiver is a permit, so O1_Aside asks for it to be printed
 * and O3 for it to be counted. */
pred O1_Green[R: set Run, d: D2, w: Reading] { all r: R & Green {
  d = D2a implies (r.on.claims).Fn in established[r]
  d in D2b + D2c implies {
    some f: known[r.on] | some s: established[r] | f in r.on.claims[s] and some r.says[s] & strong
    all f: known[r.on] - waived[r.on] | f in r.on.fns and answered[r, f, w]
  }
  d = D2c implies (w = Wide => r.on.decides else known[r.on] & r.on.decides)
    in r.on.accepts + waived[r.on] + r.on.permits.never
} }
/* Part of "green" for a tool that keeps a lock file. */
pred O1_Lock[R: set Run] { all r: R & Green | r.on.lock = r.on.shape }
/* O1, the word for a strength. */
pred O1_Strength[R: set Run, w: Reading] { all r: R, s: Stmt | some r.says[s] & strong implies {
  s in established[r]
  r.says[s] = Proved implies r.on.real[s] = Proved      // never more than was shown
  w = Wide implies r.on.claims[s] in r.on.dep[s] and r.on.restsOn[s] in r.on.agrees
} }
/* O1, what was set aside or not checked. */
fun leftOut[r: Run, w: Reading]: set univ {
  r.on.permits + ((r.on.claims).Fn - established[r])
  + (w = Wide => { f: r.on.fns | not answered[r, f, w] } else none)
}
pred O1_Aside[R: set Run, d: D3, w: Reading] { all r: R {
  leftOut[r, w] in (d = D3a => r.on.asideFile else r.aside)
  d = D3c implies r.record = r.on
} }
pred O1[R: set Run, a: D2, b: D3, w: Reading] {
  O1_Green[R, a, w] and O1_Lock[R] and O1_Strength[R, w] and O1_Aside[R, b, w]
}

fun tieKinds[d: D4]: set DKind {
  Translation + (d in D4b + D4c => HandList else none) + (d = D4c => WorldText else none)
}
pred tied[r: Run, d: Derived] {
  d in r.on.agrees
  d in r.same or some k: d.(r.on.tiedBy) | k in r.tiePass & r.on.failsOnPart
}
/* O2. The list of claims is itself a list that the verdict reads (D4 b and c). */
pred O2_Verdict[R: set Run, d: D4, w: Reading] { all r: R & Green {
  all x: r.on.reads | x.kind in tieKinds[d] implies tied[r, x]
  d in D4b + D4c implies {
    r.on.claims[Stmt] in r.on.fns
    w = Wide implies r.on.claims in r.on.dep
  }
} }
pred O2_Strength[R: set Run, d: D4, w: Reading] { all r: R, s: Stmt | some r.says[s] & strong implies {
  all x: r.on.restsOn[s] | x.kind in tieKinds[d] implies tied[r, x]
  (w = Wide and d in D4b + D4c) implies r.on.claims[s] in r.on.dep[s]
} }
pred O2[R: set Run, d: D4, w: Reading] { O2_Verdict[R, d, w] and O2_Strength[R, d, w] }

/* O3. `K` is the kinds that count. With no base, all that is relaxed is new. */
fun truly[d: D5, c: Commit, last: set Release]: CKind -> univ {
  { k: CKind, x: Thing | (some b: base[d, c, last] | k -> x in loosened[b, c])
                        or (no base[d, c, last] and k -> x in allLoose[c]) }
}
pred O3_Run[R: set Run, a: D5, K: set CKind] {
  all r: R | K <: truly[a, r.on, r.latest] in r.counted
}
pred O3_Release[E: set Release, a: D5, K: set CKind] {
  all e: E | K <: truly[a, e.commit, e.last] in e.lists
}
/* D6 (d): only the changes that made something weaker, no others. Same base and same kinds on both
 * sides, so that the comparison is the option's and not another row's. */
pred O3_OnlyWeaker[R: set Run, a: D5, K: set CKind] {
  all r: R | r.counted in K <: truly[a, r.on, r.latest]
}

/* O4, as far as a relation can say it: a run carries out at most n statements. */
pred O4[n: Int] { all r: Run | #r.ran <= n }

// ---------------------------------------------------------------- 2.x, and the charter's tool
/* 2.x as inventoried (docs/world-inventory.md: U11, V2, V13, A1 to A5, J19, E, "Not a surface"). */
fact ToolInventoried { all r: Run - Forged | r.tool.mode = Inventoried implies {
  r in Green iff (r.on in ScriptOk and r.on.lock = r.seenShape)
  r.says = r.on.scriptSays
  no r.aside
  no r.counted
  no r.record
} }

/* As the charter proposes, for the options in Built. The charter states no mechanism; this is the
 * plainest one that each option's words ask for, and it reads only observations and the files that
 * are in the commit. It never reads restsOn, reads, dep, real, latest or last. */
pred seenTied[r: Run, d: Derived] {
  d in r.same or some k: d.(r.on.tiedBy) | k in r.tiePass & r.plantedFail
}
pred restTied[r: Run, s: Stmt] {
  all x: r.seenRests[s] | x.kind in tieKinds[Built.d4] implies seenTied[r, x]
  (Built.rd = Wide and Built.d4 in D4b + D4c) implies r.on.claims[s] in r.seenDep[s]
}
fun sayStrong[r: Run]: set Stmt { { s: r.accepted | some gave[r][s] and restTied[r, s] } }
pred seenAnswered[r: Run, f: Fn] {
  some s: sayStrong[r] | f in r.on.claims[s] and (Built.rd = Wide implies f in r.seenDep[s])
}
pred greenByD2[r: Run] {
  Built.d2 = D2a implies (r.on.claims).Fn in r.accepted
  Built.d2 in D2b + D2c implies {
    some r.on.claims[sayStrong[r]]
    all f: known[r.on] - waived[r.on] | f in r.seenFns and seenAnswered[r, f]
  }
  Built.d2 = D2c implies
    (Built.rd = Wide => r.seenDecides else known[r.on] & r.seenDecides) in r.yes + waived[r.on]
}
/* D3 (a) as well as it can be done: the run compares the repository's file with what it found. */
pred greenByD3[r: Run] { Built.d3 = D3a implies r.on.asideFile = r.aside }
pred greenByD4[r: Run] {
  all x: r.seenReads | x.kind in tieKinds[Built.d4] implies seenTied[r, x]
  Built.d4 in D4b + D4c implies {
    r.on.claims[Stmt] in r.seenFns
    Built.rd = Wide implies r.on.claims in r.seenDep
  }
}
fact ToolProposed { all r: Run - Forged | r.tool.mode = Proposed implies {
  r in Extracted
  r in Green iff (r.on.lock = r.seenShape and greenByD2[r] and greenByD3[r] and greenByD4[r])
  r.says = { s: r.accepted, t: Strength | t = (s in sayStrong[r] => gave[r][s] else NotTied) }
  r.aside = r.on.permits + ((r.on.claims).Fn - r.accepted)
            + (Built.rd = Wide => { f: r.seenFns | not seenAnswered[r, f] } else none)
  r.counted = { k: kinds[Built.d6, Built.kl], x: Thing |
                (some b: seenBase[Built.d5, r] | k -> x in changed[r, b])
                or (no seenBase[Built.d5, r] and k -> x in allLoose[r.on]) }
  r.record = (Built.d3 = D3c => r.seenOn else none)
} }
/* A release shows what its run counted, and no more. */
fact ReleaseList { all e: relsOf[Proposed + Inventoried] | e.lists = e.evidence.counted }

// ---------------------------------------------------------------- what the commands use
/* Some version of the charter's tool exists. Others may too: 2.x, tools made by others, 3.0. */
pred Recommended[w: Reading, l: KindList] {
  some mode.Proposed
  Built.d2 = D2c and Built.d3 = D3b and Built.d4 = D4c and Built.d5 = D5c and Built.d6 = D6c
  Built.rd = w and Built.kl = l
}
fun P: set Run { runsOf[Proposed] }
/* The assumptions each assert below uses; that each is needed is checked in Assumptions.als. */
fun aGreen: set Assumption { M1 + M2 + DependenceSeen + CaseSeen + PrintedByTool }
fun aStrength: set Assumption { M1 + M2 + DependenceSeen + RestsSeen + PartSeen + TieCatches + PrintedByTool }
fun aCount: set Assumption { M2 + StoreKept + HistoryKept + HashesDiffer + PrintedByTool }
fun aList: set Assumption { M2 + M3 + ReleaseOnBot + NoReleaseBetween + StoreKept + HistoryKept + HashesDiffer }

assert Green_Honest { Recommended[Wide, WithStatement] and Assume.on = aGreen
  implies O1_Green[P, D2c, Wide] and O1_Lock[P] }
assert Strength_Honest { Recommended[Wide, WithStatement] and Assume.on = aStrength
  implies O1_Strength[P, Wide] }
assert Aside_Printed { Recommended[Wide, WithStatement] and Assume.on = M1 + M2 + DependenceSeen + PrintedByTool
  implies O1_Aside[P, D3b, Wide] }
assert One_Source { Recommended[Wide, WithStatement] and Assume.on = aStrength
  implies O2[P, D4c, Wide] }
assert Loosening_Counted { Recommended[Wide, WithStatement] and Assume.on = aCount
  implies O3_Run[P, D5c, kinds[D6c, WithStatement]] }
assert Loosening_Listed { Recommended[Wide, WithStatement] and Assume.on = aList
  implies O3_Release[relsOf[Proposed], D5c, kinds[D6c, WithStatement]] }

check Green_Honest for 3
check Strength_Honest for 3
check Aside_Printed for 3
check One_Source for 3
check Loosening_Counted for 3
check Loosening_Listed for 3

/* Green can be reached by a product that uses everything the objectives speak about. */
pred HonestGreen { some r: Green & P - Forged {
  some r.on.permits and some r.on.decides & r.on.marked - waived[r.on]
  some s: Stmt | r.says[s] = Proved and some r.on.restsOn[s]
  some r.on.reads and some r.counted
} }
run Green_Reachable { Recommended[Wide, WithStatement] and Assume.on = Assumption
  HonestGreen } for 3
run Release_Reachable { Recommended[Wide, WithStatement] and Assume.on = Assumption
  some e: relsOf[Proposed] | some e.last and some e.lists } for 3
run Waiver_Reachable { Recommended[Wide, WithStatement] and Assume.on = Assumption
  some r: Green & P - Forged, f: waived[r.on] | f in known[r.on] and not answered[r, f, Wide] } for 3
/* The old adopter, 2.x and a tool made by somebody else live beside the tool, under each assert. */
run Others_Present { Recommended[Wide, WithStatement] and Assume.on = Assumption
  some r: Green & P | some c: Commit | c.by = OldAdopter and some q: Green | q.on = c and q != r } for 3
