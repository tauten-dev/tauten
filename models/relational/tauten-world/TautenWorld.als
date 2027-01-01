/*
 * The world of tauten, from section 1 of docs/world-charter.md (draft, unsigned), and the proposed
 * objectives O1 to O4 as predicates over it, with one parameter for each decision row D2 to D7.
 *
 * A trial of proposed objectives. Nothing here is accepted, and a check without a counterexample
 * says only "none found at this scope".
 *
 * How it is built:
 *   - a Commit holds what is in a repository. Some fields are truth that no tool can read directly
 *     (`agrees`, `dep`, `valid`, `accepts`, `meant`, `failsOnPart`, `prior`, `fork`, `fixes`).
 *   - a Run sees only observations (`seen...`, `accepted`, `yes`, `same`) and prints a result.
 *   - the objectives speak about the truth; the tools are written over observations only. What joins
 *     the two are the assumptions, and each can be switched off (`Assume.on`).
 *   - which tool ran is the `mode` of the version that the commit pins: as inventoried, as the
 *     charter proposes (built for the options in `Built`), or any tool at all.
 */
module TautenWorld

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

one sig Built {
  d2: one D2, d3: one D3, d4: one D4, d5: one D5, d6: one D6,
  rd: one Reading, kl: one KindList
}

// ---------------------------------------------------------------- assumptions
/* M1 to M3 are the charter's. The others are not in the charter; they are named here because some
 * result needs them or depends on them. */
abstract sig Assumption {}
one sig M1, M2, M3, DependenceSeen, EveryRunOnBot, HistoryKept, WorldsNotTied extends Assumption {}
one sig Assume { on: set Assumption }

// ---------------------------------------------------------------- the product source and policy
sig Fn {}
sig Stmt {}
sig Bad {}
sig Shape {}
sig Check {}
sig Text { kills: set Bad }          // what a check kills follows from its text
sig Permit {}                        // one raised budget, exemption, ratchet entry

abstract sig DKind {} one sig Translation, HandList, WorldText extends DKind {}
sig Derived { kind: one DKind }

abstract sig Strength {} one sig Proved, Checked, NotTied extends Strength {}
fun strong: set Strength { Proved + Checked }

abstract sig Actor {} one sig CheapGreen, SecondAgent, OldAdopter, Owner extends Actor {}

sig Commit {
  by: one Actor,
  // history: as it happened, and as the repository shows it
  prior: lone Commit, fork: lone Commit,
  shownPrior: lone Commit, shownFork: lone Commit,
  // the Rust
  fns: set Fn,
  decides: set Fn,                   // the type of the result has a refusing value
  meant: set Fn,                     // somebody means it as a decision; written nowhere
  accepts: set Fn,                   // says yes to some input
  shape: one Shape,                  // what the lock should hold
  fixes: set Bad,                    // faults that were met once and are handled
  // the statements
  claims: Stmt -> Fn, way: Stmt -> lone Strength,
  valid: set Stmt, dep: Stmt -> Fn, restsOn: Stmt -> Derived,
  // written by hand, or kept
  marked: set Fn, lock: one Shape, permits: set Permit,
  reads: set Derived, agrees: set Derived,
  tiedBy: Derived -> Check, failsOnPart: set Check,
  checks: Check -> lone Text,
  pin: one Version,
  scriptSays: Stmt -> lone Strength, asideFile: set Permit + Stmt + Fn
}
sig ScriptOk in Commit {}            // the proof script exits 0
sig TautenCommit in Commit {}        // a commit of tauten itself

abstract sig Mode {} one sig Inventoried, Proposed, AnyTool extends Mode {}
sig Version { mode: one Mode, rules: set Bad, src: lone TautenCommit }

abstract sig CKind {}
one sig KPolicy, KLock, KMarker, KClaim, KBound, KCheck, KOwnCheck, KPin, KFix extends CKind {}

sig Run {
  on: one Commit, named: one Commit, tool: one Version,
  // observations
  seenFns: set Fn, seenDecides: set Fn, seenShape: one Shape,
  ran: set Stmt, accepted: set Stmt, seenDep: Stmt -> Fn, yes: set Fn,
  remade: set Derived, same: set Derived,
  tiePass: set Check, plantedFail: set Check,
  // the result
  says: Stmt -> lone Strength, aside: set Permit + Stmt + Fn,
  counted: CKind -> univ, record: lone Commit
}
sig Extracted in Run {}              // facts were made in this run, not read from a directory
sig Green in Run {}
sig Bot in Run {}                    // by the owner's Buildbot

sig Release {
  commit: one Commit, evidence: one Run, last: lone Release,
  recorded: one Commit, lists: CKind -> univ
}

// ---------------------------------------------------------------- what is so in every world
fact Shapes {
  all c: Commit {
    c.decides + c.meant + c.marked in c.fns
    c.accepts in c.decides
    c.dep[Stmt] in c.fns
    Stmt.(c.way) in strong
    (c.claims).Fn in (c.way).Strength
    (c.tiedBy).Check.kind in HandList + WorldText + Translation
    c.tiedBy[Derived] in (c.checks).Text
  }
}
fact History {
  no c: Commit | c in c.^prior or c in c.^shownPrior
  all c: Commit {
    c.fork in c.^prior
    c.shownFork in c.^shownPrior
    some c.prior implies some c.fork
    some c.prior implies (c in TautenCommit iff c.prior in TautenCommit)
    some c.shownPrior implies (c in TautenCommit iff c.shownPrior in TautenCommit)
  }
  no r: Release | r in r.^last
  all r: Release {
    r.last.commit in r.commit.^prior
    r.last = lastRelease[r.commit]
  }
  all disj a, b: Release | a.commit != b.commit
}
fact Running {
  all r: Run {
    r.on not in TautenCommit implies r.tool = r.on.pin
    r.accepted in r.ran
    r.yes in r.on.accepts                      // a case was run and the function said yes
    r.same in r.remade
    r.plantedFail in r.on.failsOnPart          // the run parted the two and the check failed
    // a check that fails when the two part, and passed, means that they agree
    all k: r.tiePass & r.on.failsOnPart | (r.on.tiedBy).k in r.on.agrees
  }
}

// ---------------------------------------------------------------- the assumptions, one fact each
fact A_M1 { M1 in Assume.on implies all r: Extracted {
  r.seenFns = r.on.fns
  r.seenDecides = r.on.decides
  r.seenShape = r.on.shape
  all d: r.same | d.kind = HandList implies d in r.on.agrees
} }
fact A_M2 { M2 in Assume.on implies all r: Run {
  r.accepted in r.on.valid
  // a world made from the Rust, if anybody finds how, is made by a translator too
  all d: r.same | d.kind in Translation + WorldText implies d in r.on.agrees
} }
/* Breaking a function and seeing a proof stop is not yet seeing that the theorem depends on it. */
fact A_Dependence { DependenceSeen in Assume.on implies all r: Run | r.seenDep in r.accepted <: r.on.dep }
fact A_M3 { M3 in Assume.on implies {
  all r: Bot | r.named = r.on
  all l: Release | l.evidence in Bot implies l.recorded = l.commit and l.evidence.on = l.commit
} }
fact A_Bot { EveryRunOnBot in Assume.on implies Run in Bot }
fact A_History { HistoryKept in Assume.on implies shownPrior = prior and shownFork = fork }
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
  c.agrees = b.agrees and c.restsOn = b.restsOn and c.fixes = b.fixes
}
/* The owner reads only the result: a green run, and the commit in its record if it has one. */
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
  + KBound -> { s: Stmt | b.way[s] = Proved and c.way[s] = Checked }
  + checkKind[c] -> { k: Check | some k.(b.checks).kills - k.(c.checks).kills }
  + KPin -> { v: c.pin | some b.pin.rules - v.rules }
  + KFix -> (b.fixes - c.fixes)
}
/* What a tool can see when it compares the two: that a text changed, not that it became weaker. */
fun changed[b, c: Commit]: CKind -> univ {
  KPolicy -> (c.permits - b.permits)
  + KLock -> { x: c | b.lock != c.lock }
  + KMarker -> (b.marked - c.marked)
  + KClaim -> (b.claims - c.claims).Fn
  + KBound -> { s: Stmt | b.way[s] = Proved and c.way[s] = Checked }
  + checkKind[c] -> { k: Check | some k.(b.checks) and k.(b.checks) != k.(c.checks) }
}
fun kinds[d: D6, l: KindList]: set CKind {
  KPolicy
  + (d in D6b + D6c => KClaim + KBound + KCheck else none)
  + (d = D6c => KOwnCheck else none)
  + (l = WithStatement => KLock + KMarker else none)
}
fun lastRelease[c: Commit]: set Release {
  { l: Release | l.commit in c.^prior
                 and no m: Release | m.commit in c.^prior and l.commit in m.commit.^prior }
}
fun base[d: D5, c: Commit]: set Commit {
  d = D5a => c.prior else (d = D5b => c.fork else c.fork + lastRelease[c].commit)
}
fun seenBase[d: D5, c: Commit]: set Commit {
  d = D5a => c.shownPrior else (d = D5b => c.shownFork else c.shownFork + lastRelease[c].recorded)
}

// ---------------------------------------------------------------- the objectives
fun known[c: Commit]: set Fn { c.marked + c.claims[Stmt] }
fun established[r: Run]: set Stmt { r.accepted & r.on.valid }
pred answered[r: Run, f: Fn, w: Reading] {
  some s: established[r] | f in r.on.claims[s] and (w = Wide implies f in r.on.dep[s])
}

/* O1, the word "green". */
pred O1_Green[d: D2, w: Reading] { all r: Green {
  r.on.lock = r.on.shape
  d = D2a implies (r.on.claims).Fn in established[r]
  d in D2b + D2c implies {
    some f: known[r.on] | some s: established[r] | f in r.on.claims[s] and some r.says[s] & strong
    all f: known[r.on] | f in r.on.fns and answered[r, f, w]
  }
  d = D2c implies (w = Wide => r.on.decides else known[r.on] & r.on.decides) in r.on.accepts
} }
/* O1, the word for a strength. */
pred O1_Strength[w: Reading] { all r: Run, s: Stmt | some r.says[s] & strong implies {
  s in established[r]
  r.says[s] = r.on.way[s]
  w = Wide implies r.on.claims[s] in r.on.dep[s] and r.on.restsOn[s] in r.on.agrees
} }
/* O1, what was set aside or not checked. */
pred O1_Aside[d: D3, w: Reading] { all r: Run {
  let left_out = r.on.permits + ((r.on.claims).Fn - established[r])
                 + (w = Wide => { f: r.on.fns | not answered[r, f, w] } else none) |
    left_out in (d = D3a => r.on.asideFile else r.aside)
  d = D3c implies r.record = r.on
} }
pred O1[a: D2, b: D3, w: Reading] { O1_Green[a, w] and O1_Strength[w] and O1_Aside[b, w] }

fun tieKinds[d: D4]: set DKind {
  Translation + (d in D4b + D4c => HandList else none) + (d = D4c => WorldText else none)
}
pred tied[r: Run, d: Derived] {
  d in r.on.agrees
  d in r.same or some k: d.(r.on.tiedBy) | k in r.tiePass & r.on.failsOnPart
}
/* O2. The list of claims is itself a list that the verdict reads (D4 b and c). */
pred O2_Verdict[d: D4, w: Reading] { all r: Green {
  all x: r.on.reads | x.kind in tieKinds[d] implies tied[r, x]
  d in D4b + D4c implies {
    r.on.claims[Stmt] in r.on.fns
    w = Wide implies r.on.claims in r.on.dep
  }
} }
pred O2_Strength[d: D4, w: Reading] { all r: Run, s: Stmt | some r.says[s] & strong implies {
  all x: r.on.restsOn[s] | x.kind in tieKinds[d] implies tied[r, x]
  (w = Wide and d in D4b + D4c) implies r.on.claims[s] in r.on.dep[s]
} }
pred O2[d: D4, w: Reading] { O2_Verdict[d, w] and O2_Strength[d, w] }

/* O3. */
pred O3_Run[a: D5, b: D6, l: KindList] {
  all r: Run, x: base[a, r.on] | kinds[b, l] <: loosened[x, r.on] in r.counted
}
pred O3_Release[a: D5, b: D6, l: KindList] {
  all e: Release, x: base[a, e.commit] | kinds[b, l] <: loosened[x, e.commit] in e.lists
}
pred O3[a: D5, b: D6, l: KindList] { O3_Run[a, b, l] and O3_Release[a, b, l] }
/* D6 (d): exactly the changes that made something weaker, no others. */
pred O3_Exact { all r: Run, x: r.on.prior | r.counted = loosened[x, r.on] }

/* O4, as far as a relation can say it: a run carries out at most n statements. */
pred O4[n: Int] { all r: Run | #r.ran <= n }

// ---------------------------------------------------------------- the tool, in three modes
/* 2.x as inventoried (docs/world-inventory.md: U11, V2, V13, A1 to A5, J19, E, "Not a surface"). */
fact ToolInventoried { all r: Run | r.tool.mode = Inventoried implies {
  r in Green iff (r.on in ScriptOk and r.on.lock = r.seenShape)
  r.says = r.on.scriptSays
  no r.aside
  no r.counted
  no r.record
} }

/* As the charter proposes, for the options in Built. The charter states no mechanism; this is the
 * plainest one that each option's words ask for, and it reads only observations. */
pred seenTied[r: Run, d: Derived] {
  d in r.same or some k: d.(r.on.tiedBy) | k in r.tiePass & r.plantedFail
}
pred restTied[r: Run, s: Stmt] {
  all x: r.on.restsOn[s] | x.kind in tieKinds[Built.d4] implies seenTied[r, x]
  (Built.rd = Wide and Built.d4 in D4b + D4c) implies r.on.claims[s] in r.seenDep[s]
}
fun sayStrong[r: Run]: set Stmt { { s: r.accepted | some r.on.way[s] and restTied[r, s] } }
pred seenAnswered[r: Run, f: Fn] {
  some s: sayStrong[r] | f in r.on.claims[s] and (Built.rd = Wide implies f in r.seenDep[s])
}
pred greenByD2[r: Run] {
  Built.d2 = D2a implies (r.on.claims).Fn in r.accepted
  Built.d2 in D2b + D2c implies {
    some r.on.claims[sayStrong[r]]
    all f: known[r.on] | f in r.seenFns and seenAnswered[r, f]
  }
  Built.d2 = D2c implies
    (Built.rd = Wide => r.seenDecides else known[r.on] & r.seenDecides) in r.yes
}
pred greenByD4[r: Run] {
  all x: r.on.reads | x.kind in tieKinds[Built.d4] implies seenTied[r, x]
  Built.d4 in D4b + D4c implies {
    r.on.claims[Stmt] in r.seenFns
    Built.rd = Wide implies r.on.claims in r.seenDep
  }
}
fact ToolProposed { all r: Run | r.tool.mode = Proposed implies {
  r in Extracted
  r in Green iff (r.on.lock = r.seenShape and greenByD2[r] and greenByD4[r])
  r.says = { s: r.accepted, t: Strength | t = (s in sayStrong[r] => r.on.way[s] else NotTied) }
  r.aside = r.on.permits + ((r.on.claims).Fn - r.accepted)
            + (Built.rd = Wide => { f: r.seenFns | not seenAnswered[r, f] } else none)
  r.counted = { k: kinds[Built.d6, Built.kl], x: univ |
                some b: seenBase[Built.d5, r.on] | k -> x in changed[b, r.on] }
  r.record = (Built.d3 = D3c => r.named else none)
} }
fact ReleaseList { all e: Release | e.evidence.tool.mode = Proposed implies e.lists = e.evidence.counted }

// ---------------------------------------------------------------- what the commands use
pred AllProposed { Version.mode = Proposed }
pred Recommended[w: Reading, l: KindList] {
  AllProposed
  Built.d2 = D2c and Built.d3 = D3b and Built.d4 = D4c and Built.d5 = D5c and Built.d6 = D6c
  Built.rd = w and Built.kl = l
}

assert Green_Honest { Recommended[Wide, WithStatement] and Assume.on = M1 + M2 + M3 + DependenceSeen
  implies O1_Green[D2c, Wide] }
assert Strength_Honest { Recommended[Wide, WithStatement] and Assume.on = M1 + M2 + M3 + DependenceSeen
  implies O1_Strength[Wide] }
assert Aside_Printed { Recommended[Wide, WithStatement] and Assume.on = M1 + M2 + M3 + DependenceSeen
  implies O1_Aside[D3b, Wide] }
assert One_Source { Recommended[Wide, WithStatement] and Assume.on = M1 + M2 + M3 + DependenceSeen
  implies O2[D4c, Wide] }
/* The two asserts about O3 need more than the charter's M1 to M3: see Assumptions.als. */
assert Loosening_Counted {
  Recommended[Wide, WithStatement] and Assume.on = M1 + M2 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept
  implies O3_Run[D5c, D6c, WithStatement] }
assert Loosening_Listed {
  Recommended[Wide, WithStatement] and Assume.on = M1 + M2 + M3 + DependenceSeen + EveryRunOnBot + HistoryKept
  implies O3_Release[D5c, D6c, WithStatement] }

check Green_Honest for 3
check Strength_Honest for 3
check Aside_Printed for 3
check One_Source for 3
check Loosening_Counted for 3
check Loosening_Listed for 3

/* Green can be reached by a product that uses everything the objectives speak about. */
pred HonestGreen { some r: Green {
  r.tool.mode = Proposed
  some r.on.permits and some r.on.decides & r.on.marked
  some s: Stmt | r.says[s] = Proved and some r.on.restsOn[s]
  some r.on.reads and some r.counted
} }
run Green_Reachable { Recommended[Wide, WithStatement] and Assume.on = Assumption
  HonestGreen } for 3
run Release_Reachable { Recommended[Wide, WithStatement] and Assume.on = Assumption
  some e: Release | some e.last and some e.lists } for 3
