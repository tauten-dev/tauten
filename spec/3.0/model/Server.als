/*
 * The server of `../lean/Spec3/P07Server.lean`, as one machine: the same state, the same eight events, and the switches of
 * `Rules`, field by field. A state is made from the one before it by one event, so the states form a tree, and a path in
 * it is a sequence of events. An event that is not allowed changes nothing.
 *
 * `correspond.py` gives the same worlds and the same events to the Lean machine and to this one.
 *
 * Other than in the Lean text: a list is a set; a role is a tier, an engine and a purpose, and not a number; tiers a and b
 * are left out, for their jobs are no job of the server, and no minimum is asked there; all counterexamples are run again
 * by one tool with one set of limits; `old` depends on the claim, the promise and the witness of an entry.
 */
module Server
open Defs
open util/ordering[Run] as order

/* ---- what the server is told */
sig Code {}
/* the digests of the released versions, and the subject of the key that pins one */
sig Served in Hash {}
one sig ToolPin in Claim {}
/* what one job can show at most */
one sig Grant { most: one Held }
/* what a commit is counted against: the run that was merged last, or the empty manifest. The number of a run is its place in the order */
abstract sig Basis {} one sig Empty extends Basis {} sig Run extends Basis {}
sig Commit {
  /* what the commit says that it grew from. Only servers with one thing wrong read it */
  behind: set Commit,
  promise: Claim -> lone Promise,
  /* the minimum at tier c; at tier d it is that of the promise */
  early: Claim -> lone Min,
  asks: Tier -> Claim -> Task,
  /* the pins, and the relaxations */
  fixed, relaxed: Claim -> lone Hash,
  /* the entries of a stored manifest that the tool which counts this commit cannot compare */
  unread: Kind -> Claim,
  code: Claim -> lone Code, accepts: Claim -> Point,
  /* a counterexample that is read back: does it fail again; and does it pass the statement of its entry? */
  fails: Claim -> Point, passesOld: Claim -> Promise -> Point
}
/* the tool of the candidate says the manifest that the tool of the base read */
sig Agreed in Commit {}
fact World {
  all c: Commit | c.early.Min = c.promise.Promise and c.code.Code in Claim and (c.asks[Tier]).Task in c.promise.Promise
  Commit.asks[Tier][Claim].purpose in Evidence + Fresh
  all p: Point | lone t: Task | t.purpose in Replay and t.purpose.input = p
}

/* ---- the switches: `Rules`. The first value of each is that of the design, the others are servers with one thing wrong */
abstract sig Stores {} one sig StoresAll, StoresNone, NotStopped, NotRunning, RefutedOnly, StoppedRefutedOnly, LastTierOnly,
  RefutedHides, NotSatisfied extends Stores {}
abstract sig Binds {} one sig Unsettled, UntilItPasses, UntilAnyRead, AncestorsOnly, NotBehindABase, EarlierOnly extends Binds {}
abstract sig Drops {} one sig PartedOrLess, MinimumLess, PromiseLess, PartedOnly, Always extends Drops {}
abstract sig Base_ {} one sig Baseline, LastBehind, LastGreen, LastReleased extends Base_ {}
sig Rules { stores: one Stores, binds: one Binds, drops: one Drops, counts: one Base_, hears, accepts_: set Phase,
  byName, agree, replayed_, onlyOnce, lastTier, wasBaseline: lone Yes }
one sig Yes {}
/* the switches that are not as in the design */
abstract sig Switch {} one sig XStores, XBinds, XDrops, XCounts, XHears, XAccepts, XByName, XAgree, XReplayed, XOnce, XLastTier, XWasBaseline extends Switch {}
fun off[r: Rules]: set Switch { { x: Switch |
  x = XStores and r.stores != StoresAll or x = XBinds and r.binds != Unsettled or x = XDrops and r.drops != PartedOrLess or x = XCounts and r.counts != Baseline
  or x = XHears and r.hears != Running or x = XAccepts and r.accepts_ != Passed or x = XByName and no r.byName or x = XAgree and no r.agree
  or x = XReplayed and no r.replayed_ or x = XOnce and no r.onlyOnce or x = XLastTier and no r.lastTier or x = XWasBaseline and no r.wasBaseline } }
pred design[r: Rules] { no off[r] }

/* ---- the state */
abstract sig Phase {} one sig Running, Passed, Failed, Stopped extends Phase {}
abstract sig Failure {}
abstract sig WithInput extends Failure { witnessed: one Point } sig IsRefuted, IsUnresolved extends WithInput {}
sig IsUnanswered extends Failure { silent: one Task }
one sig IsUnmet extends Failure {}
fact EachFailure {
  all p: Point | one f: IsRefuted | f.witnessed = p
  all p: Point | one f: IsUnresolved | f.witnessed = p
  all t: Task | one f: IsUnanswered | f.silent = t
}
/* a record, as the admission reads it */
sig Record { claim: one Claim, task: one Task, ev: one Ev }
fact { all disj a, b: Record | a.claim != b.claim or a.task != b.task or a.ev != b.ev }
fun said[rs: set Record]: Claim -> Task -> Ev { { k: Claim, x: Task, e: Ev | some q: rs | q.claim = k and q.task = x and q.ev = e } }
abstract sig Op {} one sig Start, Admit, Confirm, Complete, Stop, Merge, Release, Acknowledge extends Op {}
sig State {
  rules: one Rules,
  from: lone State, op: lone Op,
  /* the arguments of the event */
  ofCommit: lone Commit, atTier: lone Tier, ofRun: lone Run, found: lone Record, errors: lone Yes, input_: Claim -> lone Point,
  /* the key is that of the job; the record was written in this run */
  rightKey, rightRun: lone Yes,

  on: Run -> lone Commit, tier: Run -> lone Tier, phase: Run -> lone Phase,
  again: Run -> Claim -> Task,
  records: Run -> Record, confirmed: Run -> Claim -> Point, erred: set Run,
  /* an acknowledgement is known by the state that it made, which keeps what was read */
  reads: set State, readOf: lone Commit, looserRead: Basis -> Kind -> Claim, listedRead: Run -> Claim -> Failure,
  /* the baseline, all runs that ever were it, and those whose commit was released */
  baseline: lone Run, merged, tagged: set Run,

  /* computed from the rest: the ledger, its rows of tier c and of tier d */
  ledgerC, ledgerD: Run -> Claim -> Failure
}

/* ---- what is computed from it */
fun minAt[c: Commit, t: Tier]: Claim -> Min { { k: Claim, m: Min | t = TierD and m = k.(c.promise).min or t = TierC and m = k.(c.early) } }
fun roles[c: Commit]: Claim -> Tier -> Engine -> Purpose {
  { k: Claim, t: Tier, e: Engine, p: Purpose | some x: k.(t.(c.asks)) | x.engine = e and x.purpose = p } }
/* `planAt` */
fun planAt[c: Commit, asked: Claim -> Task, t: Tier]: Claim -> Task {
  ((minAt[c, t]).Need <: (t.upTo).(c.asks)) + asked }
/* `runAt … .admit` */
fun recordsAt[s: State, r: Run, t: Tier]: Claim -> Task -> Ev {
  said[{ q: r.(s.records) | q.claim -> q.task in planAt[r.(s.on), r.(s.again), t] }] }
/* `Going.agreed`: the server ran it again and it failed, or it is the old input that the ledger asked for */
fun agreed[s: State, r: Run]: Claim -> Point { r.(s.confirmed) +
  { k: Claim, w: Point | some q: r.(s.records) & claim.k | q.task.purpose in Replay and q.task.purpose.input = w and q.ev in Refuted and q.ev.witness = w } }

/* `Going.outcome`, for these errors */
pred greenRun[s: State, r: Run, X: set univ] {
  all t: (r.(s.tier)).upTo | green[minAt[r.(s.on), t], planAt[r.(s.on), r.(s.again), t], recordsAt[s, r, t], X] }
/* `Going.rows` */
fun rows[s: State, r: Run]: Tier -> Claim -> Failure {
  { t: (r.(s.tier)).upTo, k: Claim, f: Failure | let c = r.(s.on), m = minAt[c, t], J = planAt[c, r.(s.again), t], R = recordsAt[s, r, t] |
      f in WithInput and k -> f.witnessed in refutations[m, R] and (f in IsRefuted iff k -> f.witnessed in agreed[s, r])
      or r.(s.phase) != Running and (f in IsUnanswered and k -> f.silent in unanswered[m, J, R] or f in IsUnmet and k in unmet[m, J, R]) } }
pred stored[s: State, r: Run, t: Tier, k: Claim, f: Failure] {
  let w = s.rules.stores, ph = r.(s.phase) | {
    w != StoresNone
    w = NotStopped implies ph != Stopped
    w = NotRunning implies ph != Running
    w = RefutedOnly implies f in IsRefuted
    w = StoppedRefutedOnly and ph = Stopped implies f in IsRefuted
    w = LastTierOnly implies t = TierD
    w = RefutedHides implies f in IsRefuted or no (rows[s, r])[Tier][Claim] & IsRefuted
    w = NotSatisfied implies no q: r.(s.records) & claim.k | meets[q.ev, k.(minAt[r.(s.on), t])]
  }
}
/* `ledger` */
fun rowsOf[s: State, t: Tier]: Run -> Claim -> Failure { { r: Run, k: Claim, f: Failure | t -> k -> f in rows[s, r] and stored[s, r, t, k, f] } }
pred inLedger[s: State, r: Run, t: Tier, k: Claim, f: Failure] { t = TierC and r -> k -> f in s.ledgerC or t = TierD and r -> k -> f in s.ledgerD }

/* `Rules.base` */
fun baseOf[s: State, c: Commit]: lone Run { let w = s.rules.counts | { q: Run |
  w = Baseline and q = s.baseline
  or w = LastBehind and q = order/max[{ m: s.merged | m.(s.on) in c.behind }]
  or w = LastGreen and q = order/max[{ m: s.phase.Passed | m.(s.on) != c }]
  or w = LastReleased and q = order/max[s.tagged] } }

/* `binds`: what is kept of run `r` about the claim `k` binds the candidate `c` */
pred bindsIt[s: State, c: Commit, r: Run, k: Claim, f: Failure] {
  let w = s.rules.binds, e = r.(s.on) | {
    w in Unsettled + NotBehindABase implies no a: s.reads | r -> k -> f in a.listedRead and settled[a, k.(a.readOf.code), k.(c.code), k.(e.code)]
    w = NotBehindABase implies e not in baseOf[s, c].(s.on).behind
    w = UntilItPasses implies no q: Run.(s.records) & claim.k & ev.Held | q.task.purpose in Replay and q.task.purpose.input = f.witnessed
    w = UntilAnyRead implies r -> k -> f not in s.reads.listedRead
    w = AncestorsOnly implies e in c + c.behind
    w = EarlierOnly implies all q: s.on.c | r in order/prevs[q]
  }
}
fun binding[s: State, c: Commit]: Run -> Tier -> Claim -> Failure {
  { r: Run, t: Tier, k: Claim, f: Failure | inLedger[s, r, t, k, f] and bindsIt[s, c, r, k, f] } }
/* `replays`: the old inputs of each claim, and the jobs that run them */
fun oldInputs[s: State, c: Commit]: Claim -> Point {
  { k: Claim, w: Point | some r: Run, t: Tier, f: IsRefuted |
      f.witnessed = w and r -> t -> k -> f in binding[s, c] and replayed[none, k.(c.promise), k.(c.accepts), w] } }
fun replays[s: State, c: Commit]: Claim -> Task { { k: Claim, x: Task | x.purpose in Replay and x.purpose.input in k.(oldInputs[s, c]) } }

/* `Reading.drops` and `excused` */
pred dropsIt[s: State, c: Commit, r: Run, t: Tier, k: Claim, f: Failure] {
  let w = s.rules.drops, e = r.(s.on), cp = k.(c.promise), ep = k.(e.promise) |
    w in PartedOrLess + PartedOnly and parted[cp, k.(roles[c]), k.(c.accepts), ep, k.(roles[e]), (f & IsRefuted).witnessed, (f & IsUnresolved).witnessed]
    or w = PartedOrLess and not minLe[k.(minAt[e, t]), k.(minAt[c, t])]
    or w = PromiseLess and (no cp or not promiseAtLeast[cp, ep])
    or w = MinimumLess and (no cp or not minLe[ep.min, cp.min])
    or w = Always
}
/* `report`, its two parts, without what the owner has read */
fun listed[s: State, c: Commit]: Run -> Tier -> Claim -> Failure {
  { r: Run, t: Tier, k: Claim, f: Failure | r -> t -> k -> f in binding[s, c] and dropsIt[s, c, r, t, k, f]
      and not excused[(f & IsRefuted).witnessed, k.(r.(s.on).promise).(k.(c.passesOld)) & f.witnessed] } }
/* what a run loses of a baseline, by the order on entries alone */
fun loses[s: State, r, b: Basis]: Kind -> Claim { let c = r.(s.on), d = b.(s.on) |
  lost[c.promise, d.promise, roles[c], roles[d], said[r.(s.records)], said[b.(s.records)], c.fixed, d.fixed, c.relaxed, d.relaxed] }
/* the keys of the manifest of a run */
fun entries[d: Commit]: Kind -> Claim { (KPromise + KTasks + KShown) -> d.promise.Promise + KFixed -> d.fixed.Hash + KRelaxation -> d.relaxed.Hash }
fun known[b: lone Run]: one Basis { some b implies b else Empty }
/* `lostKeys`, each with the baseline */
fun looser[s: State, r: Run]: Basis -> Kind -> Claim { let c = r.(s.on), b = known[baseOf[s, c]] |
  b -> (loses[s, r, b] + { i: Kind, k: Claim | some s.rules.byName and i -> k in entries[b.(s.on)] & c.unread }) }
/* `unread`, the part of it that an acknowledgement takes away by itself */
fun unreadLooser[s: State, r: Run]: Basis -> Kind -> Claim {
  looser[s, r] - { b: Basis, i: Kind, k: Claim | some a: s.reads | a.readOf = r.(s.on) and b -> i -> k in a.looserRead } }
/* `distinct`: of entries that say the same, the one of the first run */
fun distinct[s: State, c: Commit]: Run -> Claim -> Failure {
  { r: Run, k: Claim, f: Failure | let l = listed[s, c] | (some t: Tier | r -> t -> k -> f in l) and
      no q: order/prevs[r] | (some t: Tier | q -> t -> k -> f in l) and let e = r.(s.on), d = q.(s.on) |
        k.(e.promise) = k.(d.promise) and k.(roles[e]) = k.(roles[d]) and k.(e.code) = k.(d.code) } }

pred acceptable[s: State, r: Run] {
  let c = r.(s.on) | {
    r.(s.phase) in s.rules.accepts_ and (some s.rules.agree implies c in Agreed)
    /* asked of the inputs: where there is no atom for a job, `replays` would say that there is nothing to run */
    some s.rules.replayed_ implies oldInputs[s, c] in { k: Claim, w: Point | w in k.(r.(s.again)).purpose.input }
    no unreadLooser[s, r] and no listed[s, c]
  }
}
pred mergeable[s: State, r: Run] { (some s.rules.onlyOnce implies r not in s.merged) and acceptable[s, r] }
pred releasable[s: State, r: Run] {
  some s.rules.lastTier implies r.(s.tier) = TierD
  some s.rules.wasBaseline implies r.(s.on) in s.merged.(s.on)
  r not in s.tagged and acceptable[s, r]
}

/* ---- the step */
pred starts[s: State] { s.op = Start and ToolPin.(s.ofCommit.fixed) in Served and some ToolPin.(s.ofCommit.fixed) }
pred admits[s: State] { let p = s.from, r = s.ofRun, c = r.(p.on), t = r.(p.tier) | {
  s.op = Admit and some c and r.(p.phase) in p.rules.hears
  s.found.claim -> s.found.task in planAt[c, r.(p.again), t] and some s.rightKey and evLe[s.found.ev, Grant.most]
  some s.rightRun or t = TierC and s.found.task.purpose = Evidence } }
pred ends[s: State, o: Op] { s.op = o and s.ofRun.(s.from.phase) = Running }
pred confirms[s: State] { let p = s.from, r = s.ofRun, k = s.input_.Point, x = k.(s.input_) | {
  s.op = Confirm and some r.(p.on) and r.(p.phase) in p.rules.hears
  some q: r.(p.records) & claim.k | q.ev in Refuted and q.ev.witness = x
  x in k.(r.(p.on).fails) } }
pred merges[s: State] { s.op = Merge and some s.ofRun.(s.from.on) and mergeable[s.from, s.ofRun] }
pred tags[s: State] { s.op = Release and some s.ofRun.(s.from.on) and releasable[s.from, s.ofRun] }
pred acknowledges[s: State] { s.op = Acknowledge and s.ofRun.(s.from.phase) = Passed }
fun fresh[s: State]: lone Run { { r: order/min[Run - s.from.on.Commit] | starts[s] } }
fun newPhase[s: State]: lone Phase { { h: Phase |
  h = Stopped and ends[s, Stop]
  or ends[s, Complete] and h = (greenRun[s.from, s.ofRun, s.errors] implies Passed else Failed) } }

/* what each part of the state is after the event of `s` */
fun nextOn[s: State]: Run -> Commit { s.from.on + fresh[s] -> s.ofCommit }
fun nextTier[s: State]: Run -> Tier { s.from.tier + fresh[s] -> s.atTier }
fun nextPhase[s: State]: Run -> Phase { s.from.phase ++ (fresh[s] -> Running + s.ofRun -> newPhase[s]) }
fun nextAgain[s: State]: Run -> Claim -> Task { s.from.again + fresh[s] -> replays[s.from, s.ofCommit] }
fun nextRecords[s: State]: Run -> Record { s.from.records + { q: s.ofRun, x: s.found | admits[s] } }
fun nextConfirmed[s: State]: Run -> Claim -> Point { s.from.confirmed + { q: s.ofRun, k: Claim, x: Point | confirms[s] and k -> x in s.input_ } }
fun nextErred[s: State]: set Run { s.from.erred + { q: s.ofRun | some s.errors and ends[s, Complete] } }
fun nextReads[s: State]: set State { s.from.reads + { a: s | acknowledges[s] } }
fun nextBaseline[s: State]: lone Run { { q: Run | merges[s] and q = s.ofRun or not merges[s] and q = s.from.baseline } }
fun nextMerged[s: State]: set Run { s.from.merged + { q: s.ofRun | merges[s] } }
fun nextTagged[s: State]: set Run { s.from.tagged + { q: s.ofRun | tags[s] } }
/* and what the owner has read, where it is an acknowledgement */
fun nowRead[s: State]: lone Commit { { c: s.ofRun.(s.from.on) | acknowledges[s] } }
fun nowLooser[s: State]: Basis -> Kind -> Claim {
  { b: Basis, i: Kind, k: Claim | acknowledges[s] and b -> i -> k in looser[s.from, s.ofRun] } }
fun nowListed[s: State]: Run -> Claim -> Failure {
  { q: Run, k: Claim, f: Failure | acknowledges[s] and some t: Tier | q -> t -> k -> f in listed[s.from, nowRead[s]] } }

/* **The machine.** In the search every state is made by it. The comparison with the Lean text gives it one step at a time. */
pred machine {
  all s: State | no s.from implies {
    no s.op and no s.on and no s.tier and no s.phase and no s.again and no s.records and no s.confirmed and no s.erred and no s.reads and
    no s.baseline and no s.merged and no s.tagged
  } else {
    s.rules = s.from.rules and one s.op and (some fresh[s] or not starts[s])
    s.on = nextOn[s] and s.tier = nextTier[s] and s.phase = nextPhase[s] and s.again = nextAgain[s]
    s.records = nextRecords[s] and s.erred = nextErred[s] and s.reads = nextReads[s] and s.confirmed = nextConfirmed[s]
    s.baseline = nextBaseline[s] and s.merged = nextMerged[s] and s.tagged = nextTagged[s]
  }
  all s: State | s.readOf = nowRead[s] and s.looserRead = nowLooser[s] and s.listedRead = nowListed[s]
  all s: State | s.ledgerC = rowsOf[s, TierC] and s.ledgerD = rowsOf[s, TierD]
  arguments
}
pred arguments { all s: State {
  no s.from implies no s.op
  s.op = Start iff some s.ofCommit
  s.op = Start iff some s.atTier
  (some s.op and s.op != Start) iff some s.ofRun
  s.op = Admit iff some s.found
  s.op = Confirm iff some s.input_
  lone s.input_
  some s.rightKey + s.rightRun implies s.op = Admit
  some s.errors implies s.op = Complete
} no s: State | s in s.^from }
