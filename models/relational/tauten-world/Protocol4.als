/*
 * The build server of 3.0 as a history of events: qualifications that start and end, publications, acknowledgements.
 * Definitions: Defs4. Design: `P07Ledger` at `30a9845`, wiki page 7, and the proposed rules A15 (publication), A16 (who
 * acknowledges) and A17 (what was delivered).
 *
 * `Rules` has the rules of publication, each a switch. The ledger itself has no switch here: it is the one of the design.
 */
module Protocol4
open Defs4
open util/ordering[Time] as time

sig Time {}
sig Body {}
one sig Truth { breaks: Hash -> Body -> Point }          // which input breaks which law on which code
sig Commit {
  parents: set Commit,
  body: Claim -> lone Body,                              // the code of the function that the claim is about
  promise: Claim -> lone Promise,
  tasks: Claim -> Task,
  accepts: Claim -> Point,
  relaxed: Claim -> lone Hash
}
fact Trees {
  no c: Commit | c in c.^parents
  all c: Commit {
    c.promise.Promise in c.body.Body
    c.tasks.Task in c.promise.Promise
    no c.tasks[Claim].purpose & Replay                   // the ledger makes these, no tree does
  }
}
abstract sig Tier {} one sig TierC, TierD extends Tier {}
sig Line {}                                              // a series of releases, each after the one before
sig Run {
  on: one Commit, tier: one Tier, line: one Line,
  start: one Time,
  end: lone Time,                                        // a run that is killed with its server has none
  saw: Claim -> lone Time,                               // when the counterexamples to a claim were admitted
  chk: lone Time,                                        // when the server looked whether it may become a release
  pub: lone Time,                                        // when it became a release
  bases: set Run,                                        // the releases that the count is against, each of them
  records: Claim -> Task -> Ev,                          // what was delivered and admitted
  again: Claim -> Point -> Outcome,                      // what was delivered of the replays
  errs: set Err
}
abstract sig Outcome {} one sig Holds, Fails extends Outcome {}
sig Stopped in Run {}                                    // stopped while it ran: its end is the stop, and there is no verdict
abstract sig Actor {} one sig Owner, Agent extends Actor {}
sig Ack { read: one Run, at: one Time, by: one Actor }   // somebody says that the owner read the list of this run

fun prior[t: Time]: set Time { time/prevs[t] }
fact Events {
  all r: Run {
    some r.end implies r.start in prior[r.end]
    some r.pub iff some r.chk
    some r.pub implies r.start in prior[r.chk] and r.chk in prior[r.pub] + r.pub and r.pub != r.end
    AfterEnd in Rules.on and some r.pub implies some r.end and r.end in prior[r.chk]
    all k: Claim | some k.(r.saw) iff some k.(r.refuted)
    all t: Claim.(r.saw) | r.start in prior[t] and (some r.end implies t in prior[r.end]) and no pub.t + start.t
  }
  all a: Ack | some a.read.end and a.read.end in prior[a.at]
  // one thing at a time; two runs may overlap
  all t: Time | lone start.t + end.t + pub.t + at.t and no start.t & end.t and no start.t & pub.t and no end.t & pub.t
}

/* ---- what the server has at a moment ---- */
/* the entries in the ledger: not met, when the run has ended; refuted, then or when the record was admitted */
fun stored[t: Time]: Run -> Claim { { q: Run, k: Claim |
  (k in q.missed and some q.end & prior[t])
  or (some k.(q.refuted) and (some q.end & prior[t] or (AtAdmission in Rules.on and some k.(q.saw) & prior[t]))) } }
fun released[t: Time]: set Run { pub.(prior[t]) }
fun owed[c: Commit]: Claim -> Min { { k: Claim, m: Min | m = k.(c.promise).min } }
fun planned[c: Commit]: Claim -> Task { { k: Claim, x: Task | x in k.(c.tasks) and k.(c.promise).min in Need } }
/* `kept`, as (run, claim, witness) and (run, claim) */
fun refuted: Run -> Claim -> Point { { q: Run, k: Claim, w: Point |
  k -> w in refutations[owed[q.on], q.records] or (some k.(q.on.promise) and w -> Fails in k.(q.again)) } }
fun replays[r: Run]: Claim -> Point { { k: Claim, w: Point | some k.(r.on.promise) and w in k.(r.on.accepts)
  and some q: Run | q -> k in stored[r.start] and k -> w in q.refuted and binds[q, k, r.on, r.start] } }
/* not met for another reason: its minimum, a job, or a replay that gave no conclusion */
fun missed: Run -> Claim { { q: Run, k: Claim | no k.(q.refuted) and (k in unmet[owed[q.on], planned[q.on], q.records]
  or some w: k.(q.asked) | no w.(k.(q.again))) } }
/* the replays that a run was asked for; a field of the run, so that `binds` is no recursion */
fun asked: Run -> Claim -> Point { Book.asks }
one sig Book { asks: Run -> Claim -> Point, lists: Run -> Run -> Claim }
/* `settled`: by an acknowledgement before t, for the code that was read */
pred binds[q: Run, k: Claim, c: Commit, t: Time] {
  no a: at.(prior[t]) | q -> k in a.read.(Book.lists) and settledBy[k.(a.read.on.body), k.(c.body), k.(q.on.body)] }
/* `excused`: the witness passes the entry's own statement on the candidate's function. The server runs it. */
pred excused[q: Run, k: Claim, c: Commit] { some k.(q.refuted) and some k.(c.body)
  no k.(q.refuted) & (k.(c.body)).((k.(q.on.promise).meaning).(Truth.breaks)) }
fun witnesses[q: Run, k: Claim]: set Point { k.(q.refuted) }
/* would this entry be on the list of a run of commit c that reads the ledger at t? */
pred lists[q: Run, k: Claim, c: Commit, t: Time] {
  k in (q.refuted).Point + q.missed and binds[q, k, c, t] and not excused[q, k, c]
  parted[k.(c.promise), k.(c.tasks), k.(c.accepts), k.(q.on.promise), k.(q.on.tasks), none]
    or some witnesses[q, k] - k.(c.accepts)
}
fact TheBook { all r: Run {
  r.(Book.asks) = replays[r]
  r.(Book.lists) = { q: Run, k: Claim | q -> k in stored[r.start] and lists[q, k, r.on, r.start] }
} }

/* ---- the runs ---- */
sig Good in Run {}
fact Verdicts { all r: Run {
  r.records.Ev in planned[r.on]
  r.again.Outcome in r.asked
  all k: Claim, w: Point | lone w.(k.(r.again))
  r in Good iff ((StopEnds in Rules.on implies r not in Stopped) and green[owed[r.on], planned[r.on], r.records, r.errs]
    and all k: Claim, w: k.(r.asked) | w.(k.(r.again)) = Holds)
} }
/* T6: what was delivered is so. Nothing is assumed about what is not delivered, or about two runs that differ. */
fact Engines { all r: Run, k: Claim | let bad = (k.(r.on.body)).((k.(r.on.promise).meaning).(Truth.breaks)) {
  all x: Task, e: x.(k.(r.records)) {
    e in Held implies e.base = x.engine and no e.cover & bad
    e in Refuted implies e.witness in bad
  }
  all w: k.(r.again).Outcome | w.(k.(r.again)) = Fails iff w in bad
} }

/* ---- the count: keys against the base, and the list ---- */
fun keysLost[c: Commit, s: Claim -> Ev, b: lone Run]: Kind -> Claim {
  KPromise -> { k: Claim | some b and k in lostPromises[c.promise, b.on.promise] }
  + KTasks -> { k: Claim | some b and k in lostTasks[c.promise, b.on.promise, c.tasks, b.on.tasks] }
  + KShown -> { k: Claim | some b and k in lostShown[c.promise, b.on.promise, s, lasting[b.records]] }
  + KRelaxation -> { k: Claim | some k.(c.relaxed) and (no b or k.(c.relaxed) != k.(b.on.relaxed)) }
}
fun againstOne[r, b: Run]: Kind -> Claim { keysLost[r.on, lasting[r.records], b] }
fun against[r: Run]: Kind -> Claim {
  { x: Kind, k: Claim | some b: r.bases | x -> k in againstOne[r, b] } + (no r.bases => keysLost[r.on, lasting[r.records], none] else none -> none) }
pred quiet[r: Run] { no r.against and no r.(Book.lists) }
fun acksOf[r: Run, t: Time]: set Ack { read.r & at.(prior[t]) }

/* ---- publication ---- */
abstract sig Rule4 {}
one sig FreshBook,      // no entry that binds the candidate was added since the run began
  FreshList,            // the same, for the entries that it would list or would have to run again
  LatestInLine,         // the bases are computed again at publication, and have to be the same
  LatestBehind,         // another reading: the latest release that the candidate has behind it
  FirstHasBase,         // the first release of a line is compared with the latest release of all
  Heads,                // it is also compared with each release behind it that no other release behind it has behind it
  AtAdmission,          // a counterexample is in the ledger when its record is admitted, and not when the run ends
  OneStep,              // the check and the publication are one step: nothing is admitted between them
  AfterEnd,             // a run is published after it has ended, and not while it runs
  StopEnds,             // a run that was stopped is not green, whatever its records say
  Once,                 // a commit that is released is not released again
  Onward,               // nor is one that a release has behind it: so releases come in the order of ancestry
  Tips,                 // no order of publication: the tips, by ancestry, of its line; for a new line the tips of all
  HeadLines,            // and the tips of the line of each tip among the releases behind it, where a commit joins two lines
  Rootless,             // a commit with no release behind it is compared with the tips of all as well, whatever line it names
  LineFits,             // the line that a run names is new, or the line of a tip among the releases behind it. Not needed beside HeadLines
  OwnersAck             // only the owner can acknowledge
  extends Rule4 {}
one sig Rules { on: set Rule4 }
fun latestInLine[r: Run, t: Time]: set Run { { p: released[t] - r | p.line = r.line and no o: released[t] - r | o.line = r.line and p.pub in prior[o.pub] } }
fun latestBehind[r: Run, t: Time]: set Run { { p: released[t] - r | p.on in r.on.*parents and no o: released[t] - r | o.on in r.on.*parents and p.pub in prior[o.pub] } }
fun latestOfAll[r: Run, t: Time]: set Run { { p: released[t] - r | no o: released[t] - r | p.pub in prior[o.pub] } }
fun behind[r: Run, t: Time]: set Run { { p: released[t] - r | p.on in r.on.*parents } }
fun heads[r: Run, t: Time]: set Run { { p: behind[r, t] | no o: behind[r, t] | p.on in o.on.^parents or (p.on = o.on and p.pub in prior[o.pub]) } }
/* the releases in a set that no other one in it has behind it */
fun tips[x: set Run]: set Run { { p: x | no o: x | p.on in o.on.^parents } }
fun inLine[r: Run, t: Time]: set Run { { p: released[t] - r | p.line = r.line } }
fun baseAt[r: Run, t: Time]: set Run { Tips in Rules.on => tips[inLine[r, t]]
    + ((no inLine[r, t] or (Rootless in Rules.on and no behind[r, t])) => tips[released[t] - r] else none) + (Heads in Rules.on => tips[behind[r, t]] else none)
    + (HeadLines in Rules.on => { p: released[t] - r | p.line in tips[behind[r, t]].line and no o: released[t] - r | o.line = p.line and p.on in o.on.^parents } else none)
  else byOrder[r, t] }
fun byOrder[r: Run, t: Time]: set Run {
  (LatestBehind in Rules.on => latestBehind[r, t]
    else ((no latestInLine[r, t] and FirstHasBase in Rules.on) => latestOfAll[r, t] else latestInLine[r, t]))
  + (Heads in Rules.on => heads[r, t] else none) }
fun added[r: Run, t: Time]: Run -> Claim { { q: Run, k: Claim | q -> k in stored[t] - stored[r.start] and binds[q, k, r.on, t] } }
fact Bases { all r: Run | r.bases = baseAt[r, r.start] }
fact Publications { all r: Run | some r.pub implies {
  r.tier = TierD and (r in Good or (no r.end & prior[r.chk] and AfterEnd not in Rules.on))
  Once in Rules.on implies no p: released[r.chk] - r | p.on = r.on
  Onward in Rules.on implies no p: released[r.chk] - r | r.on in p.on.*parents
  LineFits in Rules.on implies (no inLine[r, r.chk] or r.line in tips[behind[r, r.chk]].line)
  OneStep in Rules.on implies r.chk = r.pub
  quiet[r] or some acksOf[r, r.chk]
  FreshBook in Rules.on implies no added[r, r.chk]
  FreshList in Rules.on implies no q: Run, k: q.(added[r, r.chk]) |
    lists[q, k, r.on, r.chk] or (some k.(r.on.promise) and some witnesses[q, k] & k.(r.on.accepts))
  some (LatestInLine + LatestBehind) & Rules.on implies r.bases = baseAt[r, r.chk]
} }
fact Acks { OwnersAck in Rules.on implies Ack.by in Owner }

/* ---- what must not happen; said without the server's own list, base or book ---- */
/* The owner read, in time, a list with this entry, on a commit with the refuted code. */
pred wasRead[q: Run, k: Claim, r: Run] { some a: Ack | a.by = Owner and a.at in prior[r.pub] and q -> k in a.read.(Book.lists)
  and k.(a.read.on.body) = k.(q.on.body) }
pred silent[r: Run] { some r.pub and no r.against and no r.(Book.lists) }
/* A. Code that was refuted before the release, by any run that had ended, is released in silence. */
pred refutedReleased[q, r: Run, k: Claim] { silent[r] and k.(q.saw) in prior[r.pub] and some k.(q.refuted)
  some k.(q.on.body) and k.(r.on.body) = k.(q.on.body) and not wasRead[q, k, r] }
/* B. An obligation that was not seen met is dropped in silence. */
pred missedDropped[q, r: Run, k: Claim] { silent[r] and some q.end & prior[r.pub] and k in q.missed
  not (some k.(r.on.promise) and minLe[k.(q.on.promise).min, k.(r.on.promise).min] and k.(r.on.promise).meaning = k.(q.on.promise).meaning
    and k.(q.on.tasks) in k.(r.on.tasks))
  not some a: Ack | a.by = Owner and a.at in prior[r.pub] and q -> k in a.read.(Book.lists) }
/* C. The release before it in its line had a claim that this one has not, and no list of this release says so. */
pred lostSinceLast[p, r: Run, k: Claim] { some r.pub and some p.pub and p.line = r.line and p.pub in prior[r.pub]
  no o: pub.Time | o.line = r.line and p.pub in prior[o.pub] and o.pub in prior[r.pub]
  some k.(p.on.promise) and no k.(r.on.promise) and KPromise -> k not in r.against }
/* D. The same across lines, for the first release of a line. */
pred lostInNewLine[p, r: Run, k: Claim] { some r.pub and some p.pub and p.pub in prior[r.pub] and no line.(r.line) & pub.(prior[r.pub])
  no o: pub.Time | p.pub in prior[o.pub] and o.pub in prior[r.pub]
  some k.(p.on.promise) and no k.(r.on.promise) and KPromise -> k not in r.against }

/* E. Said of the tree and not of the line that the run names: a release behind this one, with no other release between
 * them, had a claim that this one has not, and no list says so. */
pred lostFromBehind[p, r: Run, k: Claim] { some r.pub and some p.pub and p.pub in prior[r.pub] and p.on in r.on.*parents
  no o: pub.Time | o.pub in prior[r.pub] and o.on in r.on.*parents and (p.on in o.on.^parents or (p.on = o.on and p.pub in prior[o.pub]))
  some k.(p.on.promise) and no k.(r.on.promise) and KPromise -> k not in r.against }
/* A and B again for a release that is not silent: its list, which the owner read, has to have this entry. */
pred refutedUnlisted[q, r: Run, k: Claim] { some r.pub and k.(q.saw) in prior[r.pub] and some k.(q.refuted)
  some k.(q.on.body) and k.(r.on.body) = k.(q.on.body) and not wasRead[q, k, r] and q -> k not in r.(Book.lists) }
pred missedUnlisted[q, r: Run, k: Claim] { some r.pub and some q.end & prior[r.pub] and k in q.missed and no k.(r.on.promise)
  not some a: Ack | a.by = Owner and a.at in prior[r.pub] and q -> k in a.read.(Book.lists) }

pred rules[x: set Rule4] { Rules.on = x }
fun chosen: set Rule4 { FreshBook + LatestInLine + FirstHasBase + AtAdmission + OneStep + AfterEnd + StopEnds + OwnersAck }

// ---- it is not empty
Two_releases: run { rules[chosen] and some disj p, r: Run | some p.pub and r.bases = p and some r.pub and quiet[r] and some r.records and some r.asked } for 3 but 4 Min, 8 Time, 2 Level
Requalified: run { rules[chosen] and some disj r, s: Run | r.on = s.on and r in Good and some r.added[Time] and no r.pub and some s.pub and some r.end and r.end in prior[s.start] } for 3 but 4 Min, 8 Time, 2 Level

// ---- the design as it is: what goes wrong without a rule of publication
Plain_refuted: run { rules[OwnersAck + OneStep + AfterEnd + StopEnds] and some q, r: Run, k: Claim | refutedReleased[q, r, k] } for 3 but 4 Min, 7 Time, 2 Level
Plain_missed: run { rules[OwnersAck + OneStep + AfterEnd + StopEnds] and some q, r: Run, k: Claim | missedDropped[q, r, k] } for 3 but 4 Min, 7 Time, 2 Level
Plain_lost: run { rules[OwnersAck + OneStep + AfterEnd + StopEnds] and some p, r: Run, k: Claim | lostSinceLast[p, r, k] } for 3 but 4 Min, 8 Time, 2 Level
Plain_new_line: run { rules[OwnersAck + OneStep + AfterEnd + StopEnds] and some p, r: Run, k: Claim | lostInNewLine[p, r, k] } for 3 but 4 Min, 7 Time, 2 Level

// ---- with the rules
Chosen_refuted: check { rules[chosen] implies no q, r: Run, k: Claim | refutedReleased[q, r, k] } for 3 but 4 Min, 8 Time, 2 Level
Chosen_missed: check { rules[chosen] implies no q, r: Run, k: Claim | missedDropped[q, r, k] } for 3 but 4 Min, 8 Time, 2 Level
Chosen_lost: check { rules[chosen] implies no p, r: Run, k: Claim | lostSinceLast[p, r, k] } for 3 but 4 Min, 9 Time, 2 Level
Chosen_new_line: check { rules[chosen] implies no p, r: Run, k: Claim | lostInNewLine[p, r, k] } for 3 but 4 Min, 9 Time, 2 Level

// ---- each rule left out, or read in another way
No_fresh: run { rules[chosen - FreshBook] and some q, r: Run, k: Claim | refutedReleased[q, r, k] or missedDropped[q, r, k] } for 3 but 4 Min, 8 Time, 2 Level
No_latest: run { rules[chosen - LatestInLine] and some p, r: Run, k: Claim | lostSinceLast[p, r, k] } for 3 but 4 Min, 9 Time, 2 Level
Behind_only: run { rules[chosen - LatestInLine + LatestBehind] and some p, r: Run, k: Claim | lostSinceLast[p, r, k] } for 3 but 4 Min, 9 Time, 2 Level
No_first: run { rules[chosen - FirstHasBase] and some p, r: Run, k: Claim | lostInNewLine[p, r, k] } for 3 but 4 Min, 8 Time, 2 Level
Anybody_acks: run { rules[chosen - OwnersAck] and some q, r: Run, k: Claim | refutedReleased[q, r, k] } for 3 but 4 Min, 9 Time, 2 Level
/* The narrower freshness: only entries that this candidate would list, or whose witness it would run again. */
Narrow_refuted: check { rules[chosen - FreshBook + FreshList] implies no q, r: Run, k: Claim | refutedReleased[q, r, k] } for 3 but 4 Min, 8 Time, 2 Level
Narrow_missed: check { rules[chosen - FreshBook + FreshList] implies no q, r: Run, k: Claim | missedDropped[q, r, k] } for 3 but 4 Min, 8 Time, 2 Level
/* What the wide one costs: a red that has nothing to do with the candidate stops its publication. */
Wide_blocks: run { rules[chosen - FreshBook + FreshList] and some r: Run | some r.pub and quiet[r] and some r.added[r.pub] } for 3 but 4 Min, 8 Time, 2 Level
/* The entry is written at the end of the run only: a run that has found a counterexample and goes on has none. */
In_flight: run { rules[small - AtAdmission] and some q, r: Run, k: Claim | refutedReleased[q, r, k] } for 3 but 4 Min, 8 Time, 2 Level
/* The record is admitted after the server has looked, and before the release is there. */
Two_steps: run { rules[small - OneStep] and some q, r: Run, k: Claim | refutedReleased[q, r, k] and some q.end and r.chk in prior[k.(q.saw)] } for 3 but 4 Min, 9 Time, 2 Level
/* What stays: a run that is stopped, or goes on, before any record: its code breaks the law and nothing says so. */
No_record: run { rules[small] and some q, r: Run, k: Claim | silent[r] and q.start in prior[r.pub] and no q.end and no q.records and some k.(q.on.promise)
  and no k.(r.on.promise) and some k.(q.on.body) and k.(r.on.body) = k.(q.on.body) } for 3 but 4 Min, 9 Time, 2 Level
/* If such a run is ended by the server, its obligation has an entry. */
No_record_ended: check { rules[small] implies no q, r: Run, k: Claim | silent[r] and some q.end & prior[r.pub] and no q.records and no q.again
  and k.(q.on.promise).min in Need and some k.(q.on.tasks) and no k.(r.on.promise) and no Ack } for 3 but 4 Min, 9 Time, 2 Level

// ---- round it
Chosen_unlisted: check { rules[chosen] implies no q, r: Run, k: Claim | refutedUnlisted[q, r, k] or (missedUnlisted[q, r, k] and q -> k not in r.(Book.lists)) } for 3 but 4 Min, 9 Time, 2 Level
/* The line is a word that the run gives. A commit that grew from one line is released on another one. */
Hop: run { rules[chosen] and some p, r: Run, k: Claim | lostFromBehind[p, r, k] and p.line != r.line } for 3 but 4 Min, 9 Time, 2 Level
Heads_behind: check { rules[chosen + Heads] implies no p, r: Run, k: Claim | lostFromBehind[p, r, k] } for 3 but 4 Min, 9 Time, 2 Level
Heads_lost: check { rules[chosen + Heads] implies no p, r: Run, k: Claim | lostSinceLast[p, r, k] or lostInNewLine[p, r, k] } for 3 but 4 Min, 9 Time, 2 Level
Heads_unlisted: check { rules[chosen + Heads] implies no q, r: Run, k: Claim | refutedUnlisted[q, r, k] or (missedUnlisted[q, r, k] and q -> k not in r.(Book.lists)) } for 3 but 4 Min, 9 Time, 2 Level
Heads_useful: run { rules[chosen + Heads] and some r: Run | some r.pub and quiet[r] and #r.bases = 2 and some r.records } for 3 but 4 Min, 9 Time, 2 Level
/* One more run and commit. */
Wide_refuted: check { rules[chosen + Heads] implies no q, r: Run, k: Claim | refutedReleased[q, r, k] or missedDropped[q, r, k] } for 3 but 4 Min, 4 Run, 4 Commit, 10 Time, 2 Level
Wide_lost: check { rules[chosen + Heads] implies no p, r: Run, k: Claim | lostSinceLast[p, r, k] or lostInNewLine[p, r, k] or lostFromBehind[p, r, k] } for 3 but 4 Min, 4 Run, 4 Commit, 11 Time, 2 Level
/* The smallest set that I found nothing against: the narrow freshness with the releases behind. */
fun small: set Rule4 { FreshList + LatestInLine + FirstHasBase + Heads + AtAdmission + OneStep + AfterEnd + StopEnds + OwnersAck }
Small_refuted: check { rules[small] implies no q, r: Run, k: Claim | refutedUnlisted[q, r, k] or refutedReleased[q, r, k] } for 3 but 4 Min, 9 Time, 2 Level
Small_missed: check { rules[small] implies no q, r: Run, k: Claim | missedDropped[q, r, k] or (missedUnlisted[q, r, k] and q -> k not in r.(Book.lists)) } for 3 but 4 Min, 9 Time, 2 Level
Small_lost: check { rules[small] implies no p, r: Run, k: Claim | lostSinceLast[p, r, k] or lostInNewLine[p, r, k] or lostFromBehind[p, r, k] } for 3 but 4 Min, 4 Run, 4 Commit, 11 Time, 2 Level
Small_wide: check { rules[small] implies no q, r: Run, k: Claim | refutedReleased[q, r, k] or missedDropped[q, r, k] } for 3 but 4 Min, 4 Run, 4 Commit, 10 Time, 2 Level
/* Is each rule of the small set needed? */
Small_no_line: run { rules[small - LatestInLine] and some p, r: Run, k: Claim | lostSinceLast[p, r, k] or lostInNewLine[p, r, k] or lostFromBehind[p, r, k] } for 3 but 4 Min, 9 Time, 2 Level
Small_no_first: run { rules[small - FirstHasBase] and some p, r: Run, k: Claim | lostInNewLine[p, r, k] } for 3 but 4 Min, 9 Time, 2 Level

// ---- what the third round could not say
/* A job is stopped and run again, with success: a history like any other. */
Retried: run { rules[small] and some q, r: Run, k: Claim | q in Stopped and some q.end and q.end in prior[r.start] and q.on = r.on and k in q.missed
  and no k.(q.records) and some k.(r.records) and some r.pub and quiet[r] } for 3 but 4 Min, 9 Time, 2 Level
First_of_all: run { rules[small] and some r: Run | some r.pub and no r.bases and quiet[r] and some r.records } for 3 but 4 Min, 8 Time, 2 Level
/* The base is not behind the commit: two lines that parted. */
Beside: run { rules[small] and some r, p: Run | some r.pub and p in r.bases and p.on not in r.on.*parents and r.on not in p.on.*parents and quiet[r] } for 3 but 4 Min, 9 Time, 2 Level
/* An obligation was not met, and its minimum is then made stronger: the promise is another one, and nothing is listed. */
Stronger: run { rules[small] and some q, r: Run, k: Claim | silent[r] and q -> k in stored[r.start] and k in q.missed
  and k.(r.on.promise).min != k.(q.on.promise).min and some k.(r.on.promise) } for 3 but 4 Min, 9 Time, 2 Level
/* It is then met at the old minimum too, so there is nothing to read. */
Stronger_is_met: check { rules[small] implies no q, r: Run, k: Claim | silent[r] and q -> k in stored[r.chk] and k in q.missed and no Ack
  and k.(q.on.promise).min in Need and (no k.(r.on.promise) or no e: k.(r.records)[Task] | meets[e, k.(q.on.promise).min]) } for 3 but 4 Min, 9 Time, 2 Level
/* Noise: a commit that is as its base in all that the server reads, with no new entry since the base, has an empty list. */
pred asBefore[c, b: Commit] { c.body = b.body and c.promise = b.promise and c.tasks = b.tasks and c.accepts = b.accepts and c.relaxed = b.relaxed }
No_noise: check { rules[small] implies no p, r: Run | p in r.bases and asBefore[r.on, p.on] and no stored[r.start] - stored[p.chk] and some r.(Book.lists) } for 3 but 4 Min, 9 Time, 2 Level
No_noise_wide: check { rules[small] implies no p, r: Run | p in r.bases and asBefore[r.on, p.on] and no stored[r.start] - stored[p.chk] and some r.(Book.lists) } for 3 but 4 Min, 4 Run, 4 Commit, 11 Time, 2 Level
/* and if anything of the entries is new, it can have one */
Noise_if_new: run { rules[small] and some p, r: Run | p in r.bases and asBefore[r.on, p.on] and some r.(Book.lists) } for 3 but 4 Min, 9 Time, 2 Level

// ---------------------------------------------------------------- the states of a run, and bases that do not depend on order
/* A release that is not from a run that ended green. */
pred notQualified[r: Run] { some r.pub and not (some r.end & prior[r.pub] and r not in Stopped
  and green[owed[r.on], planned[r.on], r.records, r.errs]) }
/* Lost without a word, said without an order of publication. A release p had a claim; r has not, and its count does not say
 * so; and no release that has p behind it let the claim go before, and said so. Where r owes an answer for p: */
pred gone[p, r: Run, k: Claim] { some r.pub and some p.pub and p.pub in prior[r.pub] and some k.(p.on.promise) and no k.(r.on.promise) and KPromise -> k not in r.against }
pred letGo[p, r: Run, k: Claim, x: set Run] { some o: x & pub.Time | o.pub in prior[r.pub] and p.on in o.on.^parents and no k.(o.on.promise) and KPromise -> k in o.against }
pred goneInLine[p, r: Run, k: Claim] { gone[p, r, k] and p.line = r.line and not letGo[p, r, k, line.(r.line)] }
pred goneBehind[p, r: Run, k: Claim] { gone[p, r, k] and p.on in r.on.*parents and not letGo[p, r, k, on.(r.on.*parents)] }
pred goneNewLine[p, r: Run, k: Claim] { gone[p, r, k] and no line.(r.line) & pub.(prior[r.pub]) and not letGo[p, r, k, Run] }
/* r grew from a release of the line of p, with no release between, whatever line it names */
pred goneGrown[p, r: Run, k: Claim] { gone[p, r, k] and not letGo[p, r, k, Run]
  and some h: pub.Time | h.line = p.line and h.pub in prior[r.pub] and h.on in r.on.^parents
    and no o: pub.Time | o.pub in prior[r.pub] and o.on in r.on.^parents and h.on in o.on.^parents }
/* r has no release behind it at all */
pred goneRootless[p, r: Run, k: Claim] { gone[p, r, k] and no o: pub.Time | o.pub in prior[r.pub] and o.on in r.on.*parents
  not letGo[p, r, k, Run] }
pred noBase[p, r: Run, k: Claim] { goneRootless[p, r, k] or goneInLine[p, r, k] or goneBehind[p, r, k] or goneNewLine[p, r, k] or goneGrown[p, r, k] }
fun tipped: set Rule4 { FreshList + LatestInLine + Heads + Tips + HeadLines + Rootless + Onward + AtAdmission + OneStep + AfterEnd + StopEnds + OwnersAck }

/* The three traces about states, each with one rule off */
State_before_end: run { rules[tipped - AfterEnd] and some r: Run | notQualified[r] and r.pub in prior[r.end] } for 3 but 4 Min, 9 Time, 2 Level
State_stopped: run { rules[tipped - StopEnds] and some r: Stopped | some r.pub } for 3 but 4 Min, 9 Time, 2 Level
State_twice: run { rules[tipped - Onward] and some disj p, r: Run | p.on = r.on and some p.pub and some r.pub } for 3 but 4 Min, 9 Time, 2 Level
State_all: check { rules[tipped] implies no r: Run | notQualified[r] or some p: Run - r | p.on = r.on and some p.pub and some r.pub } for 3 but 4 Min, 9 Time, 2 Level

/* The wording as it was accepted: a release that was built again is the latest of all, and a new line is counted against it. */
Rebuilt: run { rules[small] and some p, q, r, o: pub.Time, k: Claim | o.on = q.on and o != q and p.pub in prior[q.pub] and q.pub in prior[r.pub] and o.pub in prior[p.pub]
  and p.on not in q.on.*parents and goneNewLine[p, r, k] } for 2 but 3 Min, 4 Run, 4 Commit, 3 Line, 12 Time, 2 Level
/* And without anything built again: an older commit that is released late does the same. */
Late: run { rules[small + Once] and some p, r: Run, k: Claim | goneNewLine[p, r, k] } for 2 but 3 Min, 4 Run, 4 Commit, 3 Line, 12 Time, 2 Level
Late_line: run { rules[small + Once] and some p, r: Run, k: Claim | goneInLine[p, r, k] } for 2 but 3 Min, 4 Run, 4 Commit, 3 Line, 12 Time, 2 Level

/* By ancestry only */
Tips_all: check { rules[tipped] implies no p, r: Run, k: Claim | noBase[p, r, k] } for 2 but 3 Min, 4 Run, 4 Commit, 3 Line, 12 Time, 2 Level
Tips_rich: check { rules[tipped] implies no p, r: Run, k: Claim | noBase[p, r, k] } for 3 but 4 Min, 9 Time, 2 Level
Tips_five: check { rules[tipped] implies no p, r: Run, k: Claim | noBase[p, r, k] } for 2 but 3 Min, 5 Run, 5 Commit, 3 Line, 15 Time, 2 Level
Tips_ledger: check { rules[tipped] implies no q, r: Run, k: Claim | refutedReleased[q, r, k] or refutedUnlisted[q, r, k] or missedDropped[q, r, k] } for 3 but 4 Min, 9 Time, 2 Level
Tips_useful: run { rules[tipped] and some r: Run | some r.pub and quiet[r] and #r.bases = 2 and some r.records } for 2 but 3 Min, 4 Run, 4 Commit, 3 Line, 12 Time, 2 Level
Tips_new_line_quiet: run { rules[tipped] and some r: Run | some r.pub and quiet[r] and some r.bases and r.line not in r.bases.line } for 2 but 3 Min, 4 Run, 4 Commit, 3 Line, 12 Time, 2 Level

/* Each part taken out */
Tips_one_line: run { rules[tipped - HeadLines] and some p, r: Run, k: Claim | noBase[p, r, k] } for 2 but 3 Min, 4 Run, 4 Commit, 3 Line, 12 Time, 2 Level
Tips_only_once: run { rules[tipped - Onward + Once] and some p, r: Run, k: Claim | noBase[p, r, k] } for 2 but 3 Min, 4 Run, 4 Commit, 3 Line, 12 Time, 2 Level
Tips_no_heads: run { rules[tipped - Heads] and some p, r: Run, k: Claim | noBase[p, r, k] } for 2 but 3 Min, 4 Run, 4 Commit, 3 Line, 12 Time, 2 Level
Tips_no_root: run { rules[tipped - Rootless] and some p, r: Run, k: Claim | noBase[p, r, k] } for 2 but 3 Min, 4 Run, 4 Commit, 3 Line, 12 Time, 2 Level
Tips_no_recheck: run { rules[tipped - LatestInLine] and some p, r: Run, k: Claim | noBase[p, r, k] } for 2 but 3 Min, 4 Run, 4 Commit, 3 Line, 12 Time, 2 Level
Tips_not_onward: run { rules[tipped - Onward] and some p, r: Run, k: Claim | noBase[p, r, k] } for 2 but 3 Min, 4 Run, 4 Commit, 3 Line, 12 Time, 2 Level

/* The order does not matter: the same commit, on the same line, with the same commits released in the same lines */
fun places[r: Run]: Line -> Commit { { l: Line, c: Commit | some p: released[r.start] - r | p.line = l and p.on = c } }
pred sameReleases[r, s: Run] { r.on = s.on and r.line = s.line and places[r] = places[s] }
Order_free: check { rules[tipped - Onward] implies no r, s: Run | sameReleases[r, s] and r.bases.on != s.bases.on } for 2 but 3 Min, 4 Run, 4 Commit, 3 Line, 12 Time, 2 Level
Order_matters: run { rules[small] and some r, s: Run | sameReleases[r, s] and r.bases.on != s.bases.on } for 2 but 3 Min, 5 Run, 5 Commit, 3 Line, 15 Time, 2 Level
/* The first release of all is counted against nothing at all: what it relaxes is there to read. */
First_relaxed: check { rules[tipped] implies no r: Run, k: Claim | silent[r] and no r.bases and some k.(r.on.relaxed) } for 3 but 4 Min, 9 Time, 2 Level
