/*
 * The definitions of 3.0 that the other files of round 4 use: a relational copy, by hand, of `spec/3.0/lean/Spec3`
 * on `docs/v3-architecture` at `30a9845` (the same text at `5dfec48`). Definitions only. `correspondence/` computes the same small cases with the
 * Lean text and with this file and compares the answers.
 *
 * A coverage is a set of points; `Cov.all` is the set of all points, and `Beyond` is a point that no stated list has.
 * A job is a claim with a task. Hashes are atoms. Not copied: floors, admits, seconds, gates, budgets (P07Ratchet
 * `Kind`), the order of tiers, grants and keys of records, the time of a run.
 */
module Defs4
open util/ordering[Level] as level

sig Point {} one sig Beyond in Point {}
sig Asm {}
abstract sig Base {}
one sig Rule, Sampler, Explorer, Replayer, Verifier, Kernel extends Base {}

/* P06Interface `Ev`, `Cov` */
abstract sig Ev {}
sig Refuted extends Ev { witness: one Point }
sig Held extends Ev { cover: some Point, base: one Base, assumes: set Asm }
fact Canonical_Ev {
  all disj a, b: Refuted | a.witness != b.witness
  all disj a, b: Held | a.cover != b.cover or a.base != b.base or a.assumes != b.assumes
  all e: Held | Beyond in e.cover implies e.cover = Point
}
/* `evLe` */
pred evLe[a, b: Ev] {
  a in Refuted and b in Refuted implies a = b
  a in Held implies b in Held and a.cover in b.cover and a.base = b.base and b.assumes in a.assumes
}

/* `Min`, `meets`, `Min.le` */
abstract sig Min {}
one sig Waived, Structural extends Min {}
sig Need extends Min { owes: some Point, admits: set Base, allows: set Asm }
fact Canonical_Min {
  all disj a, b: Need | a.owes != b.owes or a.admits != b.admits or a.allows != b.allows
  all m: Need | Beyond in m.owes implies m.owes = Point
}
pred meets[e: Ev, m: Min] { e in Held and m in Need and m.owes in e.cover and e.base in m.admits and e.assumes in m.allows }
pred minLe[a, b: Min] {
  b = Waived implies a = Waived
  b = Structural implies a in Waived + Structural
  a in Need implies b in Need and a.owes in b.owes and b.admits in a.admits and b.allows in a.allows
}

/* `Purpose`, `Task`. A replay is of one input. */
sig Claim {}
abstract sig Purpose {} one sig Evidence, Fresh extends Purpose {} sig Replay extends Purpose { input: one Point }
sig Task { engine: one Base, purpose: one Purpose }

/* `refutes`, `sat`, `decided`, `concluded`, `agree`, `asked`, `judge`. `R` holds the admitted records, `J` the plan. */
sig Err {}
pred refutes[R: Claim -> Task -> Ev, c: Claim] { some c.R[Task] & Refuted }
pred sat[R: Claim -> Task -> Ev, c: Claim, m: Min] {
  not refutes[R, c]
  m in Need implies some e: c.R[Task] | meets[e, m]
}
pred decided[J: Claim -> Task, R: Claim -> Task -> Ev, c: Claim] { all t: c.J | one t.(c.R) }
pred green[obs: Claim -> Min, J: Claim -> Task, R: Claim -> Task -> Ev, X: set Err] {
  no X
  all c: Claim, t: c.J | some t.(c.R)
  all c: Claim, t: Task | lone t.(c.R)
  some Claim.obs - Waived
  all c: Claim, m: c.obs | sat[R, c, m]
}
/* `failures`: the counterexamples of a claim that is owed, and the claims without one that were not seen met */
fun refutations[obs: Claim -> Min, R: Claim -> Task -> Ev]: Claim -> Point {
  { c: Claim, w: Point | some c.obs and some e: c.R[Task] & Refuted | e.witness = w } }
fun unmet[obs: Claim -> Min, J: Claim -> Task, R: Claim -> Task -> Ev]: set Claim {
  { c: Claim | not refutes[R, c] and some m: c.obs | not (sat[R, c, m] and decided[J, R, c]) } }
/* `unchecked` */
fun unchecked[functions: set univ, about: Claim -> univ, obs: Claim -> Min]: set univ {
  { f: functions | all c: about.f | c.obs in Waived } }

/* P07Ratchet `Promise`, `AtLeast`, `Tight`, `lasting`. Bounds are three sizes. */
sig Hash {}
sig Level {}
sig Promise { meaning, domain, generator: one Hash, min: one Min, names, commands, depth: one Level }
pred promiseAtLeast[c, b: Promise] {
  c.meaning = b.meaning and c.domain = b.domain and c.generator = b.generator and minLe[b.min, c.min]
  lte[b.names, c.names] and lte[b.commands, c.commands] and lte[b.depth, c.depth]
}
fun lasting[R: Claim -> Task -> Ev]: Claim -> Ev { { c: Claim, e: Ev | some t: purpose.Evidence | t -> e in c.R } }
abstract sig Kind {} one sig KPromise, KTasks, KShown, KFixed, KRelaxation extends Kind {}
/* `countedWith mark`: the keys of each kind that are looser or incomparable. A claim with a promise has an entry for its
 * tasks as well, and, where the commit was qualified, one for what was shown. */
fun lostPromises[c, b: Claim -> Promise]: set Claim {
  { k: b.Promise | no k.c or not promiseAtLeast[k.c, k.b] } }
fun lostTasks[c, b: Claim -> Promise, ct, bt: Claim -> Task]: set Claim {
  { k: b.Promise | no k.c or k.bt not in k.ct } }
fun lostShown[c, b: Claim -> Promise, cs, bs: Claim -> Ev]: set Claim {
  { k: b.Promise | no k.c or some e: k.bs | no f: k.cs | evLe[e, f] } }
fun lostFixed[c, b: univ -> Hash]: set univ { { x: b.Hash | x.c != x.b } }
fun newRelaxations[c, b: univ -> Hash]: set univ { { x: c.Hash | x.c != x.b } }
fun lost[cp, bp: Claim -> Promise, ct, bt: Claim -> Task, cr, br: Claim -> Task -> Ev, cf, bf, cx, bx: Claim -> Hash]: Kind -> Claim {
  KPromise -> lostPromises[cp, bp] + KTasks -> lostTasks[cp, bp, ct, bt] + KShown -> lostShown[cp, bp, lasting[cr], lasting[br]]
  + KFixed -> lostFixed[cf, bf] + KRelaxation -> newRelaxations[cx, bx]
}

/* P07Ledger `parted`, `settled`. `w` is the witness of a refutation; no `w` is an entry that was not met. */
pred parted[cp: lone Promise, ct: set Task, accepts: set Point, ep: one Promise, et: set Task, w: lone Point] {
  no cp or not promiseAtLeast[cp, ep] or et not in ct or w not in accepts }
pred settled[ack, ackCode, candidateCode, entryCode: set univ] { some ack and settledBy[ackCode, candidateCode, entryCode] }
pred onList[isSettled: set univ, cp: lone Promise, ct: set Task, accepts: set Point, ep: one Promise, et: set Task, w: lone Point, passesOld: set univ] {
  no isSettled and parted[cp, ct, accepts, ep, et, w] and not (some w and some passesOld) }
/* `replays`, for one entry */
pred replayed[isSettled: set univ, cp: lone Promise, accepts: set Point, w: lone Point] { no isSettled and some cp and some w and w in accepts }
pred settledBy[ackCode, candidateCode, entryCode: set univ] { candidateCode = entryCode implies ackCode = entryCode }
