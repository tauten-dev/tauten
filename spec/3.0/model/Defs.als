/*
 * The definitions of `../lean/Spec3` that the server needs, copied by hand as relations: evidence, minimums, the judge,
 * what a run did not see met, the manifest and its marks, and the entry of the ledger. Definitions only. `correspond.py`
 * computes the same small cases with the Lean text and with this file, and compares the answers.
 *
 * A coverage is a set of points; `Cov.all` is the set of all points, and `Beyond` is a point that no stated list has.
 * A job is a claim with a task. Hashes are atoms. Not copied: the kinds floor, admits, seconds and budget of the manifest.
 */
module Defs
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
sig Engine {}
sig Task { engine: one Engine, purpose: one Purpose }

/* P12Cache: the tiers that the server runs, and the roles of a claim: at which tier which engine is asked, and what for */
abstract sig Tier {} one sig TierC, TierD extends Tier {}
fun upTo: Tier -> Tier { TierC -> TierC + TierD -> Tier }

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
/* `failures`: the counterexamples of a claim that is owed; the jobs about it that are not answered; and where there is
 * neither, that the minimum was not met */
fun refutations[obs: Claim -> Min, R: Claim -> Task -> Ev]: Claim -> Point {
  { c: Claim, w: Point | some c.obs and some e: c.R[Task] & Refuted | e.witness = w } }
fun unanswered[obs: Claim -> Min, J: Claim -> Task, R: Claim -> Task -> Ev]: Claim -> Task {
  { c: Claim, t: Task | some c.obs and t in c.J and not one t.(c.R) } }
fun unmet[obs: Claim -> Min, J: Claim -> Task, R: Claim -> Task -> Ev]: set Claim {
  { c: Claim | not refutes[R, c] and decided[J, R, c] and some m: c.obs | not sat[R, c, m] } }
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
fun lostTasks[c, b: Claim -> Promise, ct, bt: Claim -> Tier -> Engine -> Purpose]: set Claim {
  { k: b.Promise | no k.c or k.bt not in k.ct } }
fun lostShown[c, b: Claim -> Promise, cs, bs: Claim -> Ev]: set Claim {
  { k: b.Promise | no k.c or some e: k.bs | no f: k.cs | evLe[e, f] } }
fun lostFixed[c, b: univ -> Hash]: set univ { { x: b.Hash | x.c != x.b } }
fun newRelaxations[c, b: univ -> Hash]: set univ { { x: c.Hash | x.c != x.b } }
fun lost[cp, bp: Claim -> Promise, ct, bt: Claim -> Tier -> Engine -> Purpose, cr, br: Claim -> Task -> Ev, cf, bf, cx, bx: Claim -> Hash]: Kind -> Claim {
  KPromise -> lostPromises[cp, bp] + KTasks -> lostTasks[cp, bp, ct, bt] + KShown -> lostShown[cp, bp, lasting[cr], lasting[br]]
  + KFixed -> lostFixed[cf, bf] + KRelaxation -> newRelaxations[cx, bx]
}

/* P07Server `parted`, `settled`, `excused`, `Book.listed`, `Book.replays`, for one entry. `refuted` is the witness of a
 * counterexample, and `unresolved` of one that did not fail again; an entry that was not met for another reason has neither. */
pred parted[cp: lone Promise, ct: Tier -> Engine -> Purpose, accepts: set Point, ep: one Promise, et: Tier -> Engine -> Purpose, refuted, unresolved: lone Point] {
  no cp or not promiseAtLeast[cp, ep] or et not in ct or refuted not in accepts or some unresolved }
pred settledBy[ackCode, candidateCode, entryCode: set univ] { candidateCode = entryCode implies ackCode = entryCode }
pred settled[ack, ackCode, candidateCode, entryCode: set univ] { some ack and settledBy[ackCode, candidateCode, entryCode] }
pred excused[refuted: lone Point, passesOld: set univ] { some refuted and some passesOld }
pred onList[isSettled: set univ, cp: lone Promise, ct: Tier -> Engine -> Purpose, accepts: set Point, ep: one Promise, et: Tier -> Engine -> Purpose, refuted, unresolved: lone Point, passesOld: set univ] {
  no isSettled and parted[cp, ct, accepts, ep, et, refuted, unresolved] and not excused[refuted, passesOld] }
pred replayed[isSettled: set univ, cp: lone Promise, accepts: set Point, refuted: lone Point] {
  no isSettled and some cp and some refuted and refuted in accepts }
