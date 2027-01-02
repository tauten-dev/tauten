/*
 * The definitions of 3.0 after its rewrite against checks: a relational copy of `spec/3.0/lean/Spec3`
 * (branch `docs/v3-architecture` at `aa6f635`). Each block names the Lean definition it mirrors.
 * Definitions only: there is no fact here about tauten, the agent or the server.
 *
 * Numbers of the Lean text are atoms here. A coverage is a set of points. `Cov.all` is the set of all
 * points, and `Beyond` is a point that no stated list of points contains: so a list, however long, is
 * never `all`, as in `covLe`.
 */
module Judge3

sig Point {} one sig Beyond in Point {}
sig Asm {}                                       // assumptions, an `FSet`
abstract sig Base {}                             // P06Interface `Base`
one sig Rule, Sampler, Explorer, Replayer, Verifier, Kernel extends Base {}

/* `Ev`, and `Cov` inside it: the set is never empty. */
abstract sig Ev {}
sig Refuted extends Ev { witness: one Point }
sig Held extends Ev { cover: some Point, base: one Base, assumes: set Asm }
fact Canonical_Ev {
  all disj a, b: Refuted | a.witness != b.witness
  all disj a, b: Held | a.cover != b.cover or a.base != b.base or a.assumes != b.assumes
  all e: Held | Beyond in e.cover implies e.cover = Point
}
/* `evLe`, for two that held or one refuted below; `a` at most `b`. */
pred evLe[a, b: Ev] {
  a in Refuted and b in Refuted implies a = b
  a in Held implies b in Held and a.cover in b.cover and a.base = b.base and b.assumes in a.assumes
}

/* `Min` and `Strength.admits`. */
abstract sig Min {}
one sig Waived, Structural extends Min {}
sig Need extends Min { owes: some Point, admits: set Base, allows: set Asm }
fact Canonical_Min {
  all disj a, b: Need | a.owes != b.owes or a.admits != b.admits or a.allows != b.allows
  all m: Need | (Beyond in m.owes implies m.owes = Point)
    and m.admits in Sampler + Explorer + Replayer + Verifier + Kernel
}
/* `meets` */
pred meets[e: Ev, m: Min] { e in Held and m in Need and m.owes in e.cover and e.base in m.admits and e.assumes in m.allows }
/* `Min.le` */
pred minLe[a, b: Min] {
  b = Waived implies a = Waived
  b = Structural implies a in Waived + Structural
  a in Need implies b in Need and a.owes in b.owes and b.admits in a.admits and b.allows in a.allows
}

/* `Task`, `Job`: a job is its claim and its task, and the draw is a part of it. */
sig Claim {}
abstract sig Purpose {} one sig Evidence, Fresh extends Purpose {}
sig Draw {}
sig Task { engine: one Base, purpose: one Purpose }      // issuer and configuration are the atom
sig Job { claim: one Claim, task: one Task, draw: one Draw }
fact Fresh_samples { engine.Base & purpose.Fresh in engine.Sampler }   // page 12.1: new samples
fact Canonical_Job { all disj a, b: Job | a.claim != b.claim or a.task != b.task or a.draw != b.draw }

/* `refutes`, `Sat`, `Green` (P06Verdict, `judge_spec`: the judge is this). `R` holds the admitted records. */
sig Err {}
pred refutedIn[R: Job -> Ev, c: Claim] { some claim.c.R & Refuted }
pred sat[R: Job -> Ev, c: Claim, m: Min] {
  not refutedIn[R, c]
  m in Waived + Structural or some e: claim.c.R | meets[e, m]
}
pred concluded[J: set Job, R: Job -> Ev] { all j: J | some j.R }
pred agree[R: Job -> Ev] { all j: Job | lone j.R }
pred askedFor[obs: Claim -> Min] { some Claim.obs - Waived }
pred green[obs: Claim -> Min, J: set Job, R: Job -> Ev, X: set Err] {
  no X and concluded[J, R] and agree[R] and askedFor[obs] and all c: Claim, m: c.obs | sat[R, c, m]
}

/* The eight ways (P10Omission `Way.Taken`), from run a to run b. */
abstract sig Way {}
one sig ErrorGone, FirstDemand, JobConcluded, JobRemoved, ConflictGone, Lowered, RefutationGone, RecordAdded extends Way {}
fun taken[oa, ob: Claim -> Min, ja, jb: set Job, ra, rb: Job -> Ev, xa, xb: set Err]: set Way {
  { w: ErrorGone | some xa and no xb } +
  { w: FirstDemand | not askedFor[oa] and askedFor[ob] } +
  { w: JobConcluded | some j: ja | no j.ra and some j.rb } +
  { w: JobRemoved | some j: ja - jb | no j.ra } +
  { w: ConflictGone | some j: Job | not lone j.ra and some j.ra - j.rb } +
  { w: Lowered | some c: Claim, m: c.oa | not sat[ra, c, m] and no n: c.ob | minLe[m, n] } +
  { w: RefutationGone | some c: oa.Min, j: claim.c | some (j.ra & Refuted) - j.rb } +
  { w: RecordAdded | some c: Claim, m: c.oa | not sat[ra, c, m] and some j: claim.c | some j.rb - j.ra }
}
