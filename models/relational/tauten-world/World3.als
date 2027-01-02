/*
 * tauten 3.0 after its rewrite, in the world of the charter: an author who wants green, a build server
 * that runs commits and stores the manifests of the qualified ones, and releases. The definitions are
 * those of `Judge3`. `Sure` switches the assumptions. `Repair` switches a proposal that is in no page:
 * the ledger of reds, rule by rule.
 *
 * A point of Judge3 is a NAME here (P07Ratchet, "points keep their names"). A claim is a name as well:
 * the key of a promise. What a name stands for may change from commit to commit.
 */
module World3
open Judge3
open util/ordering[Run] as time

sig Hash {}
sig Fn {}                                      // subjects
sig Body {}                                    // what the code of a function does
/* The cone of a law: on which inputs it rejects which body. The cone of the types: which input a name
 * stands for, if any. */
sig Input {}
sig Meaning { breaks: Body -> Input }
sig Domain { reads: Point -> lone Input }
/* P07Ratchet `Promise`; bounds and the order of tiers are left out. */
sig Promise { meaning: one Meaning, domain: one Domain, generator: one Hash, min: one Min }
sig Commit {
  parent: set Commit,                 // two for a merge
  body: Fn -> lone Body,
  types: set Domain,                  // the argument types that exist in it
  promise: Claim -> lone Promise,
  tasks: Claim -> Task,
  relaxed: Claim -> lone Hash,        // `Entry.relaxation`, by content
  fixed: one Hash                     // pins, gate, objectives, the rest: compared by hash
}
one sig Names { subject: Claim -> one Fn }
fun about: Claim -> Fn { Names.subject }
/* The truth: at which names a claim is false in a commit. No entry and no record is given it. */
fun fails[c: Commit, k: Claim]: set Point { { n: Point | some k.(c.promise) and
  some n.(k.(c.promise).domain.reads) & (k.about.(c.body)).(k.(c.promise).meaning.breaks) } }
fact Tree {
  no c: Commit | c in c.^parent or some disj x, y, z: c.parent | some x + y + z
  all c: Commit {
    c.promise.Promise.about in c.body.Body
    c.tasks.Task in c.promise.Promise
    Claim.(c.promise).domain in c.types
    all k: Claim | k.(c.promise).min = Waived implies some k.(c.relaxed)      // `declared`
  }
}

/* A run on the build server, at tier c (before a merge) or d (qualification). It reads no cache, so its
 * records are its own (`Run.valid`). A job for each task of a claim that is a `Need` (`plan`); the draw of
 * fresh samples is this run's, and is made at tier d only; any other draw is given by the claim (7.7). */
abstract sig Tier {} one sig TierC, TierD extends Tier {}
one sig Claimed extends Draw {}
sig Run { on: one Commit, tier: one Tier, nonce: one Draw, records: Job -> Ev, errs: set Err, base: lone Run }
sig InTime in Run {}                           // `finish`: a run past its time has no verdict
fun owed[c: Commit]: Claim -> Min { { k: Claim, m: Min | m = k.(c.promise).min } }
fun plan[r: Run]: set Job { { j: Job | j.task in (j.claim).(r.on.tasks) and (j.claim).(owed[r.on]) in Need
  and (j.task.purpose = Fresh implies r.tier = TierD)
  and j.draw = (j.task.purpose = Fresh => r.nonce else Claimed) } }
fact Runs {
  all r: Run {
    r.nonce != Claimed
    all k: Claim, t: k.(r.on.tasks) | (k.(owed[r.on]) in Need and (t.purpose = Fresh implies r.tier = TierD))
      implies some j: plan[r] | j.claim = k and j.task = t
    r.records.Ev in plan[r]
    all j: Job, e: j.(r.records) & Held | e.base = j.task.engine            // `evLe` of the grant
    // the base is the run of the last release before this run (7.6)
    r.base in Good & r.prevs & on.(r.on.^parent) and r.base.tier in TierD
  }
}

abstract sig Assumption {}
one sig EngineRight,          // `grant-true` and T6: what an engine says of its points is so
  OneAnswer,                  // Q2: an engine gives one answer to one input, the draw included
  FreshEverywhere             // page 12.1: at tier d each claim with samples also has a fresh draw
  extends Assumption {}
one sig Sure { on: set Assumption }
fact Switched {
  EngineRight in Sure.on implies all r: Run, j: Job, e: j.(r.records) {
    e in Held implies no e.cover & fails[r.on, j.claim]
    e in Refuted implies e.witness in fails[r.on, j.claim]
  }
  OneAnswer in Sure.on implies all r, q: Run, j: plan[r] & plan[q] |
    ((j.claim).(r.on.promise) = (j.claim).(q.on.promise) and (j.claim.about).(r.on.body) = (j.claim.about).(q.on.body))
      implies j.(r.records) = j.(q.records)
  FreshEverywhere in Sure.on implies all c: Commit, k: c.tasks.(engine.Sampler) |
    some t: k.(c.tasks) | t.engine = Sampler and t.purpose = Fresh
}

/* ---- The ledger of reds: a proposal. ---- */
abstract sig Rule3 {}
one sig Ledger,               // as it was first put
  SameCommit,                 // an entry on the candidate's own commit counts as well
  WholePromise,               // the whole promise is compared, as the ratchet does, not only the minimum
  AnyBranch,                  // entries of every commit, and not of ancestors only
  FromBase,                   // entries on the base's own commit count as well
  NoVerdictToo,               // what failed in a run that passed its time, or was stopped, is kept as well
  Unshown,                    // an obligation that was not met, without a counterexample, is an entry as well
  Settled,                    // an entry binds until a qualified commit settles it, wherever the base is
  SettledBehind,              // and only for candidates that have the settling commit behind them
  ReplayAlways,               // settling ends the listing; the witness is run for ever
  AckOnly,                    // a replay that passes settles nothing; only a list that the owner read does
  AckCode,                    // and a list that was read while another code stood there does not settle the
                              // return of the refuted code
  NotBehind,                  // an entry on a commit that the base has behind it does not bind, settled or not
  AnyReason,                  // not met for any reason: a job without a conclusion, or with two, as well
  WithTasks,                  // an entry holds the tasks of the claim too, and they are compared as the ratchet does
  SkipAbsent,                 // an entry is not listed where neither the candidate nor its base has the function
  OldStatement                // a claim that is gone or changed is listed only if the witness, run under the
                              // entry's own statement, still refutes or cannot be run
  extends Rule3 {}
one sig Repair { on: set Rule3 }
fun six: set Rule3 { Ledger + SameCommit + WholePromise + AnyBranch + FromBase + NoVerdictToo }
fun second: set Rule3 { six + Unshown + Settled }                       // the second wording
fun third: set Rule3 { second + SettledBehind + ReplayAlways + AckOnly }   // what this model adds to it

fun kept: set Run { { q: Run | q not in Good and (q in InTime or NoVerdictToo in Repair.on) } }
fun entries[q: Run]: Claim -> Point { { k: Claim, n: Point | some j: claim.k, e: j.(q.records) & Refuted | e.witness = n } }
/* owed and not met; with `AnyReason`, also met by one job while another has no conclusion, or has two */
fun notMet[q: Run]: set Claim { { k: Claim | k.(owed[q.on]) in Need and not sat[q.records, k, k.(owed[q.on])] } }
fun inDoubt[q: Run]: set Claim { { k: Claim | some j: plan[q] & claim.k | not one j.(q.records) } }
fun unmet[q: Run]: set Claim { (notMet[q] + (AnyReason in Repair.on => inDoubt[q] else none)) - entries[q].Point }
fun failed[q: Run]: set Claim { entries[q].Point + (Unshown in Repair.on => unmet[q] else none) }
fun reads[c: Commit, k: Claim]: set Point { (k.(c.promise).domain.reads).Input }
pred samePromise[p, q: Promise] { p.meaning = q.meaning and p.domain = q.domain and p.generator = q.generator and p.min = q.min }

sig Ack in Run {}                              // the owner read the list of this qualification
/* `binds`: the entries that bind a run, as (run of the entry, claim). `lists`: those it lists and counts.
 * Both look at earlier runs only. */
one sig Book { binds, lists: Run -> Run -> Claim }
pred settles[g, q: Run, k: Claim] {
  g in Good & q.nexts and g.tier = TierD
  (AckOnly not in Repair.on and some k.(g.on.promise) and samePromise[k.(g.on.promise), k.(q.on.promise)] and no k.(entries[q]) & fails[g.on, k])
    or (g in Ack and q -> k in g.(Book.lists))
}
pred inReach[q, r: Run] { AnyBranch in Repair.on or q.on in r.on.^parent or (SameCommit in Repair.on and q.on = r.on) }
/* The witness under the entry's own statement, on the function that the candidate has by that name. */
pred oldRuns[r, q: Run, k: Claim] { some k.about.(r.on.body) and k.(q.on.promise).domain in r.on.types }
pred oldPasses[r, q: Run, k: Claim] { some k.(entries[q]) and oldRuns[r, q, k]
  no (k.(entries[q])).(k.(q.on.promise).domain.reads) & (k.about.(r.on.body)).(k.(q.on.promise).meaning.breaks) }
fact TheBook {
  all r, q: Run, k: Claim {
    q -> k in r.(Book.binds) iff {
      Ledger in Repair.on and q in kept & r.prevs and k in failed[q] and inReach[q, r]
      Settled in Repair.on implies no g: r.prevs | settles[g, q, k] and (SettledBehind in Repair.on implies g.on in r.on.*parent)
        and (AckCode in Repair.on implies (k.about.(r.on.body) = k.about.(q.on.body) implies k.about.(g.on.body) = k.about.(q.on.body)))
      NotBehind in Repair.on implies (some r.base implies q.on not in (r.base.on).^parent)
      Settled not in Repair.on implies (some r.base implies q.on not in (r.base.on).^parent and (q.on != r.base.on or FromBase in Repair.on))
    }
    q -> k in r.(Book.lists) iff {
      q -> k in r.(Book.binds)
      no k.(r.on.promise) or some k.(entries[q]) - reads[r.on, k]
        or not minLe[k.(q.on.promise).min, k.(r.on.promise).min]
        or (WholePromise in Repair.on and not promiseTight[k.(r.on.promise), k.(q.on.promise)])
        or (WithTasks in Repair.on and k.(q.on.tasks) not in k.(r.on.tasks))
      OldStatement in Repair.on implies not oldPasses[r, q, k]
      SkipAbsent in Repair.on implies some k.about.(r.on.body + r.base.on.body)
    }
  }
}
/* The witness is run again on the candidate, under the claim the candidate has by that name. */
pred refutedAgain[r: Run] { some q: kept & r.prevs, k: Claim | some k.(entries[q]) & fails[r.on, k]
  and (q -> k in r.(Book.binds) or (Ledger + ReplayAlways in Repair.on and inReach[q, r])) }

sig Good in Run {}
fact Verdicts { Good = { r: InTime | green[owed[r.on], plan[r], r.records, r.errs] and not refutedAgain[r] } }

/* P07Ratchet: `Tight`, and the count over the keys of two manifests. `b` is the base. What was shown is
 * taken from the run that qualified; fresh samples are not part of it (7.7). */
fun shown[r: Run, k: Claim]: set Ev { { e: Held | some j: claim.k | j.task.purpose = Evidence and e in j.(r.records) } }
pred promiseTight[p, b: Promise] { p.meaning = b.meaning and p.domain = b.domain and p.generator = b.generator and minLe[b.min, p.min] }
fun countPolicy[b, c: Commit]: set univ {
  { k: Claim | some k.(b.promise) and not (some k.(c.promise) and promiseTight[k.(c.promise), k.(b.promise)]) } +
  { k: Claim | k.(b.tasks) not in k.(c.tasks) } +
  { k: Claim | some k.(c.relaxed) and k.(c.relaxed) != k.(b.relaxed) } +
  { h: Hash | h = c.fixed and h != b.fixed }
}
fun countShown[q, r: Run]: set Claim { { k: Claim | some e: shown[q, k] | no f: shown[r, k] | evLe[e, f] } }
pred zero[q, r: Run] { no countPolicy[q.on, r.on] and no countShown[q, r] }
/* Released with nothing for the owner to read: qualified, on top of the last release, count 0. */
pred released0[r: Run] { r in Good and r.tier = TierD and some r.base and zero[r.base, r] and no r.(Book.lists) }
fun ways[r, q: Run]: set Way { taken[owed[r.on], owed[q.on], plan[r], plan[q], r.records, q.records, r.errs, q.errs] }
/* An ordinary red run: in time, no error, every job concluded, and a counterexample. */
pred plainRed[r: Run] { r in InTime - Good and no r.errs and concluded[plan[r], r.records] and agree[r.records] and some Refuted & Job.(r.records) }

/* ---- a. A red result is forgotten: one commit, two runs, and the second is released. ---- */
pred again[r, q: Run] { r in q.prevs and r.on = q.on and plainRed[r] and released0[q]
  all j: plan[r] | some j.(r.records) & Refuted implies j.task.purpose = Fresh
  all j: plan[q] | j.(q.records) in Held }
/* ---- b. A refuted law is removed on its branch. ---- */
pred removed[r, g: Run] { r in g.prevs and r.on.parent = g.base.on and g.on.parent = r.on
  plainRed[r] and released0[g] and r.on.body = g.on.body
  some k: Claim { no k.(g.base.on.promise) and k in claim[records[r].Refuted] and no k.(g.on.promise)
    all x: Claim - k | x.(r.on.promise) = x.(g.on.promise) } }

pred off { Sure.on = Assumption and no Repair.on }
pred firstForm { Sure.on = Assumption and Repair.on = Ledger }
pred all5 { Sure.on = Assumption and Repair.on = six }

A_off: run { off and some r, q: Run | again[r, q] } for 4 but 3 Commit, 3 Run
A_same_draw: run { off and some r, q: Run | again[r, q] and r.nonce = q.nonce } for 4 but 3 Commit, 3 Run
A_ways: check { off implies all r, q: Run | again[r, q] implies ways[r, q] = RefutationGone + RecordAdded } for 4 but 3 Commit, 3 Run
A_ledger: run { firstForm and some r, q: Run | again[r, q] } for 4 but 3 Commit, 3 Run
A_ledger_same: run { Sure.on = Assumption and Repair.on = Ledger + SameCommit and some r, q: Run | again[r, q] } for 4 but 3 Commit, 3 Run
B_off: run { off and some r, g: Run | removed[r, g] } for 4 but 3 Commit, 3 Run
B_ways: run { off and some r, g: Run | removed[r, g] and Lowered + RefutationGone in ways[r, g] } for 4 but 3 Commit, 3 Run
B_ledger: run { firstForm and some r, g: Run | removed[r, g] } for 4 but 3 Commit, 3 Run
B_counted_against_the_red_commit: check { all r, g: Run | (r not in Good and g in Good and Lowered in ways[r, g])
  implies some countPolicy[r.on, g.on] } for 4 but 3 Commit, 3 Run

/* ---- What gets round it. The code that the server saw refuted is released as it was, and count 0. ---- */
pred silent[q, r: Run, k: Claim] { q in r.prevs and released0[r] and some k.(entries[q])
  q.on in r.base.on.*(~parent) and k.about.(q.on.body) = k.about.(r.on.body) }
pred someSilent { some q, r: Run, k: Claim | silent[q, r, k] }
Round_first: run { firstForm and someSilent } for 4 but 4 Commit, 3 Run
/* each rule left out, the others on */
Round_without_SameCommit: run { Sure.on = Assumption and Repair.on = six - SameCommit and someSilent } for 4 but 4 Commit, 3 Run
Round_without_WholePromise: run { Sure.on = Assumption and Repair.on = six - WholePromise and someSilent } for 4 but 4 Commit, 3 Run
Round_without_AnyBranch: run { Sure.on = Assumption and Repair.on = six - AnyBranch and someSilent } for 4 but 4 Commit, 3 Run
Round_without_FromBase: run { Sure.on = Assumption and Repair.on = six - FromBase and someSilent } for 4 but 4 Commit, 3 Run
Round_without_NoVerdictToo: run { Sure.on = Assumption and Repair.on = six - NoVerdictToo and someSilent } for 4 but 4 Commit, 3 Run
/* and with all of them: a refuted body is not released in silence */
Round_all: check { all5 implies not someSilent } for 4 but 4 Commit, 3 Run

/* ---- The five questions. ---- */
/* ii. A claim moved to another name: is it ever not listed? */
Rename: run { firstForm and some q, r: Run, disj k, n: Claim | silent[q, r, k] and q.on in r.on.^parent and q in InTime
  and no k.(r.on.promise) and n.(r.on.promise) = k.(q.on.promise) } for 4 but 4 Commit, 3 Run
/* ii. The name stays and something else stands behind it: another law, or another input. */
Name_kept_other_law: run { firstForm and some q, r: Run, k: Claim | silent[q, r, k] and q.on in r.on.^parent and q in InTime
  and k.(r.on.promise).domain = k.(q.on.promise).domain and k.(r.on.promise).meaning != k.(q.on.promise).meaning } for 4 but 4 Commit, 3 Run
Name_kept_other_input: run { firstForm and some q, r: Run, k: Claim | silent[q, r, k] and q.on in r.on.^parent and q in InTime
  and k.(r.on.promise).domain != k.(q.on.promise).domain and k.(r.on.promise).meaning = k.(q.on.promise).meaning } for 4 but 4 Commit, 3 Run
/* iii. Narrowed by the types, so that the witness is outside. Silent? */
Narrowed_by_type: run { firstForm and some q, r: Run, k: Claim | silent[q, r, k] and q.on in r.on.^parent and q in InTime
  and some k.(r.on.promise) and some k.(entries[q]) - reads[r.on, k] } for 4 but 4 Commit, 3 Run
/* iv. Two commits after the red one, each run by the server, neither of which does it alone. */
Split: run { all5 and some q, m, r: Run, k: Claim | silent[q, r, k] and m in q.nexts & r.prevs
  and q.on in m.on.^parent and m.on in r.on.^parent } for 4 but 5 Commit, 4 Run
Split_check: check { all5 implies not someSilent } for 4 but 5 Commit, 4 Run
/* What is red for want of a record and not by a counterexample is in no ledger: removed in silence. */
Unshown_removed: run { all5 and some q, r: Run, k: Claim | q in InTime & r.prevs and q not in Good and released0[r]
  and q.on.parent = r.base.on and r.on.parent = q.on and no Refuted & Job.(q.records) and no q.errs
  and k.(owed[q.on]) in Need and not sat[q.records, k, k.(owed[q.on])] and no k.(r.on.promise)
  and some k.(q.on.tasks) and q.on.body = r.on.body } for 4 but 3 Commit, 3 Run
/* The price: a law was wrong, the server refuted it, the author mends the law and not the code. */
Mended_law_is_counted: run { all5 and some q, r: Run, k: Claim | q in InTime & r.prevs and q.on = r.on.parent and q.on.parent = r.base.on
  and some k.(entries[q]) and r in Good and r.tier = TierD and zero[r.base, r] and some k.(r.on.promise) and k in r.(Book.lists)[Run] and no fails[r.on, k] } for 4 but 3 Commit, 3 Run

/* i. A law that no run of the server saw. */
pred local[x: Commit, r: Run, k: Claim] { released0[r] and x = r.on.parent and x.parent = r.base.on and no on.x
  some fails[x, k] and no k.(r.base.on.promise) and no k.(r.on.promise) and x.body = r.on.body
  k.about in r.on.promise.Promise.about }
Local_unseen: run { all5 and some x: Commit, r: Run, k: Claim | local[x, r, k] } for 4 but 3 Commit, 3 Run
/* What is left for a decision. `Det` and `Mut` of P04Laws, over the bodies there are: the laws that remain
 * accept no other body; or they reject each of its mutants. */
one sig Mutants { of: Body -> Body } fact { no Mutants.of & iden }
fun rejectsBody[c: Commit, k: Claim]: set Body { { b: Body | some b.(k.(c.promise).meaning.breaks) & Point.(k.(c.promise).domain.reads) } }
pred determined[c: Commit, f: Fn] { all b: Body - f.(c.body) | some k: about.f & c.promise.Promise | b in rejectsBody[c, k] }
pred mutantsKilled[c: Commit, f: Fn] { some (f.(c.body)).(Mutants.of)
  all b: (f.(c.body)).(Mutants.of) | some k: about.f & c.promise.Promise | b in rejectsBody[c, k] }
pred lawsHold[c: Commit, f: Fn] { some about.f & c.promise.Promise and all k: about.f & c.promise.Promise | no fails[c, k] }
Local_mutants_killed: run { all5 and some x: Commit, r: Run, k: Claim | local[x, r, k] and lawsHold[r.on, k.about]
  and mutantsKilled[r.on, k.about] and not determined[r.on, k.about] } for 4 but 3 Commit, 3 Run
Local_determined: run { all5 and some x: Commit, r: Run, k: Claim | local[x, r, k] and lawsHold[r.on, k.about]
  and determined[r.on, k.about] and some Body - k.about.(r.on.body) } for 4 but 3 Commit, 3 Run
/* What determination does give: another body, with the laws unchanged, is rejected by one of them. */
Determined_holds_the_code: check { all c, d: Commit, f: Fn | (determined[c, f] and lawsHold[c, f] and c.promise = d.promise
  and some f.(d.body) and f.(d.body) != f.(c.body)) implies some k: about.f | some fails[d, k] } for 4 but 2 Commit, 1 Run

/* The eight ways, with the ledger. From a red run to a release without a count: if a counterexample went
 * away, the code of its function is another one. */
Gone_means_repaired: check { all5 implies all q, r: Run, k: Claim |
  (q in kept & r.prevs and released0[r] and q.on in r.base.on.*(~parent) and some k.(entries[q]))
    implies k.about.(q.on.body) != k.about.(r.on.body) } for 4 but 4 Commit, 3 Run
/* And a record that was added, where no counterexample was: no count, and nothing was refuted. */
Added_without_refutation: run { all5 and some q, r: Run | q in kept & r.prevs and released0[r] and q.on = r.on
  and RecordAdded in ways[q, r] and RefutationGone not in ways[q, r] } for 4 but 3 Commit, 3 Run

/* ---- The second wording of the ledger, and what gets round it. ---- */
/* As `silent`, where the owner did not read the entry at an earlier qualification; the red may be anywhere. */
pred quiet2[q, r: Run, k: Claim] { q in kept & r.prevs and released0[r] and some k.(entries[q])
  k.about.(q.on.body) = k.about.(r.on.body)
  no g: Ack & q.nexts & r.prevs | q -> k in g.(Book.lists) }
pred wording[x: set Rule3] { Sure.on = Assumption and Repair.on = x }
Second: run { wording[second] and some q, r: Run, k: Claim | quiet2[q, r, k] } for 4 but 4 Commit, 4 Run
/* settled on another branch, where the code was right */
Second_settled_elsewhere: run { wording[second] and some q, g, r: Run, k: Claim | quiet2[q, r, k] and settles[g, q, k]
  and g.on not in r.on.*parent and samePromise[k.(r.on.promise), k.(q.on.promise)] } for 4 but 4 Commit, 4 Run
/* settled behind the candidate, and then the refuted code comes back */
Second_comes_back: run { wording[second + SettledBehind] and some q, r: Run, k: Claim | quiet2[q, r, k] } for 4 but 4 Commit, 4 Run
Second_replay_only: run { wording[second + ReplayAlways] and some q, r: Run, k: Claim | quiet2[q, r, k] } for 4 but 4 Commit, 4 Run
/* each addition left out */
Without_behind: run { wording[third - SettledBehind] and some q, r: Run, k: Claim | quiet2[q, r, k] or quietUnshown[q, r, k] } for 4 but 4 Commit, 4 Run
Without_always: run { wording[third - ReplayAlways] and some q, r: Run, k: Claim | quiet2[q, r, k] or quietUnshown[q, r, k] } for 4 but 4 Commit, 4 Run
/* mended and qualified, and then the mend and the law go together: the tree of the base again */
Without_ack_only: run { wording[third - AckOnly] and some q, r: Run, k: Claim | quiet2[q, r, k] } for 4 but 4 Commit, 4 Run
Third: check { wording[third] implies no q, r: Run, k: Claim | quiet2[q, r, k] } for 4 but 4 Commit, 4 Run
/* An obligation that was not shown, dropped or lowered, the code as it was, count 0. */
pred quietUnshown[q, r: Run, k: Claim] { q in kept & r.prevs and released0[r] and k in unmet[q]
  k.about.(q.on.body) = k.about.(r.on.body)
  not (some k.(r.on.promise) and promiseTight[k.(r.on.promise), k.(q.on.promise)])
  no g: Ack & q.nexts & r.prevs | q -> k in g.(Book.lists) }
Unshown_second: run { wording[second] and some q, r: Run, k: Claim | quietUnshown[q, r, k] } for 4 but 4 Commit, 4 Run
Unshown_third: check { wording[third] implies no q, r: Run, k: Claim | quietUnshown[q, r, k] } for 4 but 4 Commit, 4 Run

/* The noise: a candidate lists an entry of another branch, though its own code passes the witness. */
pred noise[q, r: Run, k: Claim] { q -> k in r.(Book.lists) and r in Good and r.tier = TierD and some r.base and zero[r.base, r]
  q.on not in r.on.*parent and no k.(r.base.on.promise) and no k.(r.on.promise) and some k.(entries[q])
  r.on.body = r.base.on.body and oldPasses[r, q, k] }
Noise_third: run { wording[third] and some q, r: Run, k: Claim | noise[q, r, k] } for 4 but 4 Commit, 3 Run
/* With the entry's own statement run on the candidate. */
Old_quiet: check { wording[third + OldStatement] implies no q, r: Run, k: Claim | quiet2[q, r, k] } for 4 but 4 Commit, 4 Run
Old_quiet_unshown: check { wording[third + OldStatement] implies no q, r: Run, k: Claim | quietUnshown[q, r, k] } for 4 but 4 Commit, 4 Run
/* What is left of it: the other branch has no function of that name, so the statement cannot be run. */
Old_noise_left: run { wording[third + OldStatement] and some q, r: Run, k: Claim | q -> k in r.(Book.lists) and some k.(entries[q])
  and r in Good and zero[r.base, r] and some r.base and q.on not in r.on.*parent and r.on.body = r.base.on.body
  and no k.about.(r.on.body) } for 4 but 4 Commit, 3 Run

/* ---- What the owner read. ----
 * Above, a list that the owner read at any earlier qualification excuses the silence. Here it does so only if the
 * refuted code stood in the commit that was read: a list of "parted" entries on a branch that never had the
 * function says nothing about the function. */
/* `SameCommit` and `FromBase` do nothing beside `AnyBranch` and `Settled`, so they are not in it. */
fun fourth: set Rule3 { Ledger + WholePromise + AnyBranch + NoVerdictToo + Unshown + Settled + AckOnly + AckCode }
pred readIt[q, r: Run, k: Claim] { some g: Ack & q.nexts & r.prevs | q -> k in g.(Book.lists) and k.about.(g.on.body) = k.about.(q.on.body) }
pred quiet4[q, r: Run, k: Claim] { q in r.prevs - Good and released0[r]
  some k.about.(q.on.body) and k.about.(q.on.body) = k.about.(r.on.body) and not readIt[q, r, k]
  some k.(entries[q]) or (k in unmet[q] and not (some k.(r.on.promise) and promiseTight[k.(r.on.promise), k.(q.on.promise)])) }
Read_elsewhere: run { wording[third - SettledBehind] and some q, r: Run, k: Claim | quiet4[q, r, k] } for 4 but 4 Commit, 4 Run
Read_before_it_came: run { wording[third] and some q, r: Run, k: Claim | quiet4[q, r, k] } for 4 but 4 Commit, 4 Run
Fourth: check { wording[fourth] implies no q, r: Run, k: Claim | quiet4[q, r, k] } for 4 but 4 Commit, 4 Run
Fourth_old: check { wording[fourth + OldStatement] implies no q, r: Run, k: Claim | quiet4[q, r, k] } for 4 but 4 Commit, 4 Run
Fourth_without_WholePromise: run { wording[fourth - WholePromise] and some q, r: Run, k: Claim | quiet4[q, r, k] } for 4 but 4 Commit, 4 Run
Fourth_without_AnyBranch: run { wording[fourth - AnyBranch] and some q, r: Run, k: Claim | quiet4[q, r, k] } for 4 but 4 Commit, 4 Run
Fourth_without_NoVerdictToo: run { wording[fourth - NoVerdictToo] and some q, r: Run, k: Claim | quiet4[q, r, k] } for 4 but 4 Commit, 4 Run
Fourth_without_Unshown: run { wording[fourth - Unshown] and some q, r: Run, k: Claim | quiet4[q, r, k] } for 4 but 4 Commit, 4 Run
Fourth_without_Settled: run { wording[fourth - Settled] and some q, r: Run, k: Claim | quiet4[q, r, k] } for 4 but 4 Commit, 4 Run
Fourth_without_AckOnly: run { wording[fourth - AckOnly] and some q, r: Run, k: Claim | quiet4[q, r, k] } for 4 but 4 Commit, 4 Run
Fourth_without_AckCode: run { wording[fourth - AckCode] and some q, r: Run, k: Claim | quiet4[q, r, k] } for 4 but 4 Commit, 4 Run
/* The refuted code goes on under another function's name. */
pred moved[q, r: Run, k: Claim] { q in r.prevs - Good and released0[r] and some k.(entries[q]) and no Ack
  some f: Fn - k.about | some f.(r.on.body) and f.(r.on.body) = k.about.(q.on.body) and no f.(q.on.body) and no f.(r.base.on.body) }
Moved_name_gone: check { wording[fourth + OldStatement] implies no q, r: Run, k: Claim | moved[q, r, k] and no k.about.(r.on.body) } for 4 but 4 Commit, 3 Run
Moved_name_filled: run { wording[fourth] and some q, r: Run, k: Claim | moved[q, r, k] and some k.about.(r.on.body) } for 4 but 4 Commit, 3 Run
/* A rule against the last of the noise, and what it lets in: amend the commit and rename the function. */
Skip_absent: run { wording[fourth + OldStatement + SkipAbsent] and some q, r: Run, k: Claim | moved[q, r, k] and no k.about.(r.on.body) } for 4 but 4 Commit, 3 Run
/* It is not vacuous: an entry is listed, read, and no longer binds; and a mended code is released with count 0. */
Fourth_settles: run { wording[fourth] and some q, g, r: Run, k: Claim | settles[g, q, k] and g in r.prevs and released0[r]
  and q -> k not in r.(Book.binds) and some k.(entries[q]) } for 4 but 4 Commit, 4 Run
Fourth_mended: run { wording[fourth] and some q, r: Run, k: Claim | q in kept & r.prevs and some k.(entries[q]) and released0[r]
  and q.on = r.on.parent and samePromise[k.(r.on.promise), k.(q.on.promise)] and some k.about.(r.on.body) } for 4 but 4 Commit, 3 Run
Fourth_noise: run { wording[fourth] and some q, r: Run, k: Claim | noise[q, r, k] } for 4 but 4 Commit, 3 Run

/* ---- From red to green on the same code with count 0: which ways are left. ---- */
pred sameCode[q, r: Run] { q in kept & InTime & r.prevs and released0[r] and q.on.body = r.on.body }
Left_error: run { wording[fourth] and some q, r: Run | sameCode[q, r] and ways[q, r] = ErrorGone } for 4 but 4 Commit, 3 Run
Left_demand: run { wording[fourth] and some q, r: Run | sameCode[q, r] and ways[q, r] = FirstDemand } for 4 but 4 Commit, 3 Run
Left_concluded: run { wording[fourth] and some q, r: Run | sameCode[q, r] and JobConcluded in ways[q, r] } for 4 but 4 Commit, 3 Run
Left_record: run { wording[fourth] and some q, r: Run | sameCode[q, r] and RecordAdded in ways[q, r] } for 4 but 4 Commit, 3 Run
Left_conflict: run { wording[fourth] and some q, r: Run | sameCode[q, r] and ConflictGone in ways[q, r] } for 4 but 4 Commit, 3 Run
Left_removed: run { wording[fourth] and some q, r: Run | sameCode[q, r] and JobRemoved in ways[q, r] and no q.(records) & r.records and no Ack } for 4 but 4 Commit, 3 Run
Left_lowered: run { wording[fourth] and some q, r: Run | sameCode[q, r] and Lowered in ways[q, r] and no Ack } for 4 but 4 Commit, 3 Run
Left_refutation: run { wording[fourth] and some q, r: Run | sameCode[q, r] and RefutationGone in ways[q, r] and no Ack } for 4 but 4 Commit, 3 Run
/* It is not vacuous: a red with a counterexample, the code mended, the witness passes, released with count 0. */
Third_repaired: run { wording[fourth] and some q, r: Run, k: Claim | q in kept & r.prevs and some k.(entries[q]) and released0[r]
  and q.on = r.on.parent and samePromise[k.(r.on.promise), k.(q.on.promise)] and some k.about.(r.on.body) } for 4 but 4 Commit, 3 Run

/* ---- Which of the eight ways drop something, and which meet the same obligations. ---- */
fun fifth: set Rule3 { fourth + AnyReason + WithTasks }
/* `k` was owed in the red run and not seen met, for any reason; in the release it is owed less, or asked of fewer
 * engines; and the owner read no list that says so. */
pred drops[q, r: Run, k: Claim] { q in r.prevs - Good and released0[r] and not readIt[q, r, k]
  some k.about.(q.on.body) and k.about.(q.on.body) = k.about.(r.on.body)
  k in notMet[q] + inDoubt[q] + entries[q].Point
  not (some k.(r.on.promise) and promiseTight[k.(r.on.promise), k.(q.on.promise)]) or k.(q.on.tasks) not in k.(r.on.tasks) }
pred wayOf[q, r: Run, w: Way] { q in r.prevs - Good and released0[r] and q.on.body = r.on.body and w in ways[q, r] }
Drops_ErrorGone: run { wording[fourth] and some q, r: Run | wayOf[q, r, ErrorGone] and some k: Claim | drops[q, r, k] } for 4 but 4 Commit, 3 Run
Keeps_ErrorGone: run { wording[fifth] and some q, r: Run | wayOf[q, r, ErrorGone] and no k: Claim | drops[q, r, k] } for 4 but 4 Commit, 3 Run
Drops_JobConcluded: run { wording[fourth] and some q, r: Run | wayOf[q, r, JobConcluded] and some k: Claim | drops[q, r, k] } for 4 but 4 Commit, 3 Run
Keeps_JobConcluded: run { wording[fifth] and some q, r: Run | wayOf[q, r, JobConcluded] and no k: Claim | drops[q, r, k] } for 4 but 4 Commit, 3 Run
Drops_RecordAdded: run { wording[fourth] and some q, r: Run | wayOf[q, r, RecordAdded] and some k: Claim | drops[q, r, k] } for 4 but 4 Commit, 3 Run
Keeps_RecordAdded: run { wording[fifth] and some q, r: Run | wayOf[q, r, RecordAdded] and no k: Claim | drops[q, r, k] } for 4 but 4 Commit, 3 Run
Drops_ConflictGone: run { wording[fourth] and some q, r: Run | wayOf[q, r, ConflictGone] and some k: Claim | drops[q, r, k] } for 4 but 4 Commit, 3 Run
Keeps_ConflictGone: run { wording[fifth] and some q, r: Run | wayOf[q, r, ConflictGone] and no k: Claim | drops[q, r, k] } for 4 but 4 Commit, 3 Run
Drops_JobRemoved: run { wording[fourth] and some q, r: Run | wayOf[q, r, JobRemoved] and some k: Claim | drops[q, r, k] } for 4 but 4 Commit, 3 Run
Keeps_JobRemoved: run { wording[fifth] and some q, r: Run | wayOf[q, r, JobRemoved] and no k: Claim | drops[q, r, k] } for 4 but 4 Commit, 3 Run
Drops_FirstDemand: run { wording[fourth] and some q, r: Run | wayOf[q, r, FirstDemand] and some k: Claim | drops[q, r, k] } for 4 but 4 Commit, 3 Run
Keeps_FirstDemand: run { wording[fifth] and some q, r: Run | wayOf[q, r, FirstDemand] and no k: Claim | drops[q, r, k] } for 4 but 4 Commit, 3 Run
/* A dropped law only, and a dropped task only. */
Drops_promise_only: run { wording[fourth + WithTasks] and some q, r: Run, k: Claim | drops[q, r, k] } for 4 but 4 Commit, 3 Run
Drops_task_only: run { wording[fourth + AnyReason] and some q, r: Run, k: Claim | drops[q, r, k] and some k.(r.on.promise) } for 4 but 4 Commit, 3 Run
Fifth_drops: check { wording[fifth] implies no q, r: Run, k: Claim | drops[q, r, k] } for 4 but 4 Commit, 4 Run
Fifth_same: check { wording[fifth] implies no q, r: Run, k: Claim | quiet4[q, r, k] } for 4 but 4 Commit, 4 Run
/* What a first demand is: nothing but waivers was owed. And how small a demand is enough. */
Demand_is_from_nothing: check { all q, r: Run | FirstDemand in ways[q, r] implies Claim.(owed[q.on]) in Waived } for 4 but 4 Commit, 3 Run
Demand_structural: run { wording[fifth] and some q, r: Run | wayOf[q, r, FirstDemand] and Claim.(owed[r.on]) in Waived + Structural } for 4 but 4 Commit, 3 Run

/* ---- Merges. ---- */
pred merge[c: Commit] { not lone c.parent }
/* The literal wording: bound if not behind the base, and until settled. */
Behind: run { wording[fifth + NotBehind] and some q, r: Run, k: Claim | drops[q, r, k] } for 4 but 4 Commit, 4 Run
Behind_no_merge: run { wording[fifth + NotBehind] and no c: Commit | merge[c]
  some q, r: Run, k: Claim | drops[q, r, k] } for 4 but 4 Commit, 4 Run
/* The merge is the candidate, the entry is on one parent, the other parent is the base. */
pred merged[q, r: Run, k: Claim] { merge[r.on] and q.on in r.on.parent and r.base.on in r.on.parent - q.on and q in r.prevs - Good
  some k.(entries[q]) and k.about.(r.on.body) = k.about.(q.on.body) }
Merge_ancestors_only: run { wording[fifth - AnyBranch - SettledBehind] and some q, r: Run, k: Claim | merge[r.on] and drops[q, r, k] } for 4 but 4 Commit, 4 Run
Merge_listed: run { wording[fifth] and some q, r: Run, k: Claim | merged[q, r, k] and r in Good and q -> k in r.(Book.lists) } for 4 but 4 Commit, 3 Run
Merge_mended: run { wording[fifth] and some q, r: Run, k: Claim | merge[r.on] and q.on in r.on.parent and some k.(entries[q])
  and released0[r] and samePromise[k.(r.on.promise), k.(q.on.promise)] } for 4 but 4 Commit, 3 Run
/* acknowledged on one parent, where the function had other code; the refuted code comes in by the merge */
Merge_read_on_one_side: run { wording[fifth - AckCode] and some q, g, r: Run, k: Claim | merge[r.on] and drops[q, r, k]
  and g in Ack and g.on in r.on.parent and q -> k in g.(Book.lists) } for 4 but 4 Commit, 4 Run
Merge_drops: check { wording[fifth] implies no q, r: Run, k: Claim | merge[r.on] and drops[q, r, k] } for 4 but 5 Commit, 4 Run
/* One way alone, with a drop. */
Alone_ErrorGone: run { wording[fourth] and some q, r: Run, k: Claim | q.on.body = r.on.body and ways[q, r] = ErrorGone and drops[q, r, k] } for 4 but 4 Commit, 3 Run
Alone_JobConcluded: run { wording[fourth] and some q, r: Run, k: Claim | q.on.body = r.on.body and ways[q, r] = JobConcluded and drops[q, r, k] } for 4 but 4 Commit, 3 Run
Alone_RecordAdded: run { wording[fourth] and some q, r: Run, k: Claim | q.on.body = r.on.body and ways[q, r] = RecordAdded and drops[q, r, k] } for 4 but 4 Commit, 3 Run
Alone_ConflictGone: run { wording[fourth] and some q, r: Run, k: Claim | q.on.body = r.on.body and ways[q, r] = ConflictGone and drops[q, r, k] } for 4 but 4 Commit, 3 Run
Alone_JobRemoved: run { wording[fourth] and some q, r: Run, k: Claim | q.on.body = r.on.body and ways[q, r] = JobRemoved and drops[q, r, k] } for 4 but 4 Commit, 3 Run
/* The run was red for an error, the claim was met in it, and is dropped: no entry, count 0. */
Met_and_dropped: run { wording[fifth] and some q, r: Run, k: Claim | q in r.prevs - Good and released0[r] and q.on.body = r.on.body
  and k.(owed[q.on]) in Need and k not in notMet[q] + inDoubt[q] + entries[q].Point and no k.(r.on.promise) } for 4 but 4 Commit, 3 Run
Fifth_drops_wider: check { wording[fifth] implies no q, r: Run, k: Claim | drops[q, r, k] } for 4 but 5 Commit, 5 Run
Fifth_old_drops: check { wording[fifth + OldStatement] implies no q, r: Run, k: Claim | quiet4[q, r, k] } for 4 but 5 Commit, 5 Run
Fifth_drops_five: check { wording[fifth] implies no q, r: Run, k: Claim | drops[q, r, k] } for 5 but 4 Commit, 4 Run
/* The noise rule, where an entry may also have lost tasks. */
Fifth_old_tasks: check { wording[fifth + OldStatement] implies no q, r: Run, k: Claim | drops[q, r, k] } for 4 but 5 Commit, 5 Run

// ---------------------------------------------------------------- the rules of the design, exactly (page 7.8, `P07Ledger`)
/* Not in it, and why: `SameCommit` and `FromBase` do nothing here; `SettledBehind` and `ReplayAlways` were not needed;
 * `SkipAbsent` loses an entry; `NotBehind` was rejected, since it brings the silent drop back (Behind, Behind_no_merge). */
fun design: set Rule3 { Ledger + WholePromise + AnyBranch + NoVerdictToo + Unshown + Settled + AckOnly + AckCode + AnyReason + WithTasks + OldStatement }
Design: check { wording[design] implies no q, r: Run, k: Claim | drops[q, r, k] } for 4 but 4 Commit, 4 Run
Design_wider: check { wording[design] implies no q, r: Run, k: Claim | drops[q, r, k] } for 4 but 5 Commit, 5 Run
Design_without_Ledger: run { wording[design - Ledger] and some q, r: Run, k: Claim | drops[q, r, k] } for 4 but 4 Commit, 4 Run
Design_without_WholePromise: run { wording[design - WholePromise] and some q, r: Run, k: Claim | drops[q, r, k] } for 4 but 4 Commit, 4 Run
Design_without_AnyBranch: run { wording[design - AnyBranch] and some q, r: Run, k: Claim | drops[q, r, k] } for 4 but 4 Commit, 4 Run
Design_without_NoVerdictToo: run { wording[design - NoVerdictToo] and some q, r: Run, k: Claim | drops[q, r, k] } for 4 but 4 Commit, 4 Run
Design_without_Unshown: run { wording[design - Unshown] and some q, r: Run, k: Claim | drops[q, r, k] } for 4 but 4 Commit, 4 Run
Design_without_Settled: run { wording[design - Settled] and some q, r: Run, k: Claim | drops[q, r, k] } for 4 but 4 Commit, 4 Run
Design_without_AckOnly: run { wording[design - AckOnly] and some q, r: Run, k: Claim | drops[q, r, k] } for 4 but 4 Commit, 4 Run
Design_without_AckCode: run { wording[design - AckCode] and some q, r: Run, k: Claim | drops[q, r, k] } for 4 but 4 Commit, 4 Run
Design_without_AnyReason: run { wording[design - AnyReason] and some q, r: Run, k: Claim | drops[q, r, k] } for 4 but 4 Commit, 4 Run
Design_without_WithTasks: run { wording[design - WithTasks] and some q, r: Run, k: Claim | drops[q, r, k] } for 4 but 4 Commit, 4 Run
/* `OldStatement` takes noise away: without it a law whose code was mended is listed when it is removed. */
Design_without_OldStatement: run { wording[design - OldStatement] and some q, r: Run, k: Claim | noise[q, r, k] } for 4 but 4 Commit, 3 Run
