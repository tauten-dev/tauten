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
  parent: lone Commit,
  body: Fn -> lone Body,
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
  no c: Commit | c in c.^parent
  all c: Commit {
    c.promise.Promise.about in c.body.Body
    c.tasks.Task in c.promise.Promise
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
one sig Ledger,               // rules 1 to 4 as they were first put
  SameCommit,                 // an entry on the candidate's own commit counts as well
  WholePromise,               // rule 4 compares the whole promise, as the ratchet does, not only the minimum
  AnyBranch,                  // entries of every commit that is not behind the base, and not of ancestors only
  FromBase,                   // entries on the base's own commit count as well
  NoVerdictToo                // the records of a run that passed its time, or was stopped, are kept as well
  extends Rule3 {}
one sig Repair { on: set Rule3 }
fun kept: set Run { { q: Run | q not in Good and (q in InTime or NoVerdictToo in Repair.on) } }
/* The runs whose entries bind the run r. */
fun binding[r: Run]: set Run { { q: kept & r.prevs |
  Ledger in Repair.on
  and (AnyBranch in Repair.on or q.on in r.on.^parent or (SameCommit in Repair.on and q.on = r.on))
  and (some r.base implies q.on not in (r.base.on).^parent and (q.on != r.base.on or FromBase in Repair.on)) } }
fun entries[q: Run]: Claim -> Point { { k: Claim, n: Point | some j: claim.k, e: j.(q.records) & Refuted | e.witness = n } }
fun reads[c: Commit, k: Claim]: set Point { (k.(c.promise).domain.reads).Input }
/* Rule 2: the witness is run again on the candidate, and refutes again. */
pred refutedAgain[r: Run] { some q: binding[r], k: Claim | some k.(entries[q]) & fails[r.on, k] }
/* Rule 3: the claim is gone, or the name stands for no input any more. */
fun parted[r: Run]: set Claim { { k: Claim | some q: binding[r] | some k.(entries[q]) - reads[r.on, k] } }
/* Rule 4. */
fun lowered[r: Run]: set Claim { { k: Claim | some q: binding[r] | some k.(entries[q]) and not {
  some k.(r.on.promise) and minLe[k.(q.on.promise).min, k.(r.on.promise).min]
  WholePromise in Repair.on implies promiseTight[k.(r.on.promise), k.(q.on.promise)]
} } }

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
pred released0[r: Run] { r in Good and r.tier = TierD and some r.base and zero[r.base, r] and no parted[r] + lowered[r] }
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
pred all5 { Sure.on = Assumption and Repair.on = Rule3 }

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
Round_without_SameCommit: run { Sure.on = Assumption and Repair.on = Rule3 - SameCommit and someSilent } for 4 but 4 Commit, 3 Run
Round_without_WholePromise: run { Sure.on = Assumption and Repair.on = Rule3 - WholePromise and someSilent } for 4 but 4 Commit, 3 Run
Round_without_AnyBranch: run { Sure.on = Assumption and Repair.on = Rule3 - AnyBranch and someSilent } for 4 but 4 Commit, 3 Run
Round_without_FromBase: run { Sure.on = Assumption and Repair.on = Rule3 - FromBase and someSilent } for 4 but 4 Commit, 3 Run
Round_without_NoVerdictToo: run { Sure.on = Assumption and Repair.on = Rule3 - NoVerdictToo and someSilent } for 4 but 4 Commit, 3 Run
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
  and some k.(entries[q]) and r in Good and r.tier = TierD and zero[r.base, r] and some k.(r.on.promise) and k in lowered[r] and no fails[r.on, k] } for 4 but 3 Commit, 3 Run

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
