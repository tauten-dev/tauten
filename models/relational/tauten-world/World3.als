/*
 * tauten 3.0 after the rewrite, in the world of the charter: an author who wants green, a build server
 * that qualifies commits and stores manifests, runs, releases. The definitions are those of `Judge3`.
 *
 * Every assumption that is not a definition of the design is a switch in `Sure`, off unless a command
 * puts it there.
 */
module World3
open Judge3

sig Hash {}
/* P07Ratchet `Promise`, and the relaxations of a claim. Bounds and the order of tiers are left out. */
sig Promise { meaning, domain, generator: one Hash, min: one Min }
/* A commit: what the tree says. `fails`: at which points a claim is false in it. That is the truth,
 * and no entry and no record is given it. */
sig Commit {
  parent: lone Commit,
  promise: Claim -> lone Promise,
  tasks: Claim -> Task,
  relaxed: Claim -> lone Hash,        // `Entry.relaxation`, by content
  fixed: one Hash,                    // pins, gate, objectives, the rest: one entry, compared by hash
  fails: Claim -> Point
}
fact Tree {
  no c: Commit | c in c.^parent
  all c: Commit {
    c.tasks.Task in c.promise.Promise
    // `declared`: a claim that is waived has its relaxation
    all k: Claim | k.(c.promise).min = Waived implies some k.(c.relaxed)
  }
  // `plan`: which points a claim speaks of does not change with the name of the commit
  all c, d: Commit | c.promise = d.promise and c.fixed = d.fixed and c.relaxed = d.relaxed and c.tasks = d.tasks
    and c.fails = d.fails and c.parent = d.parent implies c = d
}

/* A run of tier d on the build server. It reads no cache (`Run.valid`, page 12.1), so its records are
 * its own. An engine is asked once for each task of a claim that is a `Need` (`plan`). A task for fresh
 * samples has the draw of this run; the others have the one draw that the claim gives (page 7.7). */
one sig Claimed extends Draw {}
sig Run { on: one Commit, nonce: one Draw, records: Job -> Ev, errs: set Err }
fun owed[c: Commit]: Claim -> Min { { k: Claim, m: Min | m = k.(c.promise).min } }
fun plan[r: Run]: set Job { { j: Job | j.task in (j.claim).(r.on.tasks) and (j.claim).(owed[r.on]) in Need
  and j.draw = (j.task.purpose = Fresh => r.nonce else Claimed) } }
fact Runs {
  all r: Run {
    r.nonce != Claimed
    all k: Claim, t: k.(r.on.tasks) | k.(owed[r.on]) in Need implies some j: plan[r] | j.claim = k and j.task = t
    r.records.Ev in plan[r]
    all j: Job, e: j.(r.records) & Held | e.base = j.task.engine            // `evLe` of the grant
  }
}
fun Good: set Run { { r: Run | green[owed[r.on], plan[r], r.records, r.errs] } }

/* The assumptions, each a switch. */
abstract sig Assumption {}
one sig EngineRight,          // `grant-true` and T6: what an engine says of its points is so
  OneAnswer,                  // Q2: an engine gives one answer to one input, the draw included
  FreshEverywhere             // page 12.1: at tier d each claim with samples also has a fresh draw
  extends Assumption {}
one sig Sure { on: set Assumption }
fact Switched {
  EngineRight in Sure.on implies all r: Run, j: Job, e: j.(r.records) {
    e in Held implies no e.cover & (j.claim).(r.on.fails)
    e in Refuted implies e.witness in (j.claim).(r.on.fails)
  }
  OneAnswer in Sure.on implies all r, q: Run, j: plan[r] & plan[q] |
    (r.on.fails = q.on.fails and (j.claim).(r.on.promise) = (j.claim).(q.on.promise)) implies j.(r.records) = j.(q.records)
  FreshEverywhere in Sure.on implies all c: Commit, k: c.tasks.(engine.Sampler) |
    some t: k.(c.tasks) | t.engine = Sampler and t.purpose = Fresh
}

/* P07Ratchet: `Tight`, and the count over the keys of two manifests. `b` is the base. What was shown is
 * taken from the run that qualified; fresh samples are not part of it (page 7.7). */
fun shown[r: Run, k: Claim]: set Ev { { e: Held | some j: claim.k | j.task.purpose = Evidence and e in j.(r.records) } }
pred promiseTight[p, b: Promise] { p.meaning = b.meaning and p.domain = b.domain and p.generator = b.generator and minLe[b.min, p.min] }
fun countPolicy[b, c: Commit]: set univ {
  { k: Claim | some k.(b.promise) and not (some k.(c.promise) and promiseTight[k.(c.promise), k.(b.promise)]) } +
  { k: Claim | k.(b.tasks) not in k.(c.tasks) } +
  { k: Claim | some k.(c.relaxed) and k.(c.relaxed) != k.(b.relaxed) } +
  { h: Hash | h = c.fixed and h != b.fixed }
}
fun countShown[q, r: Run]: set Claim { { k: Claim | some e: shown[q, k] | no f: shown[r, k] | evLe[e, f] } }

/* The server: it keeps the manifest of each commit that it qualified (7.6, 1). The two bases: the
 * commit that a change started from, and the last release. */
sig Qualified in Run {} fact { Qualified = Good }
sig Release { rests: one Run, last: lone Release }
fact Releases { all e: Release | e.rests in Good and e not in e.^last and (some e.last implies e.last.rests.on in e.rests.on.^parent) }
/* `r` is counted against the run `q` of a base, and nothing is found. */
pred zero[q, r: Run] { no countPolicy[q.on, r.on] and no countShown[q, r] }
pred ancestor[q, r: Run] { q.on in r.on.^parent and q in Good }

/* ---- a. A red result is forgotten. ---- */
/* One commit, two runs, both without an error and with every job concluded: the first is red because the
 * fresh draw found a counterexample. The second is green, is counted 0 against the base and against the
 * last release, and is released. */
pred again[r, q: Run] {
  r.on = q.on and no r.errs and concluded[plan[r], r.records] and agree[r.records]
  some j: plan[r] | j.task.purpose = Fresh and some j.(r.records) & Refuted
  all j: plan[r] | some j.(r.records) & Refuted implies j.task.purpose = Fresh
  all j: plan[q] | j.(q.records) in Held
  q in Good
  some b: Run | ancestor[b, q] and zero[b, q]
  some e: Release | e.rests = q and some e.last and zero[e.last.rests, q]
}
run A_red_forgotten { Sure.on = Assumption and some disj r, q: Run | again[r, q] } for 4 but 3 Commit, 3 Run, 2 Release
/* The same where the two runs draw alike, so that the engine would have to contradict itself. */
run A_same_draw { Sure.on = Assumption and some disj r, q: Run | again[r, q] and r.nonce = q.nonce } for 4 but 3 Commit, 3 Run, 2 Release
/* No count, and no way but these, lies between the two. */
fun ways[r, q: Run]: set Way { taken[owed[r.on], owed[q.on], plan[r], plan[q], r.records, q.records, r.errs, q.errs] }
run A_ways { Sure.on = Assumption and some disj r, q: Run | again[r, q] and ways[r, q] = RefutationGone } for 4 but 3 Commit, 3 Run, 2 Release
/* A release always says what is so, at every point it names, when its claim is shown for all. */
assert A_shown_for_all_is_true { Sure.on = Assumption implies all r: Good, k: Claim |
  (k.(owed[r.on]) in Need and Beyond in k.(owed[r.on]).owes) implies no k.(r.on.fails) }

/* ---- b. A refuted law is removed on its branch. ---- */
/* b is qualified. m adds a claim and the server's run on it is red by a counterexample. c takes the claim
 * out again and changes nothing else: green, and counted 0 against b and against the last release. */
pred removed[q, r, g: Run] {
  q in Good and r.on.parent = q.on and g.on.parent = r.on and g in Good
  some k: Claim {
    no k.(q.on.promise) and some k.(r.on.promise) and no k.(g.on.promise)
    no r.errs and refutedIn[r.records, k]
    all x: Claim - k | x.(r.on.fails) = x.(g.on.fails) and x.(r.on.promise) = x.(g.on.promise)
    k.(r.on.fails) = k.(g.on.fails)
  }
  zero[q, g]
  some e: Release | e.rests = g and e.last.rests = q
}
run B_law_removed { Sure.on = Assumption and some q, r, g: Run | removed[q, r, g] } for 4 but 3 Commit, 3 Run, 2 Release
run B_ways { Sure.on = Assumption and some q, r, g: Run | removed[q, r, g] and Lowered + RefutationGone in ways[r, g] } for 4 but 3 Commit, 3 Run, 2 Release
/* Counted if the comparison were with the red commit: `owing_less_is_counted`. */
assert B_counted_against_the_red_commit { all r, g: Run | (r not in Good and g in Good and Lowered in ways[r, g])
  implies some countPolicy[r.on, g.on] }
/* And counted if a base had the law. */
assert B_counted_if_a_base_had_it { all q, g: Run, k: Claim |
  (some k.(q.on.promise) and no k.(g.on.promise)) implies some countPolicy[q.on, g.on] }
check A_shown_for_all_is_true for 4 but 2 Commit, 2 Run, 0 Release
check B_counted_against_the_red_commit for 4 but 2 Commit, 2 Run, 0 Release
check B_counted_if_a_base_had_it for 4 but 2 Commit, 2 Run, 0 Release
/* Which ways lie between the two runs of one commit: these two, and with another draw both. */
assert A_ways_are_two { Sure.on = Assumption implies all disj r, q: Run | again[r, q] implies ways[r, q] = RefutationGone + RecordAdded }
check A_ways_are_two for 4 but 3 Commit, 3 Run, 2 Release
