/*
 * The machine of Server.als, asked of all small worlds: no commit, law, code or engine is chosen here. What must never be is asked of
 * the runs, the releases and the acknowledgements, and not of what a switch can change. Each check is made on the server of the
 * design, and each run on a server with one switch the other way, which has to give an instance.
 */
module Search
open Server
open util/ordering[State] as time
one sig Truth { breaks: Promise -> Code -> Point }
fact Sequence { machine  all s: State | s.from = time/prev[s]  one Rules }
/* a claim keeps one witness of a law on a code; what is read back fails as the code does */
fact Honest { all c: Commit, k: Claim | {
  k.(c.fails) = (k.(c.code)).((k.(c.promise)).(Truth.breaks))
  all p: Promise | p.(k.(c.passesOld)) = (some k.(c.code) implies Point - (k.(c.code)).(p.(Truth.breaks)) else none)
} no c: Commit | c in c.^behind  all c: Commit | c.behind.behind in c.behind }

/* a run that has ended stays as it is, but that one that passed may be published */
pred thaws[s: State] { some r: s.from.on.Commit | let p = s.from, h = r.(p.phase) | h != Running and
  (r.(s.records) != r.(p.records) or (r in s.erred iff r not in p.erred) or r.(s.on) != r.(p.on) or r.(s.again) != r.(p.again)
   or r.(s.phase) != h and not (h = Passed and r.(s.phase) = Published)) }
/* the run that is published did not pass, or its commit is a release or is behind one */
pred unfit[s: State] { publishes[s] and let p = s.from, r = s.ofRun, c = r.(p.on) |
  r.(p.phase) != Passed or r.(p.tier) != TierD or not greenRun[p, r, r & p.erred] or c in released[p] + released[p].behind }
/* a run refuted the code that is released, under the same name, and the owner did not read it */
pred refutedUnread[s: State] { publishes[s] and let p = s.from, c = s.ofRun.(p.on) | some q: Run, k: Claim, f: Failure |
  f in IsRefuted and k -> f in Tier.(rows[p, q]) and k.(c.code) = k.(q.(p.on).code) and
  no a: p.reads | q -> k -> f in a.listedRead and k.(a.readOf.code) = k.(c.code) }
/* a run that ended did not see a claim met, which is neither read nor met by the run that is published, at the minimum of then */
pred missedUnread[s: State] { publishes[s] and let p = s.from, r = s.ofRun | some q: Run, t: Tier, k: Claim, f: Failure - IsRefuted |
  q.(p.phase) != Running and t -> k -> f in rows[p, q] and not sat[said[r.(p.records)], k, k.(minAt[q.(p.on), t])] and
  no p.reads.listedRead.f.k & q }
/* a release that is behind the commit or in its line, and has none after it there, has something that the commit has not, and the owner did not read it */
pred looserUnread[s: State] { publishes[s] and let p = s.from, r = s.ofRun, c = r.(p.on), all_ = released[p], near = all_ & (c.behind + line.(c.line)) |
  some b: near, i: Kind, k: Claim | no near & behind.b and b -> i -> k in looser[p, r, b] and no a: p.reads | a.readOf = c and b -> i -> k in a.looserRead }
pred wrong[s: State] { thaws[s] or unfit[s] or refutedUnread[s] or missedUnread[s] or looserUnread[s] }

assert Design { (all r: Rules | design[r]) implies no s: State | wrong[s] }
Design: check Design for 3 but exactly 8 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 2 Task, 1 Engine, 3 Record, 9 Failure, 1 Level, 0 Asm, 1 Int
Stores_None: run { some r: Rules | r.stores = StoresNone and r.binds = Unsettled and r.drops = PartedOrLess and r.bases = Tips and some r.basesAgain and r.hears = Running and r.publishes = Passed and some r.onlyOnce and some r.onward and some s: State | wrong[s] } for 3 but exactly 8 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 2 Task, 1 Engine, 3 Record, 9 Failure, 1 Level, 0 Asm, 1 Int
Stores_NotStopped: run { some r: Rules | r.stores = NotStopped and r.binds = Unsettled and r.drops = PartedOrLess and r.bases = Tips and some r.basesAgain and r.hears = Running and r.publishes = Passed and some r.onlyOnce and some r.onward and some s: State | wrong[s] } for 3 but exactly 8 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 2 Task, 1 Engine, 3 Record, 9 Failure, 1 Level, 0 Asm, 1 Int
Stores_NotRunning: run { some r: Rules | r.stores = NotRunning and r.binds = Unsettled and r.drops = PartedOrLess and r.bases = Tips and some r.basesAgain and r.hears = Running and r.publishes = Passed and some r.onlyOnce and some r.onward and some s: State | wrong[s] } for 3 but exactly 8 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 2 Task, 1 Engine, 3 Record, 9 Failure, 1 Level, 0 Asm, 1 Int
Binds_AnyRead: run { some r: Rules | r.binds = UntilAnyRead and r.stores = StoresAll and r.drops = PartedOrLess and r.bases = Tips and some r.basesAgain and r.hears = Running and r.publishes = Passed and some r.onlyOnce and some r.onward and some s: State | wrong[s] } for 3 but exactly 8 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 2 Task, 1 Engine, 3 Record, 9 Failure, 1 Level, 0 Asm, 1 Int
Binds_Ancestors: run { some r: Rules | r.binds = AncestorsOnly and r.stores = StoresAll and r.drops = PartedOrLess and r.bases = Tips and some r.basesAgain and r.hears = Running and r.publishes = Passed and some r.onlyOnce and some r.onward and some s: State | wrong[s] } for 3 but exactly 8 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 2 Task, 1 Engine, 3 Record, 9 Failure, 1 Level, 0 Asm, 1 Int
Drops_Promise: run { some r: Rules | r.drops = PromiseLess and r.stores = StoresAll and r.binds = Unsettled and r.bases = Tips and some r.basesAgain and r.hears = Running and r.publishes = Passed and some r.onlyOnce and some r.onward and some s: State | wrong[s] } for 3 but exactly 8 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 2 Task, 1 Engine, 3 Record, 9 Failure, 1 Level, 0 Asm, 1 Int
Bases_Behind: run { some r: Rules | r.bases = Behind and r.stores = StoresAll and r.binds = Unsettled and r.drops = PartedOrLess and some r.basesAgain and r.hears = Running and r.publishes = Passed and some r.onlyOnce and some r.onward and some s: State | wrong[s] } for 3 but exactly 8 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 2 Task, 1 Engine, 3 Record, 9 Failure, 1 Level, 0 Asm, 1 Int
Bases_OfTheLine: run { some r: Rules | r.bases = OfTheLine and r.stores = StoresAll and r.binds = Unsettled and r.drops = PartedOrLess and some r.basesAgain and r.hears = Running and r.publishes = Passed and some r.onlyOnce and some r.onward and some s: State | wrong[s] } for 3 but exactly 8 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 2 Task, 1 Engine, 3 Record, 9 Failure, 1 Level, 0 Asm, 1 Int
BasesAgain: run { some r: Rules | no r.basesAgain and r.stores = StoresAll and r.binds = Unsettled and r.drops = PartedOrLess and r.bases = Tips and r.hears = Running and r.publishes = Passed and some r.onlyOnce and some r.onward and some s: State | wrong[s] } for 3 but exactly 8 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 2 Task, 1 Engine, 3 Record, 9 Failure, 1 Level, 0 Asm, 1 Int
Hears: run { some r: Rules | r.hears = Phase and r.stores = StoresAll and r.binds = Unsettled and r.drops = PartedOrLess and r.bases = Tips and some r.basesAgain and r.publishes = Passed and some r.onlyOnce and some r.onward and some s: State | wrong[s] } for 3 but exactly 8 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 2 Task, 1 Engine, 3 Record, 9 Failure, 1 Level, 0 Asm, 1 Int
Publishes: run { some r: Rules | r.publishes = Phase and r.stores = StoresAll and r.binds = Unsettled and r.drops = PartedOrLess and r.bases = Tips and some r.basesAgain and r.hears = Running and some r.onlyOnce and some r.onward and some s: State | wrong[s] } for 3 but exactly 8 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 2 Task, 1 Engine, 3 Record, 9 Failure, 1 Level, 0 Asm, 1 Int
Once: run { some r: Rules | no r.onlyOnce and no r.basesAgain and r.stores = StoresAll and r.binds = Unsettled and r.drops = PartedOrLess and r.bases = Tips and r.hears = Running and r.publishes = Passed and some r.onward and some s: State | wrong[s] } for 3 but exactly 8 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 2 Task, 1 Engine, 3 Record, 9 Failure, 1 Level, 0 Asm, 1 Int
Onward: run { some r: Rules | no r.onward and r.stores = StoresAll and r.binds = Unsettled and r.drops = PartedOrLess and r.bases = Tips and some r.basesAgain and r.hears = Running and r.publishes = Passed and some r.onlyOnce and some s: State | wrong[s] } for 3 but exactly 8 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 2 Task, 1 Engine, 3 Record, 9 Failure, 1 Level, 0 Asm, 1 Int
