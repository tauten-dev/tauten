/*
 * The machine of Server.als, asked of all small worlds: no commit, law, code or engine is chosen here. What must never be is asked of
 * the runs, the baselines and the acknowledgements, and not of what a switch can change. Each check is made on the server of the
 * design, and each run on a server with one switch the other way, which has to give an instance.
 */
module Search
open Server
open util/ordering[State] as time
one sig Truth { breaks: Promise -> Code -> Point }
fact Sequence { machine and (all s: State | s.from = time/prev[s]) and one Rules }
/* there is a job to run each counterexample again. Without the atom for it nothing would be asked */
fact Replays { all e: Refuted | some t: Task | t.purpose in Replay and t.purpose.input = e.witness }
/* which input breaks which law on which code; what is read back fails as the code of the commit does */
fact Honest { all c: Commit, k: Claim | {
  k.(c.fails) = (k.(c.code)).((k.(c.promise)).(Truth.breaks))
  all p: Promise | p.(k.(c.passesOld)) = (some k.(c.code) implies Point - (k.(c.code)).(p.(Truth.breaks)) else none)
} all p, q: Promise | p.meaning = q.meaning implies p.(Truth.breaks) = q.(Truth.breaks)
  no c: Commit | c in c.^behind }

/* **supposed**: a job that runs an old input again reports what the code does there. Other jobs may miss everything, but not invent a counterexample */
fact Engines { all s: State, r: Run, x: r.(s.records) | let c = r.(s.on), bad = (x.claim.(c.code)).((x.claim.(c.promise)).(Truth.breaks)) |
  (x.ev in Refuted implies x.ev.witness in bad) and (x.task.purpose in Replay implies (x.ev in Refuted iff x.task.purpose.input in bad)) }

/* a run that has ended stays as it is */
pred thaws[s: State] { some r: s.from.on.Commit | let p = s.from, h = r.(p.phase) | h != Running and
  (r.(s.records) != r.(p.records) or r.(s.confirmed) != r.(p.confirmed) or (r in s.erred iff r not in p.erred) or r.(s.on) != r.(p.on)
   or r.(s.again) != r.(p.again) or r.(s.phase) != h) }
pred taken[s: State] { merges[s] or tags[s] }
/* the run that is merged or released did not pass, or the tools read two manifests; a run is merged twice; or a release is no commit that was a
 * baseline, at the last tier */
pred unfit[s: State] { let p = s.from, r = s.ofRun, c = r.(p.on) |
  taken[s] and (r.(p.phase) != Passed or not greenRun[p, r, r & p.erred] or c not in Agreed)
  or merges[s] and r in p.merged
  or tags[s] and (r.(p.tier) != TierD or c not in p.merged.(p.on)) }
/* a run refuted the code that is accepted, under the same name, or its counterexample was not run again; and the owner did not read it */
pred refutedUnread[s: State] { taken[s] and let p = s.from, c = s.ofRun.(p.on) | some q: Run, k: Claim, f: WithInput |
  k -> f in Tier.(rows[p, q]) and no a: p.reads | (some x: k.(q.(a.listedRead)) | x in WithInput and x.witnessed = f.witnessed) and
    (k.(c.code) = k.(q.(p.on).code) implies k.(a.readOf.code) = k.(c.code))
  and (f in IsUnresolved or k.(c.code) = k.(q.(p.on).code)) }
/* a run that ended did not see a claim met at a tier that this run has too, which is neither read nor met by this run, at the minimum of then */
pred missedUnread[s: State] { taken[s] and let p = s.from, r = s.ofRun | some q: Run, t: (r.(p.tier)).upTo, k: Claim, f: Failure - WithInput |
  q.(p.phase) != Running and t -> k -> f in rows[p, q] and not sat[said[r.(p.records)], k, k.(minAt[q.(p.on), t])] and
  no p.reads.listedRead.f.k & q }

/* **No loss is silent** (P07Oracle). `b0` was the baseline once. The owner read of the loss when the baseline `b` was replaced, at `b0` or later:
 * `b` held the entry, and a list about the commit that took its place has it */
pred told[s: State, h: State, b0: Basis, i: Kind, k: Claim] { some m: s.*from - h.*from | merges[m] and let b = known[m.from.baseline] |
  i -> k not in loses[s, b, b0] and some a: s.reads | a.readOf = m.ofRun.(s.on) and b -> i -> k in a.looserRead }
/* the run that is merged or released loses something of a baseline that there was, and nobody read that */
pred silentLoss[s: State] { taken[s] and let p = s.from, r = s.ofRun | some h: p.*from, i: Kind, k: Claim | let b0 = known[h.baseline] |
  i -> k in loses[p, r, b0] and not told[p, h, b0, i, k] and
  no a: p.reads | a.readOf = r.(p.on) and known[p.baseline] -> i -> k in a.looserRead }
/* the tool cannot compare an entry of the baseline, and the owner did not read its name */
pred notCompared[s: State] { taken[s] and let p = s.from, c = s.ofRun.(p.on), b = known[p.baseline] | some i: Kind, k: Claim |
  i -> k in entries[b.(p.on)] & c.unread and no a: p.reads | a.readOf = c and b -> i -> k in a.looserRead }
pred wrong[s: State] { thaws[s] or unfit[s] or refutedUnread[s] or missedUnread[s] or silentLoss[s] or notCompared[s] }

assert Thaws { (all r: Rules | design[r]) implies no s: State | thaws[s] }
assert Unfit { (all r: Rules | design[r]) implies no s: State | unfit[s] }
assert RefutedUnread { (all r: Rules | design[r]) implies no s: State | refutedUnread[s] }
assert MissedUnread { (all r: Rules | design[r]) implies no s: State | missedUnread[s] }
assert SilentLoss { (all r: Rules | design[r]) implies no s: State | silentLoss[s] }
assert NotCompared { (all r: Rules | design[r]) implies no s: State | notCompared[s] }
/* the shortest way: refuted; a commit without the code, whose list is read; a commit that brings the code back */
pred ReadElsewhere { let n = time/next, a = time/first | a.n.op = Start and a.n.n.op = Admit and a.n.n.n.op = Confirm and a.n.n.n.n.op = Start and
  a.n.n.n.n.n.op = Complete and a.n.n.n.n.n.n.op = Acknowledge and a.n.n.n.n.n.n.n.op = Start and a.n.n.n.n.n.n.n.n.op = Complete and a.n.n.n.n.n.n.n.n.n.op = Merge }
No_thaws: check Thaws for 3 but exactly 9 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 3 Task, 1 Engine, 3 Record, 10 Failure, 1 Level, 0 Asm, 1 Int
No_unfit: check Unfit for 3 but exactly 9 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 3 Task, 1 Engine, 3 Record, 10 Failure, 1 Level, 0 Asm, 1 Int
No_refutedUnread: check RefutedUnread for 3 but exactly 9 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 3 Task, 1 Engine, 3 Record, 10 Failure, 1 Level, 0 Asm, 1 Int
No_missedUnread: check MissedUnread for 3 but exactly 9 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 3 Task, 1 Engine, 3 Record, 10 Failure, 1 Level, 0 Asm, 1 Int
No_silentLoss: check SilentLoss for 3 but exactly 9 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 3 Task, 1 Engine, 3 Record, 10 Failure, 1 Level, 0 Asm, 1 Int
No_notCompared: check NotCompared for 3 but exactly 9 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 3 Task, 1 Engine, 3 Record, 10 Failure, 1 Level, 0 Asm, 1 Int
Stores_StoresNone: run { some r: Rules | r.stores = StoresNone and off[r] = XStores and some s: State | wrong[s] } for 3 but exactly 9 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 3 Task, 1 Engine, 3 Record, 10 Failure, 1 Level, 0 Asm, 1 Int
Stores_NotStopped: run { some r: Rules | r.stores = NotStopped and off[r] = XStores and some s: State | wrong[s] } for 3 but exactly 9 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 3 Task, 1 Engine, 3 Record, 10 Failure, 1 Level, 0 Asm, 1 Int
Stores_NotRunning: run { some r: Rules | r.stores = NotRunning and off[r] = XStores and some s: State | wrong[s] } for 3 but exactly 9 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 3 Task, 1 Engine, 3 Record, 10 Failure, 1 Level, 0 Asm, 1 Int
Stores_StoppedRefutedOnly: run { some r: Rules | r.stores = StoppedRefutedOnly and off[r] = XStores and some s: State | wrong[s] } for 3 but exactly 9 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 3 Task, 1 Engine, 3 Record, 10 Failure, 1 Level, 0 Asm, 1 Int
Binds_AnyRead: run { some r: Rules | r.binds = UntilAnyRead and off[r] = XBinds and ReadElsewhere and some s: State | wrong[s] } for 3 but exactly 10 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 3 Task, 1 Engine, 3 Record, 10 Failure, 1 Level, 0 Asm, 1 Int
Binds_Ancestors: run { some r: Rules | r.binds = AncestorsOnly and off[r] = XBinds and some s: State | wrong[s] } for 3 but exactly 9 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 3 Task, 1 Engine, 3 Record, 10 Failure, 1 Level, 0 Asm, 1 Int
Drops_Promise: run { some r: Rules | r.drops = PromiseLess and off[r] = XDrops and some s: State | wrong[s] } for 3 but exactly 9 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 3 Task, 1 Engine, 3 Record, 10 Failure, 1 Level, 0 Asm, 1 Int
Counts_LastBehind: run { some r: Rules | r.counts = LastBehind and off[r] = XCounts and some s: State | wrong[s] } for 3 but exactly 9 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 3 Task, 1 Engine, 3 Record, 10 Failure, 1 Level, 0 Asm, 1 Int
Counts_LastGreen: run { some r: Rules | r.counts = LastGreen and off[r] = XCounts and some s: State | wrong[s] } for 3 but exactly 9 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 3 Task, 1 Engine, 3 Record, 10 Failure, 1 Level, 0 Asm, 1 Int
Counts_LastReleased: run { some r: Rules | r.counts = LastReleased and off[r] = XCounts and some s: State | wrong[s] } for 3 but exactly 9 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 3 Task, 1 Engine, 3 Record, 10 Failure, 1 Level, 0 Asm, 1 Int
Hears: run { some r: Rules | r.hears = Phase and off[r] = XHears and some s: State | wrong[s] } for 3 but exactly 9 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 3 Task, 1 Engine, 3 Record, 10 Failure, 1 Level, 0 Asm, 1 Int
Accepts: run { some r: Rules | r.accepts_ = Phase and off[r] = XAccepts and some s: State | wrong[s] } for 3 but exactly 9 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 3 Task, 1 Engine, 3 Record, 10 Failure, 1 Level, 0 Asm, 1 Int
ByName: run { some r: Rules | no r.byName and off[r] = XByName and some s: State | wrong[s] } for 3 but exactly 9 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 3 Task, 1 Engine, 3 Record, 10 Failure, 1 Level, 0 Asm, 1 Int
Agree: run { some r: Rules | no r.agree and off[r] = XAgree and some s: State | wrong[s] } for 3 but exactly 9 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 3 Task, 1 Engine, 3 Record, 10 Failure, 1 Level, 0 Asm, 1 Int
Replayed: run { some r: Rules | no r.replayed_ and off[r] = XReplayed and some s: State | wrong[s] } for 3 but exactly 9 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 3 Task, 1 Engine, 3 Record, 10 Failure, 1 Level, 0 Asm, 1 Int
Once: run { some r: Rules | no r.onlyOnce and off[r] = XOnce and some s: State | wrong[s] } for 3 but exactly 9 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 3 Task, 1 Engine, 3 Record, 10 Failure, 1 Level, 0 Asm, 1 Int
LastTier: run { some r: Rules | no r.lastTier and off[r] = XLastTier and some s: State | wrong[s] } for 3 but exactly 9 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 3 Task, 1 Engine, 3 Record, 10 Failure, 1 Level, 0 Asm, 1 Int
WasBaseline: run { some r: Rules | no r.wasBaseline and off[r] = XWasBaseline and some s: State | wrong[s] } for 3 but exactly 9 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 1 Claim, 3 Point, 2 Ev, 3 Min, 2 Promise, 3 Purpose, 3 Task, 1 Engine, 3 Record, 10 Failure, 1 Level, 0 Asm, 1 Int
