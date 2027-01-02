/*
 * Histories that the server must not have, each given event by event. On the server as it stands each of them exists.
 */
module Controls
open Server
open util/ordering[State] as time
open util/ordering[Run] as order
fact Sequence { machine  all s: State | s.from = time/prev[s]  one Rules  all r: Rules | design[r] }
/* a commit has the law or not. Each has a claim by its form, and no engine is asked */
one sig Law, Form in Claim {}

fact Small {
  Agreed = Commit and no Law & (Form + ToolPin) and no Form & ToolPin and ToolPin.(Commit.fixed) in Served
  all c: Commit | one ToolPin.(c.fixed) and c.fixed.Hash = ToolPin and no c.relaxed and some Form.(c.promise) and (c.promise).Promise in Form + Law and Form.(c.promise).min in Structural

}
fun s0: lone State { time/first }
fun s1: lone State { s0.(time/next) }
fun s2: lone State { s1.(time/next) }
fun s3: lone State { s2.(time/next) }
fun s4: lone State { s3.(time/next) }
fun s5: lone State { s4.(time/next) }
fun s6: lone State { s5.(time/next) }
fun s7: lone State { s6.(time/next) }
fun s8: lone State { s7.(time/next) }
fun s9: lone State { s8.(time/next) }
fun s10: lone State { s9.(time/next) }
fun s11: lone State { s10.(time/next) }
fun s12: lone State { s11.(time/next) }
fun s13: lone State { s12.(time/next) }
fun s14: lone State { s13.(time/next) }
fun s15: lone State { s14.(time/next) }
fun s16: lone State { s15.(time/next) }
pred begins[s: State, c: Commit, t: Tier] { s.op = Start and s.ofCommit = c and s.atTier = t }
pred ends_[s: State, r: Run] { s.op = Complete and s.ofRun = r and no s.errors }
pred goesOut[s: State, r: Run] { s.op = Publish and s.ofRun = r }
fun u0: Run { order/first } fun u1: Run { u0.(order/next) } fun u2: Run { u1.(order/next) } fun u3: Run { u2.(order/next) } fun u4: Run { u3.(order/next) }
pred whole[a, b, d: State, r: Run, c: Commit] { begins[a, c, TierD] and ends_[b, r] and goesOut[d, r] }
pred has[c: Commit] { some Law.(c.promise) }
/* (a) line 1 has a newer release with a law. Line 2 has joined it before, joins it again, and has no law */
SecondJoin: run { some disj c1, c2, c3, c4, c5: Commit, disj l, m: Line | {
  no c1.behind and c2.behind = c1 and c3.behind = c1 + c2 and c4.behind = c1 + c2 and c5.behind = c1 + c2 + c3
  c1.line = l and c2.line = l and c4.line = l and c3.line = m and c5.line = m
  has[c4] and no Law.((c1 + c2 + c3 + c5).promise)
  whole[s1, s2, s3, u0, c1] and whole[s4, s5, s6, u1, c2] and whole[s7, s8, s9, u2, c3] and whole[s10, s11, s12, u3, c4] and whole[s13, s14, s15, u4, c5]
  released[s15] = c1 + c2 + c3 + c4 + c5 and no s15.reads }
} for 3 but exactly 16 State, 1 Rules, 5 Run, 5 Commit, 6 Basis, 3 Claim, 1 Promise, 1 Need, 2 Hash, 10 Failure, 0 Record, 1 Int expect 1
/* (b) the law comes in with a commit that is not released, goes out on line 2, and a commit of line 3 takes it out again */
UnreleasedParent: run { some disj c1, c2, c3, c4, c5: Commit, disj l, m, n: Line | {
  no c1.behind and c2.behind = c1 and c3.behind = c1 and c4.behind = c1 + c3 and c5.behind = c1 + c3
  c1.line = l and c3.line = l and c2.line = n and c4.line = m and c5.line = n
  has[c3] and has[c4] and no Law.((c1 + c2 + c5).promise)
  whole[s1, s2, s3, u0, c1] and whole[s4, s5, s6, u1, c2] and whole[s7, s8, s9, u2, c4] and whole[s10, s11, s12, u3, c5]
  released[s12] = c1 + c2 + c4 + c5 and no s12.reads }
} for 3 but exactly 13 State, 1 Rules, 4 Run, 5 Commit, 6 Basis, 3 Claim, 1 Promise, 1 Need, 2 Hash, 10 Failure, 0 Record, 1 Int expect 1
/* (c) and (d): a commit without the law is run at this tier and is green. Nobody released it or read its report, and the next one loses nothing against it */
pred mainMoves[t: Tier] { some disj c1, c2, c3: Commit | {
  no c1.behind and c2.behind = c1 and c3.behind = c1 + c2 and Main = Commit and has[c1] and not has[c2] and not has[c3]
  whole[s1, s2, s3, u0, c1] and begins[s4, c2, t] and ends_[s5, u1] and begins[s6, c3, t]
  released[s6] = c1 and no s6.reads and s6.main = u1
  let p = s6, r = u2, q = p.main, c = c3, b = c2 | {
    no lost[c.promise, b.promise, roles[c], roles[b], said[r.(p.records)], said[q.(p.records)], c.fixed, b.fixed, c.relaxed, b.relaxed]
    some lost[c.promise, c1.promise, roles[c], roles[c1], said[r.(p.records)], said[u0.(p.records)], c.fixed, c1.fixed, c.relaxed, c1.relaxed] } } }
MainMovedAtTierC: run { mainMoves[TierC] } for 3 but exactly 7 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 3 Claim, 1 Promise, 1 Need, 2 Hash, 10 Failure, 0 Record, 1 Int expect 1
MainMovedUnread: run { mainMoves[TierD] } for 3 but exactly 7 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 3 Claim, 1 Promise, 1 Need, 2 Hash, 10 Failure, 0 Record, 1 Int expect 1
/* (e) a run finds a counterexample and is stopped before that is run again. The entry says "refuted", the next commit has other code, and is released at 0 */
StoppedBeforeTheReplay: run { some disj c1, c2, c3: Commit, x: Record | {
  no c1.behind and c2.behind = c1 and c3.behind = c1 + c2 and not has[c1] and Law.(c2.promise) = Law.(c3.promise) and has[c2] and Law.(c2.promise).min in Need
  whole[s1, s2, s3, u0, c1] and begins[s4, c2, TierD] and s5.op = Admit and s5.ofRun = u1 and s5.found = x and x.ev in Refuted
  s6.op = Stop and s6.ofRun = u1 and begins[s7, c3, TierD] and s8.op = Admit and s9.op = Admit and ends_[s10, u2] and goesOut[s11, u2]
  Law.(c2.code) != Law.(c3.code) and x.ev.witness in Law.(c2.fails) and released[s11] = c1 + c3 and no s11.reads }
} for 3 but exactly 12 State, 1 Rules, 3 Run, 3 Commit, 4 Basis, 3 Claim, 2 Promise, 3 Need, 3 Ev, 3 Point, 2 Hash, 10 Failure, 3 Record, 1 Level, 0 Asm, 1 Int expect 1
