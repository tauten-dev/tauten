/*
 * The six rules after the rewrite (wiki page 0, `P00Model`, `enqueue`, `whenRunning`): an event that comes while
 * no process runs is lost. The rest is as in `Steps`, with the same questions.
 */
module Steps3
open util/ordering[Conf] as run_

sig State {} one sig S0 in State {}
sig World { sem: Req -> World -> Answer, others: World -> lone Event, silent: set World, power: some World }
abstract sig Input {}
sig Start, Answer, Event extends Input {}
abstract sig Pend {} one sig Off, Idle extends Pend {} sig Req extends Pend {}
abstract sig Act {} one sig Wait, Exit extends Act {} sig Do extends Act { req: one Req }
one sig Kernel { to: State -> Input -> State, act: State -> Input -> Act }
sig Conf { s: one State, w: one World, p: one Pend, q: seq Input }

fact Functions {
  // step returns on every input (the claim "returns")
  all x: State, i: Input | one Kernel.to[x][i] and one Kernel.act[x][i]
}
/* An assumption of its own: the world never refuses to answer. W3 rests on it, see W3_needs_answers. */
pred answers { all x: World, e: Req | some x.sem[e] }
/* A wrong step that may lose the request it decided on. Off in every check but its own. */
lone sig Loses {}
pred start[a, b: Conf] { a.p = Off and a.q.isEmpty
  b.s = S0 and b.w = a.w and b.p = Idle and #b.q = 1 and (b.q).first in Start }
pred kernel[a, b: Conf] { a.p = Idle and not a.q.isEmpty
  b.s = Kernel.to[a.s][(a.q).first] and b.w = a.w
  let r = Kernel.act[a.s][(a.q).first] {
    r in Do implies (b.p = r.req or (some Loses and b.p = Idle)) and b.q = a.q.rest
    r = Wait implies b.p = Idle and b.q = a.q.rest
    r = Exit implies b.p = Off and b.q.isEmpty
  } }
pred perform[a, b: Conf] { a.p in Req and b.s = a.s and b.p = Idle
  some x: Answer | b.w -> x in a.w.sem[a.p] and b.q = a.q.insert[0, x] }
pred othersMove[a, b: Conf] { b.s = a.s and b.p = a.p
  (b.w in a.w.silent and b.q = a.q) or (some x: Event | b.w -> x in a.w.others and (a.p = Off implies b.q = a.q else b.q = a.q.add[x])) }
pred kill[a, b: Conf] { a.p != Off and b.s = S0 and b.w = a.w and b.p = Off and b.q.isEmpty }
pred powerLoss[a, b: Conf] { b.s = S0 and b.w in a.w.power and b.p = Off and b.q.isEmpty }
pred quiet[a, b: Conf] { kernel[a, b] or perform[a, b] }
pred any[a, b: Conf] { start[a, b] or quiet[a, b] or othersMove[a, b] or kill[a, b] or powerLoss[a, b] }
pred moves { let c = run_/first | c.s = S0 and c.p = Off and c.q.isEmpty
  all c: Conf - run_/last | any[c, c.(run_/next)] }

pred aRun { moves and answers and no Loses }

/* Page 0: "when no process runs, somebody starts one, with any command". */
assert Start_when_off { aRun implies all c: Conf | c.p = Off implies c.q.isEmpty }
/* W3: a configuration that is running, and not idle with an empty queue, can go on. */
pred goesOn { all c: Conf | (c.p != Off and not (c.p = Idle and c.q.isEmpty)) implies
  (c.p = Idle implies one Kernel.act[c.s][c.q.first]) and (c.p in Req implies some c.w.sem[c.p]) }
assert W3 { aRun implies goesOn }
/* Quiet progress: a quiet run from a start that can go no further has ended. */
pred quietMoves { let c = run_/first | c.s = S0 and c.p = Idle and #c.q = 1 and c.q.first in Start
  all c: Conf - run_/last | quiet[c, c.(run_/next)] }
pred quietRun { quietMoves and answers and no Loses }
pred idleAtTheEnd { (run_/last).p = Idle and (run_/last).q.isEmpty }
pred neverWaits { Wait not in Kernel.act[State][Input] }
assert Quiet_runs_end { quietRun implies (((run_/last).p = Idle and (run_/last).q.isEmpty) implies (run_/last).p = Off) }
assert Quiet_runs_end_without_wait { (quietRun and Wait not in Kernel.act[State][Input]) implies
  not ((run_/last).p = Idle and (run_/last).q.isEmpty) }

check Start_when_off for 3 but 4 Conf, 3 seq
check W3 for 3 but 5 Conf, 4 seq
run W3_needs_answers { moves and no Loses and not goesOn } for 3 but 5 Conf, 4 seq
check Quiet_runs_end for 3 but 4 Conf, 4 seq
/* The number of configurations is the length of the run, so each length is a question of its own. With five, no run ends
 * idle, whatever the kernel does: a start, then two steps for each request. Four and six are the lengths that can fail. */
check Quiet_runs_end_without_wait for 3 but 4 Conf, 4 seq
check Quiet_runs_end_without_wait for 3 but 5 Conf, 4 seq
check Quiet_runs_end_without_wait for 3 but 6 Conf, 4 seq
run Quiet_if_it_waits { quietMoves and answers and no Loses and idleAtTheEnd } for 3 but 4 Conf, 4 seq
run Quiet_if_it_loses { quietMoves and answers and neverWaits and idleAtTheEnd } for 3 but 4 Conf, 4 seq
run Quiet_if_it_loses_6 { quietMoves and answers and neverWaits and idleAtTheEnd } for 3 but 6 Conf, 4 seq
run Quiet_if_it_waits_6 { quietMoves and answers and no Loses and idleAtTheEnd } for 3 but 6 Conf, 4 seq
/* #407: a move by somebody else between the decision and its effect. Under the six rules it can
 * happen; where one step delivers, decides and acts over one world value it cannot. */
pred gap { some c: Conf - run_/last | c.p in Req and othersMove[c, c.(run_/next)] and c.(run_/next).w != c.w }
pred oneStep { all c: Conf - run_/last | c.p in Req implies perform[c, c.(run_/next)] }
run Gap_six_rules { aRun and gap } for 3 but 5 Conf, 4 seq
run Gap_one_step { aRun and oneStep and gap } for 3 but 5 Conf, 4 seq
run A_second_command_after_a_kill { aRun and some c: Conf - run_/last | kill[c, c.(run_/next)] and
  some d: (c.(run_/next)).*(run_/next) | start[d, d.(run_/next)] } for 3 but 6 Conf, 4 seq
