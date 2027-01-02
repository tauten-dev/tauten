/*
 * The verdict function of the 3.0 architecture (its wiki page 6, 6.3) and the order on evidence it
 * uses (page 4, 4.2), as plain predicates: no commands here, so that Architecture.als uses the same
 * text that VerdictLaws.als puts the six laws to.
 */
module Verdict

/* `Strength` is a word a result can print for a statement. "Not tied" is a state, not evidence. */
abstract sig Strength {}
one sig NotTied extends Strength {}
abstract sig Ev extends Strength {}
one sig Refuted, Unchecked, Stated, Checked, Proved extends Ev {}
sig OtherHeld extends Ev {}          // other evidence that held: the page's order is partial

fun strong: set Strength { Checked + Proved }
fun held: set Ev { Checked + Proved + OtherHeld }

/* What the page fixes of the policy's order. Nothing is said about two values that held. */
pred policyOrder[le: Ev -> Ev] {
  all e: Ev | e -> e in le
  le.le in le
  Refuted -> Ev in le
  Unchecked -> (Ev - Refuted) in le
  Stated -> (Ev - Refuted - Unchecked) in le
  no le & ((Ev - Refuted) -> Refuted + (Ev - Refuted - Unchecked) -> Unchecked + held -> Stated)
}

/* A claim is a pair: its kind and its subject. `ob` says with what minimum it is owed, `ref` which
 * claims some valid record refutes, `shown` what valid records show, `x` the errors of the run. */
pred sat[ref: univ -> univ, shown: univ -> univ -> Ev, le: Ev -> Ev, k: univ, u: univ, m: Ev] {
  k -> u not in ref
  m = Unchecked or some e: u.(k.shown) | m -> e in le
}
pred verdictGreen[ob: univ -> univ -> Ev, ref: univ -> univ, shown: univ -> univ -> Ev,
                  x: set univ, le: Ev -> Ev] {
  no x
  some ob
  all k: ob.Ev.univ, u: univ.(ob.Ev), m: Ev | k -> u -> m in ob implies sat[ref, shown, le, k, u, m]
}
