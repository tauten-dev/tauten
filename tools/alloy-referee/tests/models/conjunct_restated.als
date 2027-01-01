-- Three conjuncts: two are consequences of the transition system, the third copies a fact.
abstract sig Proc {}
one sig P0, P1 extends Proc {}
abstract sig PC {}
one sig Idle, Critical extends PC {}
one sig World {
  var pc: Proc -> one PC,
  var lock: lone Proc,
  var audit: set Proc
}

pred Init {
  Proc.(World.pc) = Idle
  no World.lock
}

pred Enter[p: Proc] {
  no World.lock
  World.pc' = World.pc ++ p -> Critical
  World.lock' = p
}

pred Leave[p: Proc] {
  World.pc[p] = Critical
  World.pc' = World.pc ++ p -> Idle
  no World.lock'
}

-- Adversary: any process may crash at any time; the lock is released only if it held it.
pred Crash[p: Proc] {
  World.pc' = World.pc ++ p -> Idle
  World.lock' = World.lock - p
}

fact Trace {
  Init
  always (some p: Proc | Enter[p] or Leave[p] or Crash[p])
}

fact AuditBound {
  always World.audit in World.pc.Critical
}

assert Safe {
  always lone World.pc.Critical
  always World.lock = World.pc.Critical
  always World.audit in World.pc.Critical
}

check Safe for 3 but 1..8 steps expect 0
