-- A lock-protected critical section with a crash adversary. Every guard and effect is needed.
abstract sig Proc {}
one sig P0, P1 extends Proc {}
abstract sig PC {}
one sig Idle, Critical extends PC {}
one sig World {
  var pc: Proc -> one PC,
  var lock: lone Proc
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

assert Mutex {
  always (lone World.pc.Critical and World.lock = World.pc.Critical)
}

check Mutex for 3 but 1..8 steps expect 0
run Reach { eventually some World.pc.Critical } for 3 but 1..8 steps expect 1
