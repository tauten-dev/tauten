-- The gates stand under `<=>`. Emptying one makes acceptance easier, so Liveness still
-- holds without it; only falsifying it shows that Liveness depends on it.
abstract sig Bool {}
one sig T, F extends Bool {}
sig Item { ok: one Bool, signed: one Bool }
one sig Verdict { accepted: one Bool }

pred gateOk { all i: Item | i.ok = T }
pred gateSigned { all i: Item | i.signed = T }

fact Mechanism { Verdict.accepted = T <=> (gateOk and gateSigned) }

assert Safety { Verdict.accepted = T => no i: Item | i.ok = F or i.signed = F }
assert Liveness { (no i: Item | i.ok = F or i.signed = F) => Verdict.accepted = T }

check Safety for 4 expect 0
check Liveness for 4 expect 0
