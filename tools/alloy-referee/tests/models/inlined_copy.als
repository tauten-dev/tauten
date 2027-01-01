-- The first conjunct is the first Gate clause, inlined with another layout and another
-- bound name. The second conjunct needs two Gate clauses and an induction over calls.
abstract sig Ring {}
one sig Kernel, Edge extends Ring {}
sig Crate {}
sig Proof {}
sig Item { ring: one Ring, calls: set Item, ext: set Crate, proof: lone Proof }

pred Gate {
  all k: Item | k.ring = Kernel implies some k.proof
  all i: Item | i.ring = Kernel implies i.calls.ring in Kernel
  all i: Item | i.ring = Kernel implies no i.ext
}

fact Accepted { Gate }

assert Sound {
  (all it: Item |
       it.ring = Kernel   implies   some it.proof)
  and
  (all i: Item | i.ring = Kernel implies no (i.*calls).ext)
}

check Sound for 4 expect 0
