-- Names that the frozen assert-side copies must keep apart: `valid` is a predicate and a
-- field, `next` a predicate and a function of an opened module, `held` two predicates and
-- a bound variable.
open util/ordering[State] as ord

sig State { owner: set Node }
sig Node { valid: set Node }

pred valid[n: Node] {
  n not in n.valid
}
pred next[s: State] {
  some s.owner
}
pred held[n: Node] {
  some owner.n
}
pred held[s: State] {
  lone s.owner
}

fact F {
  all n: Node | valid[n] and held[n]
  all s: State | next[s] and s.held
}

assert A {
  all n: Node | valid[n] and n.held
  all n: Node | all held: Node | held in n.valid implies held != n
  all s: State | this/next[s] and held[s] and s not in ord/next[s]
}

check A for 3 expect 0
run Reach { some valid } for 3 expect 1
