-- One quantified block with four clauses, every one needed: the core has four clauses, not one.
sig Node { a, b, c, d, e: set Node }

fact Chain {
  all n: Node | {
    n.a in n.b
    n.b in n.c
    n.c in n.d
    n.d in n.e
  }
}

assert AinE { a in e }

check AinE for 3 expect 0
