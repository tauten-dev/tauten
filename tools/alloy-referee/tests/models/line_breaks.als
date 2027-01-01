-- Line breaks inside one formula: a block body or a negated comparison on the next line.
-- disj[...] starts a formula of its own.
sig Node { succ: set Node, twin: lone Node }

fact Shape {
  all n: Node,
      m: n.succ
  {
    n
      not in m.^succ
    n
      !in n.succ
  }
  let t = twin
  {
    all n: Node |
      n
        ! = n.t
  }
  some Node
  disj[succ, twin]
}

assert NoCycle { all n: Node | n not in n.^succ }
assert NoOverlap { no succ & twin }

check NoCycle for 3 expect 0
check NoOverlap for 3 expect 0
run Reach { some succ and some twin } for 3 expect 1
