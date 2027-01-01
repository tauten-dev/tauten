-- The fact and the assert are the same formula.
sig Node { next: lone Node }

fact G {
  no n: Node | n in n.^next
}

assert A {
  no n: Node | n in n.^next
}

check A for 4 expect 0
run {} for 4 expect 1
