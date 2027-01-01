-- Either fact clause alone gives the assert: each is dead, and the core keeps one of them.
sig Node { succ: lone Node }

fact Shape {
  no n: Node | n in n.^succ
  no iden & succ
}

assert NoSelfLoop { all n: Node | n.succ != n }

check NoSelfLoop for 4 expect 0
