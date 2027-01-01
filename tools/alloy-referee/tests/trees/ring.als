sig Node { next: lone Node }
pred acyclic { no n: Node | n in n.^next }
fact Shape {
  acyclic
  all n: Node | lone next.n -- at most one predecessor
}
assert NoSelfLoop { all n: Node | n.next != n }
check NoSelfLoop for 3 -- raised below
  but 4 Node expect 0
run {} for 3
