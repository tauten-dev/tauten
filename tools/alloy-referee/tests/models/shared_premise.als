-- Opens a local module. Step is used by the fact and, as a premise, by an inline check:
-- deleting a Step clause changes both sides at once.
open lib/defs

sig Node { succ: lone Node }

pred Step[n: Node] {
  acyclic[succ]
  some n.succ
}

fact F { all n: Node | Step[n] }

check NoSelfLoop { all n: Node | Step[n] implies n != n.succ } for 3 expect 0
