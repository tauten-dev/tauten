-- `;` binds looser than every other operator: `a ; b and c` is `a ; (b and c)`, and
-- `all x: S | p ; q` is `(all x: S | p) ; q`. Each `;` formula is one transition clause.
sig Node {}
one sig W { var x: set Node, var y: set Node }

fact F {
  no W.x ; W.x = Node and some W.x
  always W.y = W.x ; W.y in W.x and some Node
  all n: Node | n not in W.y and some Node ; some Node
}

assert A { no W.x and after some W.x }
assert Order { always W.y in W.x }

check A for 3 but 4 steps expect 0
check Order for 3 but 4 steps expect 0
run R { no W.y ; some W.x } for 3 but 4 steps expect 1
