-- A static sub-theorem next to a transition system. Acyclic needs no transition clause;
-- SeenIsOn is temporal only through the `var` fields of the predicate it calls and its core has none.
sig Layer { below: set Layer }
one sig World { var on: lone Layer, var seen: set Layer }

fact Dag { no l: Layer | l in l.^below }

fact Trace {
  no World.on
  always (World.on' = World.on or some l: Layer | World.on' = l)
}
fact Seen { always World.seen in World.on }

pred seenIsOn { no World.seen - World.on }

assert Acyclic { all l: Layer | l not in l.below.*below }
assert SeenIsOn { seenIsOn }

check Acyclic for 4 expect 0
check SeenIsOn for 4 but 5 steps expect 0
