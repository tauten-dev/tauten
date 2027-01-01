-- One of every finding that --allow can accept.
abstract sig Act {}
one sig Go, Stop extends Act {}
one sig World { var on: lone World, var lastStep: one Act }

pred Init { no World.on }
pred GoStep {
  World.on' = World
  World.lastStep' = Go
}
pred StopStep {
  no World.on'
  World.lastStep' = Stop
}
pred Orphan { some World.on }
pred Scenario { eventually some World.on }

fact Trace {
  Init
  always (GoStep or StopStep)
}

assert StartsOff { no World.on }

check StartsOff for 3 but 4 steps expect 0
run Scenario for 3 but 4 steps expect 1
