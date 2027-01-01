-- Orphan is referenced by no fact, assert or command.
sig A { r: lone A }

pred Acyclic { no a: A | a in a.^r }

pred Orphan {
  some A
  all a: A | some a.r
}

fact F { Acyclic }

assert NoSelfLoop { no a: A | a = a.r }

check NoSelfLoop for 3 expect 0
