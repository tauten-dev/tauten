-- Input for the clause splitter; Alloy runs only its commands, to compare the results.
sig A { f: set A, g: lone A } {
  some f
  g != this
}
sig B, C {}

fact {
  all x: A | x.f != x   // trailing comment with and, or { braces
  /* block
     comment */ some A and no B or some C
  some A implies some B else some C
  no x: A | { x in x.f
              x in x.g }
  all x: A { some x.f
             lone x.g and one x.f }
  let s = A.f | { some s
                  s in A }
  some { x: A | some x.f }
  all x: A |
    some x.f
      and some x.g
  always some A and eventually no B
  some A => {
    some B
  } else {
    some C
  }
  (some A and some B) => (some C and (no A or no B) and
     all x: A | some x.f and some x.g)
}

pred Step[x: A] {
  x.g' = x.f -- effect
  some y: A | y in x.f and
              y != x
  after (some x.f && some x.g)
}

fun notAClause: set A { { x: A | some x.f and some x.g } }
assert AlsoNot { some A and some B }
check AlsoNot for 3
run { some A
      some B } for 3
