-- The same equation with its sides swapped, and `no X` for `X = none`.
sig Key { }
sig Item { a, b, c: set Key }

fact F {
  all i: Item | i.a = i.b
  all i: Item | no i.c
  all i: Item | i.a != i.c
}

assert Swapped {
  all x: Item | x.b = x.a
  all x: Item | x.c = none
}

check Swapped for 3 expect 0
