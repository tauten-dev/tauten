-- The fact assumes predicate P and the assert concludes the same predicate P.
sig Tag {}
sig Node { next: lone Node, tag: set Tag }

pred P {
  no n: Node | n in n.^next
  all n: Node | lone next.n
  all n: Node | some n.tag
  all t: Tag | lone tag.t
}

fact G { P }

assert A { P }

check A for 3 expect 0
