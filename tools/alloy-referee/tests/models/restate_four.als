-- The assert is the conjunction of the four fact clauses.
sig Tag {}
sig Node { next: lone Node, tag: set Tag }

fact G {
  no n: Node | n in n.^next
  all n: Node | lone next.n
  all n: Node | some n.tag
  all t: Tag | lone tag.t
}

assert A {
  (no n: Node | n in n.^next) and (all n: Node | lone next.n)
    and (all n: Node | some n.tag) and (all t: Tag | lone tag.t)
}

check A for 3 expect 0
