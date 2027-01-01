module constructs
/* One of each construct whose tree is easy to get wrong: the 𝛼 and the tab	here shift columns. */
open util/ordering[Step] as order
open part/rule[Node] as rule
private abstract sig Node { var link: lone Node, valid: one Mark } { valid in Mark
  some link or no link }
var sig Peer, Other { back: set Node } { some Node or no back }
enum Mark { Red, Green }
one sig Step { }
pred valid[n: Node] { some n.valid }
pred valid[n, m: Node, k: set link.Node] { n != m and m ! in k }
private fun Node.reach[]: set Node { this.^link }
let twice[x, y] = { some x
  some y }
pred linked { some link }
let marks = Red + Green
fact "named by a string" {
  (some Node => no Peer else lone Node) and (no Mark or some marks)
  all disj a, b: Node | a->b in link ; some Peer
  let p = Node, q = p.link | twice[p, q]
  let only = Peer { no only } no order/next.Step
  { some x: Node | valid[x]
    some x, y: Node { x.valid[y, x] } }
}
fact { rule/ok[link'] and this/valid[Node] and Node <: link in link
  #{ n: Node, m: n.link | n in m } = 0x0A or (sum n: Node | #n) >= 10
  no none[] and disj[Node, Peer] && always Node.valid in Mark }
assert Named { always (some Node) => after no reach[Node] until some Peer }
first: check Named for 3 but 2..5 steps, /* note */ exactly 2 Mark,
  4 Int expect 1
run linked for 2 => second: run { some marks }
