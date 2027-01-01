-- partitioned.als hidden in an assert with an honest conjunct, behind a predicate whose
-- last clause no check needs, and with one clause in a sig-appended fact.
abstract sig Part {}
one sig P1, P2, P3 extends Part {}
sig Val {}
sig Map { f: Part -> Val, succ: lone Map, seen: set Map }
sig Tagged in Map {} { some succ }

pred Empty {
  all m: Map | P1.(m.f) = none
  all m: Map | P2.(m.f) = none
  all m: Map | P3.(m.f) = none
  all m: Map | m in m.seen
}

fact Partitioned { Empty }
fact Order {
  no m: Map | m in m.^succ
}

assert Mixed {
  all m: Map | no (P1 + P2 + P3).(m.f)
  all m: Tagged | m.succ != m and some m.succ
}

check Mixed for 3 expect 0
