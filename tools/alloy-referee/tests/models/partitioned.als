-- Four per-case facts and one assert over their union: no common text, more than three
-- clauses, and still the assert says exactly what the facts say.
abstract sig Part {}
one sig P1, P2, P3, P4 extends Part {}
sig Val {}
sig Map { f: Part -> Val }

fact Partitioned {
  all m: Map | P1.(m.f) = none
  all m: Map | P2.(m.f) = none
  all m: Map | P3.(m.f) = none
  all m: Map | P4.(m.f) = none
}

assert Disguised { all m: Map | no (P1 + P2 + P3 + P4).(m.f) }

check Disguised for 4 expect 0
