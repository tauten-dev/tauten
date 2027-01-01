/*
 * tauten under itself (page 11 of the 3.0 architecture): a tool is built from a source, and the
 * source is judged by tools. The question is the circle: can a wrong tool pass itself, and what
 * stops it?
 *
 * A `Defect` is one thing that can be wrong in a source. A defect in tauten's own source can make
 * the tool built from it blind: `blinds` says to which defects. So a tool can be blind to the very
 * defect that blinds it.
 */
module Stages

sig Defect {
  blinds: set Defect,                // a tauten with this defect in its source does not see these
  family: lone Family                // the kind of claim under which a tauten reports it; none when
}                                    // no rule or law speaks of it (a rule that reports nothing)
sig Family {}
sig KernelDefect in Defect {}        // in the verdict, the propagation or the comparison (11.3)
sig Planted in Defect {}             // some entry test plants it and requires red
sig Shown in Defect {}               // a metamorphic test on the built binary shows it

sig Source { has: set Defect, asks: set Family }   // `asks`: the kinds of claim its tool derives
sig TautenSource extends Source { lists: set Defect }   // differences the change lists beforehand
sig AdopterSource extends Source {}

/* A tool is what the compiler made of a source. */
fun sees[t: TautenSource]: set Defect { { d: Defect | d.family in t.asks } - t.has.blinds }
fun res[t: TautenSource, s: Source]: set Defect { s.has & sees[t] }

/* `next` is the candidate for the release after `prev`; `compiled` is how the tool was made. */
one sig Step { prev: lone TautenSource, next: one TautenSource }
fact { Step.prev != Step.next }

abstract sig Breaker {}
one sig B1, B2, B3, B4, B5, Stage0, Metamorphic extends Breaker {}
one sig Used { on: set Breaker }
sig Trust in Breaker {}              // the checks whose own means are right (T1, T6, T8)

/* B3 and B5 compare the claims both results have: "for every claim c in both results". */
fun common[a, b: TautenSource]: set Family { a.asks & b.asks }
pred agree[a, b: TautenSource, s: Source] {
  all d: s.has | d.family in common[a, b] implies (d in res[a, s] iff d in res[b, s]) or d in b.lists
}
pred passes[b: Breaker, p: lone TautenSource, n: TautenSource] {
  b = B1 implies (some p and no res[p, n])
  b = B2 implies no res[n, n]
  b = B3 implies (some p and agree[p, n, n])
  b = B4 implies Planted in sees[n]      // so only what has a kind can be planted
  b = B5 implies (some p and all a: AdopterSource | agree[p, n, a])
  b = Stage0 implies (b in Trust implies no n.has & KernelDefect)
  b = Metamorphic implies (b in Trust implies no n.has & Shown)
}
pred accepted { all b: Used.on | passes[b, Step.prev, Step.next] }
/* A tool that is right: it asks for every kind, and sees everything that has a kind. */
pred right[t: TautenSource] { sees[t] = family.Family }
/* The tool is wrong, and the reason is in its source: it misses something that has a kind. */
pred wrong[t: TautenSource] { some t.has.blinds & family.Family }

// ---------------------------------------------------------------- the circle
/* A wrong tool passes itself. */
run Circle_self_only { Used.on = B2 and accepted and wrong[Step.next] and some Step.next.has } for 4
/* And without its own opinion counting for anything else, nothing else would have to be wrong. */
run Circle_prev_right { Used.on = B2 and accepted and wrong[Step.next] and right[Step.prev] } for 4

/* With everything of the page in use: can a wrong tool still be released? */
pred Full { Used.on = Breaker and Trust = Breaker and some Step.prev and accepted }
pred First { Used.on = Stage0 + B4 and Trust = Breaker and no Step.prev and accepted }
assert Full_no_wrong_tool { Full implies not wrong[Step.next] }
assert Full_prev_right { (Full and right[Step.prev]) implies not wrong[Step.next] }
assert First_no_wrong_tool { First implies not wrong[Step.next] }
/* Theorem S: the previous tool is right on the candidate, and the candidate is stable. */
/* Right on a source: it reports there whatever the definitions have a kind of claim for. */
pred correctOn[t: TautenSource, s: Source] { s.has & family.(t.asks) in sees[t] }
assert TheoremS_here { (Used.on = B1 + B2 + B3 + B4 + B5 and accepted and some Step.prev
  and correctOn[Step.prev, Step.next] and no Step.next.lists) implies
  all d: Step.next.has | some d.family & common[Step.prev, Step.next] implies d in sees[Step.next] }
assert TheoremS_adopters { (Used.on = B1 + B2 + B3 + B4 + B5 and accepted and some Step.prev
  and (all a: AdopterSource | correctOn[Step.prev, a]) and no Step.next.lists) implies
  all a: AdopterSource, d: a.has | some d.family & common[Step.prev, Step.next] implies d in sees[Step.next] }
/* As the page words it: the hypothesis is about the candidate's source only, the conclusion about
 * the adopters too. */
assert TheoremS_as_worded { (Used.on = B1 + B2 + B3 + B4 + B5 and accepted and some Step.prev
  and correctOn[Step.prev, Step.next] and no Step.next.lists) implies
  all a: AdopterSource, d: a.has | some d.family & common[Step.prev, Step.next] implies d in sees[Step.next] }
/* The same claim about a source that is neither. */
assert TheoremS_elsewhere { (Full and correctOn[Step.prev, Step.next] and no Step.next.lists) implies
  all d: Defect | d in sees[Step.prev] implies d in sees[Step.next] }
/* A kind of claim that the new tool no longer derives. */
assert Full_no_kind_dropped { Full implies Step.prev.asks in Step.next.asks }

check Full_no_wrong_tool for 4
check Full_prev_right for 4
check First_no_wrong_tool for 4
check TheoremS_here for 4
check TheoremS_adopters for 4
check TheoremS_as_worded for 4
check TheoremS_elsewhere for 4
check Full_no_kind_dropped for 4

/* What each check catches that no other does: every other check passes, this one does not. */
pred OnlyBy[b: Breaker] {
  Used.on = Breaker - b and Trust = Breaker and some Step.prev and accepted
  wrong[Step.next] and not passes[b, Step.prev, Step.next]
}
run Only_B1 { OnlyBy[B1] } for 4
run Only_B2 { OnlyBy[B2] } for 4
run Only_B3 { OnlyBy[B3] } for 4
run Only_B4 { OnlyBy[B4] } for 4
run Only_B5 { OnlyBy[B5] } for 4
run Only_Stage0 { OnlyBy[Stage0] } for 4
run Only_Metamorphic { OnlyBy[Metamorphic] } for 4
/* The wrong tool is let through by listing the difference it makes. */
run Passed_by_listing { Full and wrong[Step.next] and right[Step.prev] and some Step.next.lists
  and some a: AdopterSource | res[Step.prev, a] != res[Step.next, a] } for 4
run Full_Reachable { Full and right[Step.prev] and right[Step.next] and some Planted
  and some AdopterSource.has and Step.prev != Step.next } for 4
