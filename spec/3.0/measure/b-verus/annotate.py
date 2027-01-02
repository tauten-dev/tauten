#!/usr/bin/env python3
"""Adds the statement (spec.rs) and the proof to the crate of step 2-loops, inside the macro already: annotate.py IN OUT"""
import sys
s = open(sys.argv[1]).read()
added = []

def sub(a, b):
    global s
    assert s.count(a) == 1, (s.count(a), a)
    s = s.replace(a, b)

def add(before, text):
    """New lines before the line that starts with `before`."""
    sub("\n" + before, "\n" + text + "\n" + before)
    added.append(text)

def ensures(sig, clauses):
    head, out = sig.rsplit(" -> ", 1)
    sub(sig + " {", f"{head} -> (out: {out})\n    {clauses}\n{{")

def loop(head, invariant, opened=""):
    a, b = head.split(" in ")
    sub(head + " {", f"{a} in it: {b}\n        invariant {invariant},\n    {{{opened}")

sub("    match (shown, asked) {", "    proof { lemma_ordered(); if let Minimum::Need { bases, .. } = asked { trust::made_by_its_functions(bases); } }\n    match (shown, asked) {")
# A function that this measurement does not ask about.
sub("pub fn unchecked<'a>", "#[verifier::external_body]\npub fn unchecked<'a>")
ensures("fn is_empty(&self) -> bool", "ensures out == !something(*self)")
sub("matches!(self, Coverage::Sampled { n: 0, .. }) ||", "proof { lemma_something(*self); } matches!(self, Coverage::Sampled { n: 0, .. }) ||")
ensures("pub fn includes(&self, asked: &Coverage) -> bool", "ensures something(*self) && something(*asked) ==> out == covers(*self, *asked)")
sub("        use Coverage::*;\n        match (self, asked) {\n            (a, b) if", "        use Coverage::*;\n        proof { if something(*self) && something(*asked) { lemma_covers(*self, *asked); } }\n        match (self, asked) {\n            (a, b) if")
ensures("pub fn meets(shown: &Evidence, asked: &Minimum) -> bool",
        "requires about(*shown), asks(*asked)\n    ensures out == meeting(*shown, *asked)")
ensures("fn planned(jobs: &[Planned], r: &ValidRecord) -> bool", "ensures out == is_planned(jobs@, *r)")
loop("for p in jobs", "forall|i: int| 0 <= i < it.index() ==> !((#[trigger] jobs@[i]).job == job(*r) && jobs@[i].key == r.found.key)")
ensures("fn first_of<'a>(records: &'a [ValidRecord], job: &Job) -> Option<&'a Record>",
        "ensures match out {\n        None => forall|i: int| 0 <= i < records@.len() ==> self::job(#[trigger] records@[i]) != *job,\n"
        "        Some(f) => f.job == *job && exists|i: int| 0 <= i < records@.len() && (#[trigger] records@[i]).found.record == *f,\n    }")
sub("for r in records { if r.found.record.job == *job { return Some(",
    "for r in it: records\n        invariant forall|i: int| 0 <= i < it.index() ==> self::job(#[trigger] records@[i]) != *job,\n    { if r.found.record.job == *job { return Some(")
ensures("fn differs(records: &[ValidRecord], job: &Job, first: &Record) -> bool",
        "ensures out == exists|i: int| 0 <= i < records@.len() && self::job(#[trigger] records@[i]) == *job && records@[i].found.record != *first")
sub("for r in records { if r.found.record.job == *job && r",
    "for r in it: records\n        invariant forall|i: int| 0 <= i < it.index() ==> !(self::job(#[trigger] records@[i]) == *job && records@[i].found.record != *first),\n    { if r.found.record.job == *job && r")
ensures("fn nothing_asked(owed: &[Obligation]) -> bool", "ensures out == forall|i: int| 0 <= i < owed@.len() ==> (#[trigger] owed@[i]).minimum is Waived")
sub("for o in owed { if o.minimum != ", "for o in it: owed\n        invariant forall|i: int| 0 <= i < it.index() ==> (#[trigger] owed@[i]).minimum is Waived,\n    { if o.minimum != ")
ensures("fn refuted(records: &[ValidRecord], claim: &ClaimId) -> bool", "ensures out == exists|i: int| 0 <= i < records@.len() && refutes(#[trigger] records@[i], *claim)")
sub("for r in records { if r.found.record.job.claim == *claim", "for r in it: records\n        invariant forall|i: int| 0 <= i < it.index() ==> !refutes(#[trigger] records@[i], *claim),\n    { if r.found.record.job.claim == *claim")
ensures("fn shown(records: &[ValidRecord], o: &Obligation) -> bool",
        "requires asks(o.minimum), forall|i: int| 0 <= i < records@.len() ==> about(ev(#[trigger] records@[i]))\n"
        "    ensures out == exists|i: int| 0 <= i < records@.len() && self::job(#[trigger] records@[i]).claim == o.claim && meeting(ev(records@[i]), o.minimum)")
sub("for r in records { if r.found.record.job.claim == o.claim",
    "for r in it: records\n        invariant asks(o.minimum), forall|i: int| 0 <= i < records@.len() ==> about(ev(#[trigger] records@[i])),\n"
    "            forall|i: int| 0 <= i < it.index() ==> !(self::job(#[trigger] records@[i]).claim == o.claim && meeting(ev(records@[i]), o.minimum)),\n    { if r.found.record.job.claim == o.claim")
ensures("pub fn verdict(plan: &Plan, owed: &[Obligation], records: &[ValidRecord], errors: &[RunError]) -> Verdict",
        """requires
        forall|i: int| 0 <= i < records@.len() ==> about(ev(#[trigger] records@[i])),
        forall|i: int| 0 <= i < owed@.len() ==> asks((#[trigger] owed@[i]).minimum),
    ensures match out {
        Verdict::Green(g) => named(g, *plan) && all_of_run(*plan, records@) && judge(owed@, plan.jobs@, records@, errors@),
        Verdict::Red(_) => !(all_of_run(*plan, records@) && judge(owed@, plan.jobs@, records@, errors@)),
    }""")
# The four loops of the function: the list of reasons is empty as long as nothing was wrong.
loop("for e in errors", "red@.len() == it.index()")
loop("for r in records", "red@.len() == 0 <==> errors@.len() == 0 && forall|i: int| 0 <= i < it.index() ==> of_run(*plan, #[trigger] records@[i])")
loop("for p in &plan.jobs", "red@.len() == 0 <==> errors@.len() == 0 && all_of_run(*plan, records@) && forall|j: int| 0 <= j < it.index() ==> concluded(records@, (#[trigger] plan.jobs@[j]).job)")
loop("for o in owed", """red@.len() == 0 <==> errors@.len() == 0 && all_of_run(*plan, records@) && (forall|j: int| 0 <= j < plan.jobs@.len() ==> concluded(records@, (#[trigger] plan.jobs@[j]).job))
                && !(forall|i: int| 0 <= i < owed@.len() ==> (#[trigger] owed@[i]).minimum is Waived) && forall|i: int| 0 <= i < it.index() ==> satisfied(records@, #[trigger] owed@[i]),
            forall|i: int| 0 <= i < records@.len() ==> about(ev(#[trigger] records@[i])),
            forall|i: int| 0 <= i < owed@.len() ==> asks((#[trigger] owed@[i]).minimum)""")
i = s.rindex("}")
s = "#![feature(allocator_ext)]\n" + s[:i] + open(sys.path[0] + "/spec.rs").read() + "}\n"
open(sys.argv[2], "w").write(s)
