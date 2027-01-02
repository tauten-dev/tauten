#!/usr/bin/env python3
"""Adds the statement (spec.rs) and the proof to the crate of ../a2-lean, inside the macro already: annotate.py IN OUT"""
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

# The sets, which are lists here.
ensures("pub fn checked(list: Vec<Hash256>) -> Option<Hashes>", "ensures match out { Some(h) => self::list(h) == list@ && rises(list@), None => !rises(list@) }")
ensures("fn rising(list: &[Hash256]) -> bool", "ensures out == rises(list@)")
sub("    let mut i = 1;\n    while i < list.len() { if", """    let mut i = 1;
    while i < list.len()
        invariant 1 <= i, i <= list@.len() || list@.len() == 0, forall|j: int, k: int| 0 <= j < k < i && k < list@.len() ==> earlier(#[trigger] list@[j], #[trigger] list@[k])
        decreases list@.len() - i
    { proof { assert forall|j: int| 0 <= j < i && earlier(list@[i - 1], list@[i as int]) implies earlier(#[trigger] list@[j], list@[i as int]) by {
            if j < i - 1 { lemma_earlier_goes_on(list@[j], list@[i - 1], list@[i as int]); } } }
      if""")
ensures("fn before(a: &Hash256, b: &Hash256) -> bool", "ensures out == earlier(*a, *b)")
sub("    while i < 32 { if", """    while i < 32
        invariant i <= 32, forall|j: int| 0 <= j < i ==> #[trigger] a.0@[j] == b.0@[j]
        decreases 32 - i
    { proof { if a.0@[i as int] < b.0@[i as int] { assert(differ_at(*a, *b, i as int)); } if b.0@[i as int] < a.0@[i as int] { assert(differ_at(*b, *a, i as int)); lemma_earlier(*b, *a); } }
      if""")
ensures("fn within(a: &[Hash256], b: &[Hash256]) -> bool", "ensures out == subset(a@, b@)")
loop("for x in a", "forall|i: int| 0 <= i < it.index() ==> b@.contains(#[trigger] a@[i])", " proof { assert(a@.contains(*x)); }")
ensures("fn holds(list: &[Hash256], x: &Hash256) -> bool", "ensures out == list@.contains(*x)")
loop("for y in list", "forall|i: int| 0 <= i < it.index() ==> #[trigger] list@[i] != *x")
ensures("fn admits(bases: &[Base], base: &Base) -> bool", "ensures out == bases@.contains(*base)")
loop("for b in bases", "forall|i: int| 0 <= i < it.index() ==> #[trigger] bases@[i] != *base")
ensures("fn is_empty(&self) -> bool", "ensures out == !something(*self)")
sub("matches!(self, Coverage::Sampled { n: 0, .. }) ||", "proof { lemma_something(*self); } matches!(self, Coverage::Sampled { n: 0, .. }) ||")
ensures("pub fn includes(&self, asked: &Coverage) -> bool", "ensures out == (something(*self) && something(*asked) && covers(*self, *asked))")
sub("        use Coverage::*;\n        match (self, asked) {\n            (a, b) if", "        use Coverage::*;\n        proof { if something(*self) && something(*asked) { lemma_covers(*self, *asked); } }\n        match (self, asked) {\n            (a, b) if")
ensures("pub fn meets(shown: &Evidence, asked: &Minimum) -> bool",
        "requires about(*shown), asks(*asked)\n    ensures out == meeting(*shown, *asked)")
ensures("fn planned(jobs: &[Planned], r: &ValidRecord) -> bool", "ensures out == is_planned(jobs@, *r)")
sub("for p in jobs { if p.job == r.", "for p in it: jobs\n        invariant forall|i: int| 0 <= i < it.index() ==> !((#[trigger] jobs@[i]).job == job(*r) && jobs@[i].key == r.found.key),\n    { if p.job == r.")
ensures("fn planned_job<'a>(jobs: &'a [Planned], job: &Job) -> Option<&'a Planned>", "ensures out matches Some(p) ==> p.job == *job && exists|i: int| 0 <= i < jobs@.len() && #[trigger] jobs@[i] == *p")
ensures("pub fn validate(plan: &Plan, found: Found) -> Result<ValidRecord, Invalid>", "ensures out matches Ok(v) ==> found_in(v) == found && of_run(*plan, v) && about(ev(v))")
ensures("fn first_of<'a>(records: &'a [ValidRecord], job: &Job) -> Option<&'a Record>",
        "ensures match out {\n        None => forall|i: int| 0 <= i < records@.len() ==> self::job(#[trigger] records@[i]) != *job,\n"
        "        Some(f) => f.job == *job && exists|i: int| 0 <= i < records@.len() && (#[trigger] records@[i]).found.record == *f,\n    }")
sub("for r in records { if r.found.record.job == *job { return Some(",
    "for r in it: records\n        invariant forall|i: int| 0 <= i < it.index() ==> self::job(#[trigger] records@[i]) != *job,\n    { if r.found.record.job == *job { return Some(")
ensures("fn differs(records: &[ValidRecord], job: &Job, first: &Record) -> bool",
        "ensures out == exists|i: int| 0 <= i < records@.len() && self::job(#[trigger] records@[i]) == *job && !same_record(records@[i].found.record, *first)")
sub("for r in records { if r.found.record.job == *job && r",
    "for r in it: records\n        invariant forall|i: int| 0 <= i < it.index() ==> !(self::job(#[trigger] records@[i]) == *job && !same_record(records@[i].found.record, *first)),\n    { if r.found.record.job == *job && r")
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
        forall|i: int| 0 <= i < records@.len() ==> sorted(ev(#[trigger] records@[i])),
        forall|i: int| 0 <= i < owed@.len() ==> asks((#[trigger] owed@[i]).minimum),
    ensures match out {
        Verdict::Green(g) => named(g, *plan) && all_of_run(*plan, records@) && judge(owed@, plan.jobs@, records@, errors@),
        Verdict::Red(_) => !(all_of_run(*plan, records@) && judge(owed@, plan.jobs@, records@, errors@)),
    }""")
sub("    let mut red: Vec<Reason> = Vec::new();", '''    proof { assert forall|i: int, k: int| 0 <= i < records@.len() && 0 <= k < records@.len()
        implies alike(ev(#[trigger] records@[i]), ev(#[trigger] records@[k])) == same_evidence(ev(records@[i]), ev(records@[k])) by {
            lemma_alike(ev(records@[i]), ev(records@[k])); } }
    let mut red: Vec<Reason> = Vec::new();''')
ensures("fn owes_nothing(f: &Name, owed: &[Obligation]) -> bool", "ensures out == owes_nothing_by(owed@, *f)")
sub("for o in owed { if o.claim.subject", "for o in it: owed\n        invariant forall|i: int| 0 <= i < it.index() ==> ((#[trigger] owed@[i]).claim.subject == *f ==> owed@[i].minimum is Waived),\n    { if o.claim.subject")
# The four loops of the function: the list of reasons is empty as long as nothing was wrong.
loop("for e in errors", "red@.len() == it.index()")
loop("for r in records", "red@.len() == 0 <==> errors@.len() == 0 && forall|i: int| 0 <= i < it.index() ==> of_run(*plan, #[trigger] records@[i])")
sub("    for p in jobs {\n        match", "    for p in it: jobs\n        invariant jobs@ == plan.jobs@, red@.len() == 0 <==> errors@.len() == 0 && all_of_run(*plan, records@) && forall|j: int| 0 <= j < it.index() ==> concluded(records@, (#[trigger] plan.jobs@[j]).job),\n    {\n        match")
loop("for o in owed", """red@.len() == 0 <==> errors@.len() == 0 && all_of_run(*plan, records@) && (forall|j: int| 0 <= j < plan.jobs@.len() ==> concluded(records@, (#[trigger] plan.jobs@[j]).job))
                && !(forall|i: int| 0 <= i < owed@.len() ==> (#[trigger] owed@[i]).minimum is Waived) && forall|i: int| 0 <= i < it.index() ==> satisfied(records@, #[trigger] owed@[i]),
            forall|i: int| 0 <= i < records@.len() ==> about(ev(#[trigger] records@[i])),
            forall|i: int| 0 <= i < owed@.len() ==> asks((#[trigger] owed@[i]).minimum)""")
i = s.rindex("}")
s = s[:i] + open(sys.path[0] + "/spec.rs").read() + "}\n"
open(sys.argv[2], "w").write(s)
