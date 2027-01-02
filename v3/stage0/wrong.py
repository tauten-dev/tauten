#!/usr/bin/env python3
"""Turns a copy of the crate into a wrong one: wrong.py NAME CRATE. Without arguments, the names. Each is refuted by proof/Wrong/NAME.lean."""
import sys

WRONG = {
    # `conflictPasses` of the row verdict-wrong (spec/3.0/lean/Spec3/P06Wrong.lean): does not notice that one job has two conclusions.
    "ConflictPasses": ("verdict.rs", "if differs(records, &p.job, first) {", "if false {"),
    # A bound over one set of values is taken for the same bound over another.
    "AnyDomain": ("coverage.rs", "*domain == *d && *size >= *s", "*size >= *s"),
    # A subset by length: is there room for the members of `a` in `b`?
    "CountsMembers": ("hashes.rs", "    for x in a {\n        if !holds(b, x) {\n            return false;\n        }\n    }\n    true\n", "    a.len() <= b.len()\n"),
    # The right colour for a wrong reason: what was refuted is said to be not shown.
    "WrongReason": ("verdict.rs", "red.push(Reason::Refuted(o.claim.clone()));", "red.push(Reason::NotShown(o.claim.clone()));"),
}

if len(sys.argv) == 1:
    print(*WRONG, sep="\n")
    sys.exit()
file, right, wrong = WRONG[sys.argv[1]]
path = f"{sys.argv[2]}/src/{file}"
text = open(path).read()
if text.count(right) != 1:
    sys.exit(f"{sys.argv[1]}: what it changes is {text.count(right)} times in {file}, and not once")
open(path, "w").write(text.replace(right, wrong))
