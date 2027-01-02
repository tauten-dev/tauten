#!/usr/bin/env python3
"""Turns a copy of the crate into a wrong one: wrong.py NAME CRATE. Without arguments, the names. Each is refuted by proof/Wrong/NAME.lean,
which says what is wrong. At least one is in each public function that decides and in each constructor that checks."""
import sys

WRONG = {
    "AnyKey": ("verdict.rs", "    if job.key != found.key {\n", "    if false {\n"),
    "AnyRun": ("verdict.rs", "    if RunId::drawn(found.run) != plan.header.run && !cached {\n", "    if false && !cached {\n"),
    "AnyBase": ("verdict.rs", "        if *base != job.grant.base {\n", "        if false {\n"),
    "AnyCover": ("verdict.rs", "        if !job.grant.cover.includes(cover) {\n", "        if false {\n"),
    "HidesAnAssumption": ("verdict.rs", "        if !within(job.grant.assumes.list(), assumes.list()) {\n", "        if false {\n"),
    "ConflictPasses": ("verdict.rs", "if differs(records, &p.job, first) {", "if false {"),
    "ForgetsTheOwed": ("verdict.rs", "if !owes(owed, &p.job.claim) {", "if false {"),
    "AdmitsAll": ("verdict.rs", "if matches!(validate(plan, f), Ok(())) {", "if true {"),
    "WrongReason": ("verdict.rs", "red.push(Reason::Refuted(o.claim.clone()));", "red.push(Reason::NotShown(o.claim.clone()));"),
    "LastsADraw": ("verdict.rs", "        if r.job.purpose == Purpose::Show {\n", "        if true {\n"),
    "UncheckedIsAll": ("verdict.rs", "        if owes_nothing(f, owed) {\n", "        if true {\n"),
    "MeetsWithAnyBase": ("verdict.rs", "cover.includes(wanted) && admits(bases, base) &&", "cover.includes(wanted) &&"),
    "CountsMembers": ("hashes.rs", "    for x in a {\n        if !holds(b, x) {\n            return false;\n        }\n    }\n    true\n", "    a.len() <= b.len()\n"),
    "AnyDomain": ("coverage.rs", "*domain == *d && *size >= *s", "*size >= *s"),
    "AnyOrder": ("hashes.rs", "if rising(&list)", "if true"),
    "CoversNothing": ("coverage.rs", "if is_empty(&points) {", "if false {"),
    "OneJobTwice": ("verdict.rs", "if distinct(&jobs) {", "if true {"),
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
