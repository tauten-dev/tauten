#!/usr/bin/env python3
"""The lists of the rules, made once from those of the design: convert.py SPEC/FRAGMENT DEFINITIONS TOOLCHAIN OUT

The design names a function by the path that the compiler prints. One such path can stand for several definitions, and it changes
with the crate that prints it (#554). Here each line names one definition. DEFINITIONS is what `tauten-reader --definitions` prints.
A line of the design that names no definition is an error. From then on the lists here are the ones that count."""
import collections, pathlib, sys

spec, definitions, toolchain, out = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2]), sys.argv[3], pathlib.Path(sys.argv[4])

def rows(name):
    return [l.split("\t") for l in (spec / name).read_text().splitlines() if l and not l.startswith("# ")]

named = collections.defaultdict(list)
for line in definitions.read_text().splitlines():
    kind, definition, printed = line.split("\t")
    named[kind, printed].append(definition)

missing = []
def of(kind, printed):
    found = named[kind, printed]
    if not found: missing.append(f"{kind} {printed}")
    return sorted(found)

def write(name, head, lines):
    (out / name).write_text("\n".join(["\t".join(head)] + ["\t".join(l) for l in lines]) + "\n")

write("functions.tsv", ["definition", "status", "effects", "endless", "printed", "why"],
      sorted([d, c[1], c[2], "yes" if c[3] == "iterator" else "no", c[0], c[7]] for c in rows("entries.tsv") for d in of("fn", c[0])))
types = rows("types.tsv")
write("kinds.tsv", ["kind", "data", "body", "why"], [c[:4] for c in types if c[0].startswith("TyKind::")])
write("types.tsv", ["definition", "data", "body", "printed", "why"],
      sorted([d, c[1], c[2], c[0], c[3]] for c in types if not c[0].startswith("TyKind::") for d in of("type", c[0])))
# The step of the prototype has these in its text (attacks/probe/src/rules/effects/fragment.rs, `WITHOUT_END`).
endless = ["std::ops::RangeFrom", "std::iter::Repeat", "std::iter::Cycle", "std::iter::Successors", "std::iter::FromFn", "std::iter::RepeatWith"]
write("endless.tsv", ["definition", "printed"], sorted([d, t] for t in endless for d in of("type", t)))
# An assertion gives `panic`, but for the two checks that never fail in what the other lines allow.
never = {"MisalignedPointerDereference", "NullPointerDereference"}
effect = lambda c: "panic" if c.startswith("AssertKind::") and c.split("::")[1] not in never else "-"
write("constructs.tsv", ["construct", "allowed", "when", "effect", "why"],
      [[c[0], {"unknown": "no"}.get(c[1], c[1]), c[2], effect(c[0]), c[3]] for c in rows("constructs.tsv")])
write("items.tsv", ["item", "decided", "why"],
      [[c[0], "yes" if c[2] == "probe" else "no", f"{c[1].replace("only an allocator that entries.tsv lists; today none", "none is listed")}: {c[4]}"] for c in rows("items.tsv")])
(out / "toolchain.txt").write_text(toolchain + "\n")
if missing: sys.exit("names no definition:\n  " + "\n  ".join(missing))
