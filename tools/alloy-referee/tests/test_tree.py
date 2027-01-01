#!/usr/bin/env python3
"""Tests of tree.py: normal forms, positive calls, names, scopes, where a formula is entered, and
the whole inventory of every test model (tests/inventories.txt).

Usage: test_tree.py [--java PATH] [--update]

--update writes tests/inventories.txt instead of comparing with it.
"""
import argparse
import glob
import os
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
import reader  # noqa: E402
import tree  # noqa: E402

HEAD = """sig S { r: set S, q: set S }
pred p[x: S] { some x.r }
pred held { some r }
pred calls { held }
"""
# two closed formulas, and whether they must get one normal form
FORMS = [
    ("all a, b: S | a->b in r", "all x, y: S | (x->y in r)", True),
    ("all a, b: S | a->b in r", "all a, b: S | b->a in r", False),
    ("all disj a, b: S | a->b in r", "all a, b: S | a->b in r", False),
    ("some S => no r", "some S implies { no r }", True),
    ("some S => no r", "some S and no r", False),
    ("all s: S | p[s]", "all t: S | t.p", True),
    ("all s: S | s.r = s.q", "all s: S | s.q = s.r", True),
    ("all s: S | s.r in s.q", "all s: S | s.q in s.r", False),
    ("no r", "r = none->none", False),
    ("no S", "none = S", True),
    ("some S", "S != none", True),
    ("let k = S | some k", "let z = S { some z }", True),
    ("always some r", "always (some r)", True),
    ("always some r", "eventually some r", False),
    ("#S = 2", "#S = 3", False),
]
# a fact, and the predicates it may use other than positively
CALLS = [
    ("held", ""), ("not held", "held"), ("held or no S", ""), ("held => no S", "held"), ("no S => held", ""),
    ("held <=> no S", "held"), ("some S => held else no S", ""), ("all s: S | p[s]", ""), ("no s: S | p[s]", "p"),
    ("one s: S | p[s]", "p"), ("let k = S | all s: k | p[s]", ""), ("always held", ""), ("held until no S", "held"),
    ("no S ; held", ""), ("no S => held else held => no S", "held"), ("held or held <=> no S", "held"),
    ("not calls", "calls held"), ("let k = S, j = {x: S | held} | some k", "held"), ("some { s: S | p[s] }", "p"), ("all s: S | s.p", "p"),
]
# a fact, and the texts of its clauses
CLAUSES = [
    ("some S and (no r or no q) and { no q }", ["some S", "( no r or no q )", "{ no q }"]),
    ("some S no r", ["some S", "no r"]),
    ("some S ; no r and no q", ["some S", "no r", "no q"]),
    ("all s: S { s in s.r s in s.q }", ["s in s . r", "s in s . q"]),
    ("let k = S { some k\n no k.r }", ["some k", "no k . r"]),
    ("let j = S, k = j.r | some j and some k", ["some j", "some k"]),
    ("no r => (no q and some S) else no S", ["no r => ( no q and some S ) else no S"]),
    ("no r => (no q and some S)", ["no q", "some S"]),
    ("no s: S | s in s.r and s in s.q", ["no s : S | s in s . r and s in s . q"]),
    ("{ no r\n no q }\n some S", ["no r", "no q", "some S"]),
    ("always (no r and no q)", ["no r", "no q"]),
    ("no r and no q or no S", ["no r and no q or no S"]),
    ("", []),
    ("all s: S | some s and some r ; no q", ["some s", "some r", "no q"]),
    ("always some r => (no q and no S)", ["no q", "no S"]),
    ("S\nnot in r.S\n#S\n! = 1", ["S not in r . S", "# S ! = 1"]),
    ("some S\nnot some r\n!some q\ndisj[S, S]", ["some S", "not some r", "! some q", "disj [ S , S ]"]),
]
NAMES = """open util/ordering[A] as next
sig A { ok, g: one A, h: some A }
pred ok[a: A] { some a }
pred g { some A }
pred over[a: A] { some a }
pred over[a, b: A] { a = b }
fact F { all ok: A | ok in A
  ok[A] and A.ok and this/ok[A] and next/first in A
  all a: A { let g = a | some g
             g }
  some { ok: A | some ok } }
fact { some A } fact { no none }
check { some A } for 3 -- but 9 A
  but 1..8 steps, /* 5 */ exactly
4 A expect 0
"""


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--java", help="as in reader.py")
    ap.add_argument("--update", action="store_true", help="write tests/inventories.txt")
    args = ap.parse_args()
    failures = 0
    base = os.path.join(HERE, "out")
    os.makedirs(base, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=base) as out, reader.Reader(java=args.java) as r:
        def read(text, head=HEAD):
            path = os.path.join(out, "m.als")
            with open(path, "w") as f:
                f.write(head + text)
            doc = r.read(path)
            if "error" in doc:
                raise SystemExit(f"{text}: {doc['error']['message']}")
            return tree.Reading(doc, out, "__frz").fields()

        def listing(path):
            """One line per clause: id, lines, kind, role, context and text; and one per command."""
            m = tree.Reading(r.read(path), os.path.dirname(path), "__frz").fields()
            return [f"== {os.path.basename(path)}"] + [
                f"{c['id']} {c['lines'][0]}-{c['lines'][1]} {c['kind']} {c['role']} [{' '.join(c['context'])}] {c['text']}"
                for c in m["clauses"]] + [f"{c['kind']} {c['id']} {c['scope']}" for c in m["cmds"]]

        def check(what, got, want):
            nonlocal failures
            if got != want:
                failures += 1
                print(f"FAIL {what}: got {got!r}, want {want!r}")

        for a, b, same in FORMS:
            one, two = (next(iter(c["canons"])) for c in read(
                f"assert A {{ {a} }}\nassert B {{ {b} }}\ncheck A for 2\ncheck B for 2\n")["cmds"])
            check(f"normal forms of `{a}` and `{b}` equal", one == two, same)
        for text, want in CALLS:
            check(f"unclear calls in `{text}`", " ".join(sorted(read(f"fact F {{ {text} }}\n")["unclear"])), want)
        for text, want in CLAUSES:
            m = read(f"fact F {{ {text} }}\n")
            check(f"clauses of `{text}`", [c["text"] for c in m["clauses"] if c["para"] == "F"], want)
        m = read(NAMES, "")
        check("references", [c["refs"] for c in m["clauses"] if c["para"] == "F"],
              [[], ["ok"], ["ok"], ["ok"], [], [], ["g"], []])
        check("ids are unique", [c["id"] for c in m["clauses"] if c["para"][0] in "of"],
              ["ok#1", "over#1", "over@L6#1", "fact@L12#1", "fact@L12.2#1"])
        check("a scope without comments", m["cmds"][0]["scope"], "for 3 but 1..8 steps, exactly 4 A")

        models = [p for p in sorted(glob.glob(os.path.join(HERE, "models", "*.als"))) if "error" not in r.read(p)]
        got, path = "\n".join(x for p in models for x in listing(p)) + "\n", os.path.join(HERE, "inventories.txt")
        if args.update:
            with open(path, "w") as f:
                f.write(got)
        with open(path) as f:
            want = f.read()
        check("first line that differs from inventories.txt",
              next((a for a, b in zip(got.split("\n"), want.split("\n")) if a != b), len(got)), len(want))
    print(f"{len(FORMS) + len(CALLS) + len(CLAUSES)} cases, {failures} failure(s)")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
