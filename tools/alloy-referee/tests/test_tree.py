#!/usr/bin/env python3
"""Tests of tree.py on one small model: normal forms, positive calls, and where a formula is entered.

Usage: test_tree.py [--java PATH]
"""
import argparse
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
    ("no S ; held", ""), ("some { s: S | p[s] }", "p"), ("all s: S | s.p", "p"),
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
]


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--java", help="as in reader.py")
    args = ap.parse_args()
    failures = 0
    base = os.path.join(HERE, "out")
    os.makedirs(base, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=base) as out, reader.Reader(java=args.java) as r:
        def read(text):
            path = os.path.join(out, "m.als")
            with open(path, "w") as f:
                f.write(HEAD + text)
            doc = r.read(path)
            if "error" in doc:
                raise SystemExit(f"{text}: {doc['error']['message']}")
            return tree.Reading(doc, out, "__frz").fields()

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
    print(f"{len(FORMS) + len(CALLS) + len(CLAUSES)} cases, {failures} failure(s)")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
