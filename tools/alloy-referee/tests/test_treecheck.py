#!/usr/bin/env python3
"""Planted faults for the tree check: files that Alloy accepts and that are not what the referee meant.

Usage: test_treecheck.py [--java PATH]
"""
import argparse
import os
import re
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
sys.dont_write_bytecode = True
import reader  # noqa: E402
import referee  # noqa: E402
import tree  # noqa: E402

TRUE, FALSE = referee.TRUE, referee.FALSE
MODEL = """open lib/rule
sig S { r: set S, ok: set S }
sig T { q: set S }
pred ok[x: S] { x not in x.ok and no x.r }
pred two { some r or some ok }
fact F {
  not no S -- some S
  some r => no q
  some r and some q or one T
  all x: S | ok[x] and rule[r]
  two
}
fact G { lone T ; lone S }
assert A { all x: S | ok[x] and (all ok: S | ok in S) }
check A for 3 -- raised
  but 2 T, 4 steps expect 0
run two for 3
"""
RULE = "module lib/rule\npred rule[r: univ -> univ] { no iden & r }\n"


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--java", help="as in reader.py")
    args = ap.parse_args()
    base = os.path.join(HERE, "out")
    os.makedirs(base, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=base) as out, reader.Reader(java=args.java) as r:
        def write(name, text):
            path = os.path.join(out, name)
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, "w") as f:
                f.write(text)
            return path

        write("lib/rule.als", RULE)
        m = referee.read_model(write("m.als", MODEL), r)
        check, by = referee.tree_check(m, r), {cl["text"]: cl for cl in m.clauses}
        a = next(c for c in m.cmds if c["id"] == "A")
        count, failures = [0, 0], []

        def file(body, cmd, extra=()):
            return body + "\n\n" + "\n\n".join(extra) + f"\n\nreferee_cmd_0: {cmd}\n"

        def case(what, want, text, units=(), cmd=a["plain"], extra=(), lib=RULE):
            """`text` was written for `units`, `extra` and `cmd`; want: None or a word of the refusal."""
            write("lib/rule.als", lib)
            path, got = write("g.als", text), None
            try:
                check(path, units, extra, [("referee_cmd_0", cmd)])
            except referee.ToolError as e:
                got = str(e)
            count[want is not None] += 1
            ok = got is None if want is None else got is not None and "g.als" in got and want in got and "Alloy refuses" not in got
            if not ok:
                failures.append(f"{what}: {got or 'not caught'}")
            elif want:
                print(f"caught: {what}: {got.split('what was meant: ')[1][:150]}")

        # files as they are meant to be
        for cl in m.clauses:
            for new in (TRUE, FALSE):
                body = m.with_clause(cl, new)
                case(f"{cl['id']} made {new}", None, file(body, a["plain"]), body.units)
        body = m.mutate(m.no_facts_repl())
        case("no facts", None, file(body, a["plain"]), body.units)
        case("frozen assert", None, file(m.text, a["frozen"], a["extra"]), (), a["frozen"], a["extra"])
        for cj in a["conjuncts"]:
            case(cj["id"], None, file(m.text, cj["plain"]), (), cj["plain"])
            case(f"{cj['id']} frozen", None, file(m.text, cj["frozen"], cj["extra"]), (), cj["frozen"], cj["extra"])

        # a name in a macro's body has a meaning only where the macro is used, but never another one
        text = "sig A { r: set A }\nlet good = { no a: A | a in a.r }\nfact F { good }\nassert T { no A }\ncheck T for 2\n"
        n = referee.read_model(write("n.als", text), r)
        checks, run = (check, referee.tree_check(n, r)), n.cmds[0]["plain"]
        for what, want, body in (("the last use of a macro gone", None, n.mutate(n.no_facts_repl())),
                                 ("a macro with another body", "ALL", n.mutate(n.no_facts_repl()).replace("no a: A", "all a: A"))):
            units, check = n.mutate(n.no_facts_repl()).units, checks[1]
            case(what, want, file(body, run), units, run)
        check = checks[0]

        # an edit at a wrong place
        def at(cl, start, end, new=TRUE, meant=None):
            return file(m.mutate([(start, end, new, None)]), a["plain"]), [(("clause", (meant or cl)["id"]), new)]

        neg, late, mixed = by["not no S"], by["some r => no q"], by["some r and some q or one T"]
        case("an edit that starts one token late", "NOT", *at(neg, neg["a"] + len("not "), neg["b"]))
        case("an edit that starts inside the clause", "IMPLIES", *at(late, late["a"] + len("some r => "), late["b"]))
        case("an edit that ends one operand early", "OR", *at(mixed, mixed["a"], mixed["a"] + len("some r and some q")))
        note = MODEL.index("-- some S") + 3
        case("an edit inside a comment", "the replacement", *at(neg, note, note + len("some S")))
        case("an edit of another clause", "meant NOT", *at(by["two"], neg["a"], neg["b"]))
        case("the wrong constant", "the replacement", file(m.with_clause(neg, FALSE), a["plain"]), [(("clause", neg["id"]), TRUE)])
        case("no edit at all", "the replacement", file(m.text, a["plain"]), [(("clause", neg["id"]), TRUE)])
        # a loose operator after the constant takes in the next line
        case("a text that parses as another tree", "meant", file(m.text.replace("not no S", "(no none) or"), a["plain"]),
             [(("clause", neg["id"]), TRUE)])
        case("an edit one operand of `;` off", "the replacement",
             *at(by["lone T"], by["lone S"]["a"], by["lone S"]["b"], meant=by["lone T"]))

        # paragraphs and opened modules
        erase = next(x for x in m.no_facts_repl() if x[3][1] == "G")
        case("another fact removed", "its name", file(m.mutate([erase]), a["plain"]), [(("erase", "F"), "")])
        case("a fact too many", "paragraphs", file(m.text + "fact { no T }", a["plain"]))
        case("another opened module", "opened file", file(m.text, a["plain"]), lib=RULE.replace("no iden", "some iden"))

        # frozen copies
        def frozen(what, want, old, new):
            extra = [x.replace(old, new) for x in a["extra"]]
            assert extra != list(a["extra"]), what
            case(what, want, file(m.text, a["frozen"], extra), (), a["frozen"], a["extra"])

        frozen("a frozen assert that calls the predicate itself", "ok__frz", "ok__frz[x] and", "ok[x] and")
        frozen("a frozen copy with another bound variable", "meant", "pred ok__frz[x: S] { x not in x.ok and no x.r }",
               "pred ok__frz[x: S] { x not in x.ok and no x.r }\npred more { }")
        frozen("a frozen copy that reads another field", "ok", "no x.r", "no x.ok")
        frozen("a frozen copy whose variable is captured", "x", "all x: S | ok__frz[x] and (all ok: S | ok in S)",
               "all x: S | ok__frz[x] and (all ok: S | x in S)")

        # the same words, another declaration: taken from the tree file, as the words alone cannot show it
        doc = r.read(write("g.als", file(m.text, a["frozen"], a["extra"])))
        names = [n for d in doc["paragraphs"] if d["name"] == "A" + referee.SUF for n in tree.nodes(d["body"]) if n["c"] == "ExprVar"]

        def captured(what, n, other):
            n["to"], was = [next(i for i, t in enumerate(doc["targets"]) if other(t))], n["to"]
            count[1] += 1
            try:
                check.checker.check(doc, (), a["extra"], [("referee_cmd_0", a["frozen"])])
                failures.append(f"{what}: not caught")
            except tree.TreeError as e:
                print(f"caught: {what}: {str(e)[:150]}")
            n["to"] = was

        call = next(n for n in names if n["n"] == "ok" + referee.SUF)
        for t in doc["targets"]:
            if t["name"] == "this/ok":  # the original, under the name of its copy
                doc["targets"].append({**t, "name": t["name"] + referee.SUF})
                break
        captured("a frozen call that reaches the original", call,
                 lambda t: t["name"] == "this/ok" + referee.SUF and t["decl"][0] < len(m.text))
        x = next(n for n in names if n["n"] == "x")
        captured("a bound variable of another paragraph", x,
                 lambda t: t["name"] == "x" and t["decl"] != doc["targets"][x["to"][0]]["decl"])

        # commands
        def command(what, want, old, new, cmd=a["plain"]):
            assert old in cmd, (what, cmd)
            case(what, want, file(m.text, cmd.replace(old, new)), (), cmd)

        command("a scope swallowed by a comment", "scope", " but", " -- but")
        command("a scope without its `but`", "scope", "but 2 T, 4 steps", "but 4 steps")
        command("an exact scope", "scope", "2 T", "exactly 2 T")
        command("a run for a check", "check", "check A", "run two")
        conj = a["conjuncts"][1]["plain"]
        command("a conjunct without its binder's bound", "meant", "x : S", "x : S + S", conj)
        command("a conjunct with another right side", "meant", "ok in S", "ok in T.q", conj)

        stale = re.sub(r"expect 0", "expect 1", m.text)
        case("another expectation", "expect", file(stale, a["plain"]))
    for f in failures:
        print("FAIL " + f)
    print(f"{count[0]} files as meant, {count[1]} planted faults, {len(failures)} failure(s)")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
