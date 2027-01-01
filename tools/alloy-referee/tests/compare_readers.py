#!/usr/bin/env python3
"""Compare the two ways of reading a model: the tokenizer in referee.py and Alloy's parser (tree.py).

Usage: compare_readers.py [LABEL=]MODEL.als... [--table FILE]

Both build an Inventory.  Every difference between the two gets one reason of a closed list, and each
reason is established by computation, not by looking at the kind of field that differs:

  old-coarse    the old clause is cut into finer ones, at `;`, at a `let` without a bar, or between two
                formulas on one line.  Checked: every token of the old clause is in a new one, or is a
                connective, a bracket, or part of the binders and guards recorded with a new one.
  old-name      the old reader took a name for a predicate that Alloy resolves to something else, or the
                reverse.  Checked: the tree file says so, name by name, and the difference is gone when the
                old reader gets Alloy's answer for names.
  old-spelling  two formulas get one normal form in the new inventory and did not in the old one.
                Checked: they have the same words, apart from brackets, `=>` for `implies`, `&&` for `and`,
                the prefix `this/` and the order in which a call or join is written.

Anything else is UNEXPLAINED.  Exits 1 if there is one, or if an old clause is lost.
"""
import argparse
import hashlib
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
sys.dont_write_bytecode = True
import reader  # noqa: E402
import referee  # noqa: E402
import tree  # noqa: E402

INTRO = """# The two readers of a model, compared

Written by `tests/compare_readers.py` (issue #296): the clauses of the tokenizer in `referee.py`
against those read from the tree of Alloy's parser. The script's first lines define the reasons and
say how each is checked. A model of another repository is named `repository@commit:path` and is not
copied here. A model without a row in the second table has equal inventories.

"""
CONNECTIVE = {"and", "&&", ";", "(", ")", "{", "}"}
SAME_WORD = {"=>": "implies", "&&": "and", "||": "or", "<=>": "iff"}
SILENT = {"(", ")", "[", "]", "{", "}", ".", "this", "/", "|"}


def old_model(text, opened):
    libs = []
    for lib in reversed(opened.values()):
        libs.append(referee.Model(lib, tuple(libs)))
    return referee.Model(text, tuple(libs))


def informed(m, new):
    """The old reader again, with Alloy's answer to what each name refers to.  Returns the names
    whose reading changed, as (word, line, whether the tree file says the same as the new reader)."""
    sites = {new.src.at[i][0] for i in new.sites}
    called = {}  # start of a name -> is it a predicate, function or macro of this file; taken from the tree file alone
    for d in new.doc["paragraphs"] + new.doc["commands"]:
        for n in tree.nodes(d) if d["file"] == 0 else ():
            if n["c"] == "ExprVar":
                end = n.get("raw", n["at"])[1]
                called[end - len(n["n"].rpartition("/")[2])] = any(
                    new.targets[i]["kind"] in tree.CALLED and new.targets[i]["file"] == 0 for i in n["to"])
    changed = [(t.s, t.line, called.get(t.a) == (t.a in sites)) for i, t in enumerate(m.toks)
               if (i in m.sites) != (t.a in sites)]
    m.sites, m.fields = {i for i, t in enumerate(m.toks) if t.a in sites}, []
    m._clauses()
    m._graph()
    return changed


def plain(m):
    return json.loads(m.inventory().dumps())


def construct(piece):
    """Which construct gave this piece a place of its own."""
    found = set()
    for kind, span, n in piece["chain"]:
        if span is None:
            found.add("`;`")
        elif kind == "let" and piece["words"][span[1]] != "|":
            found.add("`let` without a bar")
    return found


def match(olds, news, key):
    """Pairs of equal key, in order; then the rest of both sides."""
    left, pairs = {}, []
    for x in news:
        left.setdefault(key(x), []).append(x)
    rest = []
    for x in olds:
        if left.get(key(x)):
            pairs.append((x, left[key(x)].pop(0)))
        else:
            rest.append(x)
    return pairs, rest, [x for xs in left.values() for x in xs]


def differing(x, y, skip=()):
    return sorted(k for k in set(x) | set(y) if k not in skip and x.get(k) != y.get(k))


def compare(path, doc):
    """Result of one model: counts and a list of (reason, where, what)."""
    new = tree.Reading(doc, os.path.dirname(os.path.realpath(path)), referee.SUF)
    inv = json.loads(referee.Inventory(**new.fields()).dumps())
    read = referee.read_model(path)
    before = old_model(read.text, read.opened)
    first = plain(before)
    after = old_model(read.text, read.opened)
    names = informed(after, new)
    old = plain(after)
    found, src = [], new.src

    # names: what Alloy's answer changes in the old reader itself
    changed = sorted({k for a, b in zip(first["clauses"] + first["cmds"], old["clauses"] + old["cmds"]) for k in differing(a, b)}
                     | set(differing(first, old, ("clauses", "cmds", "bodies"))))
    if changed:  # else only the name in a `run P`, which the new reader keeps elsewhere
        ok = names and all(x for _, _, x in names)
        found.append(("old-name" if ok else "UNEXPLAINED", ", ".join(f"`{w}` line {n}" for w, n, _ in names),
                      "changes " + ", ".join(changed)))

    # clauses: same text range or cut into finer ones
    for k in ("text", "body0", "mech", "unclear", "with_clauses", "has_facts"):
        if old[k] != inv[k]:
            found.append(("UNEXPLAINED", k, "differs"))
    if (read.prefix, read.opened) != (inv["prefix"], inv["opened"]):
        found.append(("UNEXPLAINED", "opened modules", "differ"))
    pieces = [{**cl, "chain": x["chain"], "words": src.words, "lo": x["lo"], "hi": x["hi"]} for cl, x in zip(inv["clauses"], new.clauses)]
    same, gone, come = match(old["clauses"], pieces, lambda c: (c["para"], c["a"], c["b"]))
    own = ("id", "canon", "chain", "words", "lo", "hi")
    fine = 0
    for a, b in same:
        d = differing(a, b, own)
        fine += not d
        if d:
            found.append(("UNEXPLAINED", a["id"], "differs in " + ", ".join(d)))
    lost = 0
    for a in gone:
        inside = [b for b in come if b["para"] == a["para"] and a["a"] <= b["a"] and b["b"] <= a["b"]]
        come = [b for b in come if b not in inside]
        lo, hi = src.tokens((a["a"], a["b"]))
        covered = {i for b in inside for i in range(b["lo"], b["hi"] + 1)}
        covered |= {i for b in inside for _, span, _ in b["chain"] if span for i in range(span[0], span[1] + 1)}
        missing = [src.words[i] for i in range(lo, hi + 1) if i not in covered and src.words[i] not in CONNECTIVE]
        why = set().union(*map(construct, inside)) if inside else set()
        tops = [t for bd in inv["bodies"] if bd["para"] == a["para"] for t in bd["tops"] if a["a"] <= t["a"] and t["b"] <= a["b"]]
        if len(tops) > 1:
            why.add("two formulas on one line")
        ok = len(inside) > 1 and not missing and why
        lost += not inside or bool(missing)
        found.append(("old-coarse" if ok else "UNEXPLAINED", f"{a['id']} (line {a['lines'][0]})",
                      f"{len(inside)} clauses, {inside[0]['id']} to {inside[-1]['id']}: {', '.join(sorted(why))}" if inside else "lost"))
    found += [("UNEXPLAINED", b["id"], "has no old clause") for b in come]

    # blocks: compared where no clause was cut
    cut = {a["para"] for a in gone}
    for a, b in zip(old["bodies"], inv["bodies"]):
        d = differing(a, b, ("tops",) if a["para"] in cut else ())
        if d:
            found.append(("UNEXPLAINED", f"block {a['para']}", "differs in " + ", ".join(d)))

    # commands and the conjuncts of asserts
    if len(old["cmds"]) != len(inv["cmds"]):
        found.append(("UNEXPLAINED", "commands", f"{len(old['cmds'])} and {len(inv['cmds'])}"))
    formulas, forms = [], []  # (id, old normal form, new normal form, closed text)
    by_id = {a["id"]: b for a, b in same}
    for a, b, x in zip(old["cmds"], inv["cmds"], new.cmds):
        d = differing(a, b, ("conjuncts", "canons"))
        if d:
            found.append(("UNEXPLAINED", f"command {a['id']}", "differs in " + ", ".join(d)))
        cj = [{**y, "chain": z["chain"], "words": src.words} for y, z in zip(b.get("conjuncts", []), x.get("conjuncts", []))]
        pairs, rest, more = match(a.get("conjuncts", []), cj, lambda c: c["text"])
        for p, q in pairs:
            d = differing(p, q, ("id", "n", "canons", "chain", "words"))
            if d:
                found.append(("UNEXPLAINED", f"conjunct {p['id']}", "differs in " + ", ".join(d)))
            formulas.append((q["id"], p["canons"][0], q["canons"][0], q["text"]))
        why = set().union(*map(construct, more)) if more else set()
        lines = {n for p in rest for n in range(p["lines"][0], p["lines"][1] + 1)}
        if rest or more:
            ok = len(more) > len(rest) > 0 and why and all(set(q["lines"]) <= lines for q in more)
            found.append(("old-coarse" if ok else "UNEXPLAINED", ", ".join(f"conjunct {p['id']}" for p in rest),
                          f"{len(more)} conjuncts: {', '.join(sorted(why))}"))

    # normal forms: only which ones are equal matters
    chains = {x["id"]: x for x in new.clauses}
    for i, b in by_id.items():
        x = chains[b["id"]]
        forms.append((b["id"], next(a["canon"] for a, _ in same if a["id"] == i), b["canon"],
                      " ".join(new.closed(x["chain"], x["lo"], x["hi"]))))
    forms += formulas

    def words(text):
        return sorted(SAME_WORD.get(w, w) for w in text.split() if w not in SILENT)

    for n, (i, a, x, s) in enumerate(forms):
        for j, b, y, t in forms[n + 1:]:
            if (a == b) != (x == y):
                ok = x == y and words(s) == words(t)
                found.append(("old-spelling" if ok else "UNEXPLAINED", f"{i} and {j}", "one normal form" if x == y else "two normal forms"))
    with open(path, "rb") as f:
        sha = hashlib.sha256(f.read()).hexdigest()
    return {"sha": sha, "old": len(old["clauses"]), "new": len(inv["clauses"]), "identical": fine, "lost": lost, "found": found,
            "conjuncts": sum(len(c.get("conjuncts", [])) for c in old["cmds"])}


def table(rows):
    reasons = ("old-coarse", "old-name", "old-spelling", "UNEXPLAINED")
    out = ["| Model | SHA-256 | Clauses before | after | identical | lost | " + " | ".join(reasons) + " |", "|---" + "|--:" * 9 + "|"]
    for label, r in rows:
        n = [sum(f[0] == x for f in r["found"]) for x in reasons]
        out.append(f"| {label} | `{r['sha'][:16]}` | " + " | ".join(str(x) for x in [r["old"], r["new"], r["identical"], r["lost"], *n]) + " |")
    total = [sum(r[k] for _, r in rows) for k in ("old", "new", "identical", "lost")]
    total += [sum(f[0] == x for _, r in rows for f in r["found"]) for x in reasons]
    out.append(f"| {len(rows)} models | | " + " | ".join(map(str, total)) + " |")
    out += ["", "| Model | Reason | Where | What |", "|---|---|---|---|"]
    out += [f"| {label} | {a} | {b} | {c} |" for label, r in rows for a, b, c in r["found"]]
    return "\n".join(out) + "\n"


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("models", nargs="+", metavar="[LABEL=]MODEL")
    ap.add_argument("--table", metavar="FILE", help="write the two Markdown tables here instead of to stdout")
    ap.add_argument("--java", help="as in reader.py")
    args = ap.parse_args()
    rows = []
    with reader.Reader(java=args.java) as r:
        for arg in args.models:
            label, _, path = arg.rpartition("=")
            doc = r.read(path)
            if "error" in doc:
                print(f"{os.path.basename(path)}: Alloy refuses it ({doc['error']['kind']} error), not compared", file=sys.stderr)
                continue
            rows.append((label or os.path.basename(path), compare(path, doc)))
    text = table(rows)
    if args.table:
        with open(args.table, "w") as f:
            f.write(INTRO + text)
    else:
        print(text, end="")
    bad = sum(r["lost"] + sum(f[0] == "UNEXPLAINED" for f in r["found"]) for _, r in rows)
    print(f"{len(rows)} models, {bad} unexplained or lost", file=sys.stderr)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
