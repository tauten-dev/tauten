#!/usr/bin/env python3
"""Counts what the probe wrote about answers and raw values, without a name of the adopter's: count.py OUT"""
import collections, pathlib, re, sys
out = pathlib.Path(sys.argv[1])
text = (out / "answers/adopter-kernel.txt").read_text()
print("answers:", re.search(r"^answer  (.*)$", text, re.M).group(1))
rows = [l.strip("\n").strip(" ").split("\t") for l in text.splitlines() if "\tanswer\t" in l or l.strip().startswith("answer\t")]
rows = [r[r.index("answer"):] for r in rows]
def table(title, rs):
    print(f"\n{title}: {len(rs)} functions")
    whole, inside = collections.Counter(), collections.Counter()
    for r in rs:
        for w in set(filter(None, r[4].split(","))): whole[w] += 1
        for w in set(filter(None, r[5].split(","))): inside[w] += 1
    for w in ("a number", "a text", "a collection", "a type inside itself"): print(f"  {w:22} is the answer {whole[w]:4}   stands somewhere in it {inside[w]:4}")
    none = sum(1 for r in rs if not r[5]); only = sum(1 for r in rs if r[5] and r[3] == "0")
    print(f"  {'none of these':22} {none:4}\n  {'one of these, and no position where the rule asks for an outcome':22} {only:4}")
table("all", rows)
table("without the implementations written instead of derived (`convenience`)", [r for r in rows if "convenience" not in r[1]])
table("of those, callable from outside the crate", [r for r in rows if "convenience" not in r[1] and r[2] == "exported"])
text = (out / "raw-values/adopter-kernel.txt").read_text()
print("\nwhere values come in:", re.search(r"^answer  (.*)$", text, re.M).group(1))
why = collections.Counter(re.sub(r"\b(?!std::)[a-z_]+::(\w+::)*[A-Z]\w*", "<a type of the crate>", l.rsplit(": ", 1)[-1]).strip() for l in text.splitlines()[2:] if "`" in l)
for w, n in why.most_common(12): print(f"  {n:4}  {w}")
