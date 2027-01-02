#!/usr/bin/env python3
"""Counts what the probe wrote: count.py OUT. Prints numbers and names of the standard library, and no name of the adopter's."""
import collections, pathlib, re, sys

out = pathlib.Path(sys.argv[1])
KERNELS = [
    ("adopter, as written (`no_std`)", "adopter/adopter-kernel.txt", None),
    ("adopter, built with `std`", "std/adopter-kernel.txt", None),
    ("adopter, as written, without the implementations that it writes instead of deriving them", "adopter/adopter-kernel.txt", r"src/(?!convenience)"),
    ("adopter, built with `std`, without those", "std/adopter-kernel.txt", r"src/(?!convenience)"),
    ("sketch batch, its kernel", "sketch/sketch-batch.txt", r"kernel\.rs|types\.rs|decide\.rs"),
    ("sketch batch, whole crate", "sketch/sketch-batch.txt", None),
    ("sketch interactive, its kernel", "sketch/sketch-interactive.txt", r"kernel\.rs"),
    ("sketch interactive, whole crate", "sketch/sketch-interactive.txt", None),
    ("sketch publish, its kernel", "sketch/sketch-publish.txt", r"kernel\.rs"),
    ("sketch publish, whole crate", "sketch/sketch-publish.txt", None),
    ("sketch cargo-tauten, its kernel", "sketch/sketch-cargo-tauten.txt", r"kernel\.rs"),
    ("sketch cargo-tauten, whole crate", "sketch/sketch-cargo-tauten.txt", None),
]

def rule(reason):
    if reason.startswith("no entry for"): return "functions of the library (entries.tsv)"
    if reason.startswith("a local with the type"): return "types of locals (types.tsv)"
    if re.match(r"(\w+Kind::|the drop code)", reason): return "constructs (constructs.tsv)"
    if "that no type argument settles" in reason or "does not resolve" in reason: return "a call that stays open"
    return "other: " + re.sub(r"`[^`]*`", "`_`", reason)

def kind(f):
    f = re.sub(r"^<(.*)$", r"\1", f)
    if re.search(r"(::|^)iter(::|$)|Iterator|::into_iter$|IntoIter|ops::Range", f): return "iterators"
    if re.search(r"string|(::|^)str(::|$)|char|fmt", f): return "strings and formatting"
    if re.search(r"vec|slice|array|collections|Index", f): return "collections"
    if re.search(r"(::|^)num(::|$)|ops::(arith|bit)|<(u|i)(\d+|size)|\b[ui](8|16|32|64|128|size)\b", f): return "arithmetic"
    return "other"

def std(reason): return re.sub(r"\b(alloc|core)::", "std::", reason)

for title, file, only in KERNELS:
    fns, whys, entries = {}, collections.defaultdict(list), {}
    answer = ""
    now = None
    for n, line in enumerate(open(out / file)):
        if line.startswith("answer"): answer = line.split("  ", 1)[1].strip()
        c = line.strip().split("\t")
        if c[0] == "fn":
            now = None
            made = "derived" if c[3] == "derived" else "macro" if "_::" in c[1] else "written"
            # Debug, Display: a function that only formats.
            form = made == "written" and re.search(r"(^|::|>)fmt$", c[1]) is not None
            if not only or re.search(only, c[2].split(":")[0]): now = n; fns[now] = (made, form, c[6:10], c)
        elif c[0] == "why" and c[2] == "unknown" and c[5] == "here" and now is not None: whys[now].append(c[3])
        elif c[0] == "entry" and now is not None: entries.setdefault(c[1], set()).add(c[2])
    print(f"\n## {title}\n{'' if only else answer}")
    for group, test in [("written by hand", lambda m, f: m == "written"), ("  of these, `fmt` of Debug or Display", lambda m, f: f),
                        ("derived by the compiler", lambda m, f: m == "derived"), ("made by another macro", lambda m, f: m == "macro")]:
        g = [v for v in fns.values() if test(v[0], v[1])]
        if not g: continue
        ref = [v for v in g if "unknown" in v[3][4] or v[3][5]]
        own = [v for v in g if v[3][6] == "1"]; below = [v for v in g if v[3][6] == "0" and v[3][7] == "1"]
        shape = [v for v in g if v[3][5] and v[3][6] == "0" and v[3][7] == "0"]
        print(f"{group:40} {len(g):4} functions, {len(ref):4} refused: {len(own)} by their own body, {len(below)} only by what they call, {len(shape)} only by their signature")
    rules, times = collections.defaultdict(set), collections.Counter()
    for name, v in fns.items():
        if v[0] != "written": continue
        for w in whys[name]: rules[rule(w)].add(name); times[rule(w)] += 1
        for s in filter(None, v[3][5].split(",")): rules["signature: " + s].add(name); times["signature: " + s] += 1
    print("rule, for functions written by hand: functions it refuses, times")
    for r, f in sorted(rules.items(), key=lambda x: -len(x[1])): print(f"  {len(f):4} {times[r]:5}  {r}")
    if entries:
        t = collections.defaultdict(collections.Counter)
        for f, s in entries.items(): t[kind(f)][next(iter(s))] += 1
        print("functions of the library that are called: listed, no line, refused by name")
        tot = collections.Counter()
        for k in sorted(t): print(f"  {k:24} {t[k]['listed']:4} {t[k]['no line']:4} {t[k]['refused']:4}"); tot.update(t[k])
        print(f"  {'all':24} {tot['listed']:4} {tot['no line']:4} {tot['refused']:4}")
    top = collections.Counter(); who = collections.defaultdict(set)
    for name, v in fns.items():
        if v[0] != "written": continue
        for w in whys[name]: w = std(w); top[w] += 1; who[w].add(name)
    print("the most frequent reasons, in functions written by hand: times, functions")
    for w, n in top.most_common(16): print(f"  {n:4} {len(who[w]):4}  {w}")
