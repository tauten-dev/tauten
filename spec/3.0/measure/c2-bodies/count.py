#!/usr/bin/env python3
"""Counts what the two probes wrote: count.py OUT. Prints numbers and names of the standard library, and no name of the adopter's."""
import collections, pathlib, re, sys

out = pathlib.Path(sys.argv[1])
KERNELS = [
    ("adopter, as written (`no_std`)", "adopter/adopter-kernel.txt", None),
    ("adopter, built with `std`", "std/adopter-kernel.txt", None),
    ("adopter, `std`, without `convenience*`", "std/adopter-kernel.txt", r"src/(?!convenience)"),
    ("sketch batch, its kernel", "sketch/sketch-batch.txt", r"kernel\.rs|types\.rs|decide\.rs"),
    ("sketch interactive, its kernel", "sketch/sketch-interactive.txt", r"kernel\.rs"),
    ("sketch publish, its kernel", "sketch/sketch-publish.txt", r"kernel\.rs"),
    ("sketch cargo-tauten, its kernel", "sketch/sketch-cargo-tauten.txt", r"kernel\.rs"),
    ("sketch cargo-tauten, whole crate", "sketch/sketch-cargo-tauten.txt", None),
]
Counter, dd = collections.Counter, collections.defaultdict


def std(name): return re.sub(r"\b(alloc|core)::", "std::", name)


class Kernel:
    def __init__(self, file, only):
        self.fns, self.ends, self.lib, self.nodes = {}, dd(list), dd(list), {}
        self.entries, self.defs = {}, set()
        now = None
        for n, line in enumerate(open(file)):
            c = line.strip().split("\t")
            if c[0] == "fn":
                now = None
                if not only or re.search(only, c[2].split(":")[0]):
                    now = n
                    made = "derived" if c[3] == "derived" else "macro" if "_::" in c[1] else "written"
                    self.fns[n] = (made, [s for s in c[5].split(",") if s], "unknown" in c[4], int(c[8]))
            elif now is None: continue
            elif c[0] == "end": self.ends[now].append((c[2], c[3], c[4], c[5].split(" > ")))
            elif c[0] == "lib": self.lib[now].append(c[1:])
            elif c[0] == "entry": self.entries[c[1]] = c[2]
            elif c[0] == "def": self.defs.add(c[1])
            elif c[0] == "nodes": self.nodes[now] = int(c[2])

    def refused(self, classes, made=None):
        return {f for f, v in self.fns.items() if (not made or v[0] == made) and (v[1] or any(e[0] in classes for e in self.ends[f]))}


ALL = {"Product", "Library", "Missing", "ByName", "Silent", "Limit"}
UPPER = ALL - {"Missing", "ByName"}
ks = {v: [(t, Kernel(out / v / f, o)) for t, f, o in KERNELS] for v in ("before", "after", "after-drops-silent", "after-consts")}


def table(title, head, rows):
    print(f"\n## {title}\n")
    w = [max(len(str(r[i])) for r in [head] + rows) for i in range(len(head))]
    for r in [head] + rows: print("  ".join(str(x).ljust(w[i]) if i == 0 else str(x).rjust(w[i]) for i, x in enumerate(r)))


rows = []
for i, (t, b) in enumerate(ks["before"]):
    a, s, o = ks["after"][i][1], ks["after-drops-silent"][i][1], ks["after-consts"][i][1]
    old = {f for f, v in b.fns.items() if v[2] or v[1]}
    rows.append([t, len(b.fns), len(old), len(a.refused(ALL)), len(a.refused(UPPER)), len(a.refused({"Product"})), len(s.refused(ALL)), len(s.refused(UPPER)), len(o.refused(ALL)), len(o.refused(UPPER)),
                 sum(v[0] == "written" for v in b.fns.values()), sum(b.fns[f][0] == "written" for f in old), len(a.refused(ALL, "written")), len(a.refused(UPPER, "written"))])
table("2. Refused: before; a primitive allowed if listed; every primitive allowed; nothing of the library counted; the same two with the drops of the library not walked, and with its constants walked; and by hand",
      ["kernel", "functions", "before", "listed", "every", "no library", "listed, no drops", "every, no drops", "listed, consts", "every, consts", "by hand", "before", "listed", "every"], rows)

print("\n  refused before and accepted now; accepted before and refused now (a primitive allowed if listed / every primitive allowed)")
for i, (t, b) in enumerate(ks["before"]):
    a = ks["after"][i][1]
    assert [v[0] for v in b.fns.values()] == [v[0] for v in a.fns.values()]
    at = lambda k, fs: {n for n, f in enumerate(k.fns) if f in fs}
    old, l, e = at(b, {f for f, v in b.fns.items() if v[2] or v[1]}), at(a, a.refused(ALL)), at(a, a.refused(UPPER))
    print(f"  {t:42} {len(old - l):4} {len(l - old):4}  / {len(old - e):4} {len(e - old):4}")

rows = []
for t, k in ks["after"]:
    only = Counter()
    for f, v in k.fns.items():
        cs = {e[0] for e in k.ends[f]} | ({"Signature"} if v[1] else set())
        for c in cs: only[c] += 1
        if len(cs) == 1: only["only " + next(iter(cs))] += 1
    rows.append([t] + [f"{only[c]} ({only['only ' + c]})" for c in ("Missing", "ByName", "Library", "Silent", "Limit", "Product", "Signature")])
table("2b. Functions refused for each cause (in brackets: for this cause only)", ["kernel", "primitive off the list", "by name", "in a walked body of the library", "in a silent body", "limit", "own or product body", "signature"], rows)

rows = []
for t, k in ks["after"]:
    lib = {}
    for ls in k.lib.values():
        for l in ls:
            o = lib.setdefault(l[1], [l[2], set(), 0, l[9]])
            o[1].add(l[3]); o[2] = max(o[2], int(l[6]))
    walked = [l for ls in k.lib.values() for l in ls if l[3] in ("walked", "primitive")]
    prim = {l[9] for l in walked if l[3] == "primitive"}
    roots = {l[9] for l in walked if l[3] == "walked"} - prim
    rows.append([t, len(lib), sum(o[0] == "available" for o in lib.values()), sum(o[0] != "available" for o in lib.values()), len(roots), len(prim),
                 max([o[2] for o in lib.values()] or [0]), max(k.nodes.values()), len(k.defs), len(k.entries)])
table("1, 2c. Functions of the library that are reached, by definition; a closure counts by itself in the first three columns and with its function in the next two",
      ["kernel", "reached", "body there", "no body", "walked through", "primitives", "deepest", "most instances below one function", "called by the product: definitions", "printed paths"], rows)

# Over all kernels: the whole crates, so that no function counts twice.
WHOLE = [k for t, k in ks["after"] if t in ("adopter, as written (`no_std`)", "adopter, built with `std`")]
chosen = [k for t, k in ks["after"] if "without" not in t and "whole" not in t]
everything = [l for k in chosen for f in k.lib for l in [(id(k), f, x) for x in k.lib[f]]]
lib, by = {}, dd(set)
for k, f, l in everything:
    lib.setdefault(l[1], l); by[l[1]].add((k, f))
print("\n## 1. Is the body there? Over all kernels, by definition\n")
for why, n in Counter(l[2] for l in lib.values()).most_common(): print(f"  {n:5}  {why}")
deep = dd(int)
for k, f, l in everything:
    if l[3] in ("walked", "primitive"): deep[l[1]] = max(deep[l[1]], int(l[6]))
print("  how deep each is that the walk reaches (bodies of the library from the product's code, itself included): " + ", ".join(f"{d}: {n}" for d, n in sorted(Counter(deep.values()).items())))
print("  of those without one, the ten that most functions of the kernels reach: functions, name, why")
for key, fs in sorted(((k, v) for k, v in by.items() if lib[k][2] != "available"), key=lambda x: (-len(x[1]), x[0]))[:10]:
    print(f"  {len(fs):5}  {lib[key][0]}: {lib[key][2]}")

GROUPS = [
    ("panicking machinery", r"panick|^std::rt::|unwrap_failed|expect_failed|handle_error|slice_index_fail|index::.*fail|_fail$|begin_panic|std::panic"),
    ("formatting", r"fmt|ToString|std::string::.*spec_to_string"),
    ("I/O and the system", r"std::(sys|io|fs|env|process|thread|os|time|sync)::|thread_local|hashmap_random"),
    ("hashing and maps", r"hash|btree|BTree|std::collections"),
    ("allocation, `Vec` and `Box`", r"alloc::|std::alloc|raw_vec|RawVec|std::vec|std::boxed|Box|Vec|std::rc|exchange_malloc"),
    ("comparison", r"std::cmp|compare_bytes|raw_eq|three_way|PartialEq|PartialOrd|std::ops::Ord|discriminant|SliceOrd|memcmp"),
    ("slices, strings and arrays", r"slice|std::str|String|string|char|array|ascii"),
    ("arithmetic", r"std::num|ctpop|ctlz|cttz|_with_overflow|wrapping_|saturating_|unchecked_|rotate|bswap|NonZero|exact_div|disjoint|int_|carrying|std::ops::(arith|bit)|std::iter::range|abs|std::f32|std::f64"),
    ("pointers and addresses", r"std::ptr|NonNull|Unique|std::mem|std::intrinsics|MaybeUninit|size_of|align_of|std::cell|std::hint|std::pin"),
]
def group(name):
    n = std(name)
    return next((g for g, r in GROUPS if re.search(r, n)), "other")


def primitives(kernels):
    p, by = {}, dd(set)
    for k in kernels:
        for f, ls in k.lib.items():
            for l in ls:
                if l[3] == "primitive":
                    key = l[9]
                    if key not in p or l[4] != "unsafe, inlined": p[key] = l
                    by[key].add((id(k), f))
    return p, by


ENTRIES = {std(l.split("\t")[0]) for l in open(pathlib.Path(__file__).parents[2] / "fragment/entries.tsv") if not l.startswith("# ")}
for title, v in (("3. The primitives over all kernels", "after"), ("3b. The same with the drops of the library not walked", "after-drops-silent")):
    kernels = [k for t, k in ks[v] if "without" not in t and "whole" not in t]
    p, by = primitives(kernels)
    names = {std(l[8]) for l in p.values()}
    listed = {std(l[8]) for l in p.values() if std(l[8]) in ENTRIES}
    print(f"\n## {title}\n\n{len(p)} definitions, {len(names)} printed paths; on entries.tsv, by the path with `std::`: {sum(std(l[8]) in listed for l in p.values())} definitions, {len(listed)} paths")
    print("why:", ", ".join(f"{w} {n}" for w, n in Counter(l[4] for l in p.values()).most_common()))
    reasons = Counter(x for l in p.values() for x in {re.sub(r", inlined from .*", ", inlined", w) for w in l[5].split("; ")})
    print("by reason (one can have several):", ", ".join(f"{w} {n}" for w, n in reasons.most_common()))
    sources = Counter(std(m) for l in p.values() if l[4] == "unsafe, inlined" for m in {w.split("inlined from ")[1] for w in l[5].split("; ")})
    print(f"only by what the compiler inlined into them: {sum(l[4] == 'unsafe, inlined' for l in p.values())}, from {len(sources)} functions, of these not among the primitives {len(set(sources) - names)}")
    for m, n in sources.most_common(8): print(f"    into {n:3}  {m}")
    parts = [{std(w.split("inlined from ")[1]) for w in l[5].split("; ")} for l in p.values() if l[4] == "unsafe, inlined"]
    print(f"  only by the text of a panic (`Arguments::from_str`, and `as_bytes` inside it): {sum('std::fmt::Arguments::from_str' in x and x <= {'std::fmt::Arguments::from_str', 'std::str::as_bytes'} for x in parts)}")
    called, paths = set().union(*(k.defs for k in kernels)), {std(e) for k in kernels for e in k.entries}
    print(f"way 1, what the product's code calls: {len(called)} definitions, {len(paths)} printed paths, of these on the list {len(paths & ENTRIES)}")
    print(f"of the {len(paths & ENTRIES)} listed paths that are called, primitives: {len(paths & listed)}; walked through: {len((paths & ENTRIES) - listed)}")
    print(f"primitives that the product's code calls by itself: {len(called & set(p))} definitions")
    print(f"walked through, and no line: {len(called - set(p))} of what is called")
    gs = dd(list)
    for key, l in p.items(): gs[group(l[8])].append(key)
    for g in sorted(gs, key=lambda g: -len(gs[g])):
        print(f"  {len(gs[g]):4}  {g}; on the list {sum(std(p[x][8]) in listed for x in gs[g])}")
    print("  the most reached: functions of the kernels, name, why")
    for key in sorted(p, key=lambda x: (-len(by[x]), x))[:10]: print(f"  {len(by[key]):5}  {std(p[key][8])}: {p[key][4]}: {std(p[key][5])}")
    if v == "after":
        print("  all of them, by group:")
        for g in sorted(gs, key=lambda g: -len(gs[g])):
            print(f"    {g}:")
            for name, n in sorted(Counter(std(p[x][8]) + (" (listed)" if std(p[x][8]) in listed else "") + f": {p[x][4]}: {std(p[x][5])}" for x in gs[g]).items()): print(f"      {name}{f' x{n}' if n > 1 else ''}")

print("\n## 3c. Lines by printed path, in all and not yet on the list: way 1 (what the product's code calls), way 2 (primitives), way 2 without the drops\n")
for i, (t, k) in enumerate(ks["after"]):
    s = ks["after-drops-silent"][i][1]
    sets = [{std(e) for e in k.entries}] + [{std(l[8]) for l in primitives([x])[0].values()} for x in (k, s)]
    print(f"  {t:42} " + "   ".join(f"{len(x):4} {len(x - ENTRIES):4}" for x in sets))


def sort(reason):
    if reason.startswith("a local with the type"): return "a local: " + re.search(r"(TyKind::\w+),$", reason).group(1)
    if "that no type argument settles" in reason or "does not resolve" in reason: return "a call that no type argument settles"
    return re.sub(r"`[^`]*`", "`_`", reason)


print("\n## 4. What is refused inside bodies of the library that are walked: places (definition and construct), functions of the kernels, for how many the only class left\n")
count, blocks, bodies, sole = Counter(), dd(set), dd(set), Counter()
for k in chosen:
    for f, es in k.ends.items():
        mine = {(sort(r), std(b)) for c, r, b, _ in es if c == "Library"}
        for s, b in mine: count[s] += 1; blocks[s].add((id(k), f)); bodies[s].add(b)
        kinds = {s for s, _ in mine}
        if len(kinds) == 1 and not k.fns[f][1] and not any(e[0] in {"Product", "Silent", "Limit"} for e in es): sole[next(iter(kinds))] += 1
print(f"  {len({(s, b) for s in bodies for b in bodies[s]})} places; {len(set().union(*blocks.values())) if blocks else 0} functions of the kernels have one")
for s in sorted(blocks, key=lambda s: -len(blocks[s])): print(f"  {len(bodies[s]):4} {len(blocks[s]):5} {sole[s]:5}  {s}")
print("  the functions of the library whose body blocks most: functions of the kernels, body, what")
body, what = dd(set), dd(set)
for k in chosen:
    for f, es in k.ends.items():
        for c, r, b, _ in es:
            if c == "Library": body[std(b)].add((id(k), f)); what[std(b)].add(sort(r))
for b in sorted(body, key=lambda b: (-len(body[b]), b))[:10]: print(f"  {len(body[b]):5}  {b}: {', '.join(sorted(what[b]))}")

print("\n## 5. Refused, and no function of the library: functions, of these by hand, times (a reason counts once for a function and a body), in the code of the product\n")
for t, k in ks["after"]:
    c, fs = Counter(), dd(set)
    for f, v in k.fns.items():
        for s in v[1]: c["signature: " + s] += 1; fs["signature: " + s].add(f)
        for cl, r, b, way in k.ends[f]:
            if cl in ("Product", "Silent"): c[cl + ": " + sort(r)] += 1; fs[cl + ": " + sort(r)].add(f)
    made = Counter(v[0] for v in k.fns.values()); ref = Counter(k.fns[f][0] for f in k.refused(ALL)); up = Counter(k.fns[f][0] for f in k.refused(UPPER))
    print(f"  {t}: " + ", ".join(f"{m} {made[m]}, refused {ref[m]}, with every primitive {up[m]}" for m in made))
    hand = lambda s: sum(k.fns[f][0] == "written" for f in s)
    for s in sorted(fs, key=lambda s: -len(fs[s]))[:22]: print(f"    {len(fs[s]):4} {hand(fs[s]):4} {c[s]:5}  {s}")

print("\n## 6. The control\n")
for v in ("before", "after", "after-consts"):
    print(f"  {v}")
    text = open(out / v / "control/c2-control.txt").read().split("\n")
    fns = [l.strip().split("\t") for l in text if l.strip().startswith("fn\t")]
    for c in fns:
        name = c[1]
        es = [l.strip().split("\t") for l in text if l.strip().startswith("end\t" + name + "\t")]
        listed = "refused" if "unknown" in c[4] or c[5] else "accepted"
        every = "" if v == "before" else ", every primitive allowed: " + ("refused" if c[5] or any(e[2] in UPPER for e in es) else "accepted")
        print(f"    {name:32} {listed}{every}")
        for e in sorted(es, key=lambda e: (e[2] in ("Missing", "ByName"), e[5].count(" > ")))[:6] if v == "after" else []: print(f"        {e[2]}: {e[3]}\n          {e[5]}")
