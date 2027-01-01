#!/usr/bin/env python3
"""Tests of reader.py and AlsTree.java: they need the Alloy JAR and a Java runtime, and solve nothing.

Usage: test_reader.py [--java PATH] [--update]

--update writes the example tree files in tests/trees/ instead of comparing with them.
"""
import argparse
import glob
import json
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
import reader  # noqa: E402

TREES = os.path.join(HERE, "trees")
MODELS = os.path.join(HERE, "models")
EXAMPLES = {"ring": os.path.join(TREES, "ring.als"),                  # the example of the design document
            "constructs": os.path.join(TREES, "constructs.als"),      # one of each construct that is easy to get wrong
            "sequence": os.path.join(MODELS, "sequence.als"),         # a model of the referee's own tests
            "error": os.path.join(MODELS, "does_not_compile.als")}
failures = []


def check(what, ok, detail=""):
    print(f"{what}: {'ok' if ok else 'FAIL ' + detail}", flush=True)
    if not ok:
        failures.append(what)


def examples(r, update):
    for name, model in EXAMPLES.items():
        got, path = reader.pretty(r.read(model)), os.path.join(TREES, name + ".json")
        if update:
            with open(path, "w") as f:
                f.write(got)
        with open(path) as f:
            want = f.read()
        line = next((i for i, (a, b) in enumerate(zip(got.split("\n"), want.split("\n")), 1) if a != b), "last")
        check(f"example {name}", got == want, f"differs from {path} at line {line}")


def nodes(x):
    """Every node of a document with the closest range around it."""
    stack = [(x, None)]
    while stack:
        x, outer = stack.pop()
        if isinstance(x, list):
            stack += [(y, outer) for y in x]
        elif isinstance(x, dict):
            if "c" in x:
                yield x, outer
            own = "c" in x or "kind" in x  # elsewhere `at` is the place of a declared name
            stack += [(y, x.get("at", outer) if own else outer) for y in x.values() if isinstance(y, (dict, list))]


def positions(r):
    """On every test model: tokens cover the text, ranges nest, start and end at tokens, and balance."""
    bad, count = [], 0
    for path in sorted(glob.glob(MODELS + "/*.als") + glob.glob(TREES + "/*.als")):
        doc = r.read(path)
        if "error" in doc:
            continue
        for i, f in enumerate(doc["files"]):
            if f["tokens"] is None:
                continue
            with open(os.path.join(os.path.dirname(path), f["path"]), encoding="utf-8") as g:
                text = g.read()
            starts, ends = {a for a, _ in f["tokens"]}, {b for _, b in f["tokens"]}
            tokens = [text[a:b] for a, b in f["tokens"]]
            if any(t != t.strip() or not t for t in tokens):
                bad.append(f"{path}: a token with white space")
            body = [p for p in doc["paragraphs"] + doc["commands"] if p["file"] == i]
            for n, outer in nodes(body):
                count += 1
                if "at" not in n:
                    if not (n.get("implicit") or n.get("seq") or "let" in n):
                        bad.append(f"{path}: {n['c']} without a range")
                    continue
                a, b = n["at"]
                inside = [text[x:y] for x, y in f["tokens"] if a <= x and y <= b]
                if a not in starts or b not in ends or outer and not outer[0] <= a < b <= outer[1]:
                    bad.append(f"{path}: range {n['at']} of {n['c']}")
                if any(inside.count(o) != inside.count(c) for o, c in ("()", "[]", "{}")):
                    bad.append(f"{path}: {text[a:b]!r} is not balanced")
                name = "".join(text[slice(*n.get("raw", n["at"]))].split())  # `P[]` is the name P, its range the call
                if n["c"] == "ExprVar" and name != n["n"]:
                    bad.append(f"{path}: name {n['n']} at {text[a:b]!r}")
    check(f"positions ({count} nodes)", count > 1000 and not bad, "; ".join(bad[:5]))


def refusals(out, java):
    """Each thing that is missing or wrong is exit 2 with a message that says what to do."""
    jar = reader.find_jar()
    model = EXAMPLES["ring"]
    empty = os.path.join(out, "empty")
    os.makedirs(empty)
    plain = {k: v for k, v in os.environ.items() if k not in ("JAVA_HOME", "ALLOY_JAR", "ALS_TREE_CLASSES", "ALLOY_BIN")}

    def refused(what, args, *words, **env):
        p = subprocess.run([sys.executable, os.path.join(HERE, "..", "reader.py"), "read", model, *args],
                           capture_output=True, text=True, env={**plain, **env})
        ok = p.returncode == 2 and not p.stdout and all(w in p.stderr for w in words)
        check(f"refused: {what}", ok, f"exit {p.returncode}: {p.stderr[-500:]}")

    lone = os.path.join(out, "lone.jar")  # no runtime beside it
    shutil.copyfile(jar, lone)
    other = os.path.join(out, "other.jar")
    shutil.copyfile(jar, other)
    with open(other, "ab") as f:
        f.write(b"\0")
    fake = os.path.join(out, "alloy")
    with open(fake, "w") as f:
        f.write("#!/bin/sh\necho 6.1.0.0\n")
    os.chmod(fake, 0o755)
    use = ["--java", java] if java else []
    refused("no JAR", [], "no Alloy JAR", "--alloy-jar", "$ALLOY_JAR", PATH=empty)
    refused("an unlisted JAR", ["--alloy-jar", other], reader.sha256(other), "--unpinned-alloy", "6.2.0.202501090817")
    refused("no Java runtime", ["--alloy-jar", lone], "no Java 17 or later", "--java", PATH=empty)
    refused("classes of another source", ["--alloy-jar", jar, *use], "build --to", ALS_TREE_CLASSES=empty)
    refused("a launcher of another version", ["--alloy-jar", jar, "--alloy", fake, *use], "6.1.0.0", "one installation")
    check("accepted with --unpinned-alloy", reader.check_pin(other, unpinned=True) == reader.sha256(other))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--java", help="as in reader.py")
    ap.add_argument("--update", action="store_true", help="write the example tree files")
    args = ap.parse_args()
    base = os.path.join(HERE, "out")
    os.makedirs(base, exist_ok=True)
    try:
        with reader.Reader(java=args.java) as r, tempfile.TemporaryDirectory(dir=base) as out:
            print(f"JAR {r.jar_sha}\nJava {r.java}")
            examples(r, args.update)
            positions(r)
            refusals(out, args.java)
    except reader.ReaderError as e:
        print(f"test_reader: error: {e}", file=sys.stderr)
        return 2
    print(f"{len(failures)} failure(s)")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
