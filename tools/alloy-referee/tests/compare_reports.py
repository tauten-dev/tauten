#!/usr/bin/env python3
"""Compare two versions of referee.py on the same models: every solver request and every report.

Usage: compare_reports.py OLD NEW MODEL.als... [--out DIR] [--seeds N] [--new-reader NAME]

OLD and NEW are paths of a referee.py, or git revisions that contain one.  The solver is replaced
by a stand-in whose answer is a function of the whole generated file, so that no Alloy is needed, every
phase runs on a model of any size, and a difference of one byte in any mutant changes later
answers too.  The base runs get the answers the referee expects of a sound model (otherwise it stops
there); every other check is SAT or UNSAT by hash, in a proportion that the seed chooses.

For every model and seed it compares the exit code, the findings on stdout, the sequence of
requests (tag, model text, commands, extra paragraphs), report.json and report.md, byte by byte.
Prints one line per model; exits 1 when anything differs.  `--new-reader tree` gives NEW the option
`--reader tree`, so that one referee.py is compared with itself on both readers.
"""
import argparse
import contextlib
import hashlib
import importlib.util
import io
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True


def load(spec, name, tmp):
    """The module at a path or git revision."""
    path = spec
    if not os.path.isfile(spec):
        text = subprocess.run(["git", "-C", HERE, "show", f"{spec}:./../referee.py"], capture_output=True, check=True)
        path = os.path.join(tmp, name + ".py")
        with open(path, "wb") as f:
            f.write(text.stdout)
    found = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(found)
    sys.modules[name] = mod
    found.loader.exec_module(mod)
    return mod


def stand_in(seed, trace):
    percent = (15, 50, 85, 3)[seed % 4]  # of the checks are SAT

    class Solver:
        version, launched = "stand-in", 0

        def __init__(self, alloy, origin, out, timeout, prefix, heap_gb, log, solver=None, opened_sha=""):
            trace.append(("runner", prefix, opened_sha))

        def run(self, tag, body, cmds):
            trace.append((tag, body, [(c, tuple(e)) for c, e in cmds]))
            res = []
            for cmd, extra in cmds:
                h = hashlib.sha256("\0".join([str(seed), body, cmd, *extra]).encode()).digest()
                sat = cmd.startswith("run") or not (
                    tag in ("base", "conjuncts") or tag.startswith("selfcheck")) and h[0] * 100 < percent * 256
                res.append({"r": "SAT" if sat else "UNSAT", "msg": ""})
            return res

        def kill_all(self):
            pass

    return Solver


def analyse(mod, model, out, seed, extra=()):
    """{what: text} of one run, and the number of solver requests."""
    shutil.rmtree(out, ignore_errors=True)
    trace, so, se, real = [], io.StringIO(), io.StringIO(), mod.Runner
    mod.Runner = stand_in(seed, trace)
    try:
        with contextlib.redirect_stdout(so), contextlib.redirect_stderr(se):
            code = mod.main([model, "--out", out, "--alloy", "stand-in", "--quiet", "--allow-tmpfs", *extra])
    finally:
        mod.Runner = real
    got = {"exit code": str(code), "stdout": so.getvalue(), "stderr": se.getvalue(), "requests": repr(trace)}
    for name in ("report.json", "report.md"):
        path = os.path.join(out, name)
        if os.path.exists(path):
            with open(path, newline="") as f:
                got[name] = f.read()
    shutil.rmtree(out, ignore_errors=True)
    return got, sum(len(t[2]) for t in trace if t[0] != "runner")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("old")
    ap.add_argument("new")
    ap.add_argument("models", nargs="+")
    ap.add_argument("--out", help="scratch directory (default: a temporary one)")
    ap.add_argument("--seeds", type=int, default=4)
    ap.add_argument("--new-reader", choices=("text", "tree"))
    args = ap.parse_args()
    if args.new_reader == "tree":
        sys.path.insert(0, os.path.dirname(HERE))
        import reader
        os.environ["ALLOY_JAR"] = reader.find_jar()  # the stand-in has no JAR beside it
    bad = same = 0
    with tempfile.TemporaryDirectory(dir=args.out) as tmp:
        old, new = load(args.old, "referee_before", tmp), load(args.new, "referee_after", tmp)
        for model in args.models:
            diff, asked, sizes = [], 0, []
            for seed in range(args.seeds):
                (a, n), (b, _) = (analyse(m, model, os.path.join(tmp, "run"), seed, x) for m, x in
                                    ((old, ()), (new, ["--reader", args.new_reader] if args.new_reader else ())))
                diff += [f"{k} (seed {seed})" for k in sorted(set(a) | set(b)) if a.get(k) != b.get(k)]
                asked += n
                sizes.append(f"{len(a.get('report.json', ''))}")
            with open(model, "rb") as f:
                sha = hashlib.sha256(f.read()).hexdigest()[:12]
            bad, same = bad + bool(diff), same + (not diff)
            print(f"{os.path.basename(model)} {sha}: " + ("DIFFERENT: " + ", ".join(diff) if diff else
                  f"identical; {asked} solver requests, report.json {'/'.join(sizes)} bytes, exit {a['exit code']}"), flush=True)
    print(f"{same} models identical, {bad} different")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
