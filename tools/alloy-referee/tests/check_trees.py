#!/usr/bin/env python3
"""Run the tree check on every file that the referee generates for these models, without solving.

Usage: check_trees.py MODEL.als... [--out DIR] [--seeds N]

Alloy's answers are replaced by ones computed from a hash of the generated file, in a proportion of
counterexamples that the seed chooses, so that every phase runs on a model of any size.  Files are
written, read back by Alloy's parser and compared as in a real run.  Prints, for each model, how many
files were checked and the time that took; exits 1 when a check fails.
"""
import argparse
import contextlib
import hashlib
import io
import os
import re
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
sys.dont_write_bytecode = True
import referee  # noqa: E402

HOLDS = ("base", "conjuncts.", "conjuncts-part", "selfcheck")  # files in which every check must hold


def solve(seed):
    percent = (15, 50, 85, 3)[seed % 4]

    def answer(self, path):
        with open(path) as f:
            text = f.read()
        got = {}
        for name, kind in re.findall(r"^(referee_cmd_\d+): (run|check)", text, re.M):
            h = hashlib.sha256(f"{seed}\0{name}\0{text}".encode()).digest()[0]
            sat = kind == "run" or not os.path.basename(path).startswith(HOLDS) and h * 100 < percent * 256
            got[name] = "SAT" if sat else "UNSAT"
        os.remove(path)
        return "ok", got, ""

    return answer


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("models", nargs="+", metavar="MODEL")
    ap.add_argument("--out", help="directory on disk for the generated files (default: tests/out)")
    ap.add_argument("--seeds", type=int, default=1)
    args = ap.parse_args()
    base = args.out or os.path.join(HERE, "out")
    os.makedirs(base, exist_ok=True)
    bad = files = 0
    spent = 0.0
    for model in args.models:
        for seed in range(args.seeds):
            checks, real = [], (referee.Runner._exec, referee.tree_check)
            referee.Runner._exec = solve(seed)
            referee.tree_check = lambda m, r: checks.append(real[1](m, r)) or checks[-1]
            err, t0 = io.StringIO(), time.time()
            try:
                with tempfile.TemporaryDirectory(dir=base) as out, contextlib.redirect_stdout(io.StringIO()), \
                        contextlib.redirect_stderr(err):
                    code = referee.main([model, "--out", out, "--quiet"] + READER)
            finally:
                referee.Runner._exec, referee.tree_check = real
            name = os.path.basename(model)
            if not checks:
                print(f"{name}: not read: {err.getvalue().strip()[:200]}")
                break
            c = checks[0]
            files, spent = files + c.checker.count, spent + c.seconds
            failed = code == 2
            bad += failed
            print(f"{name} (seed {seed}): " + (f"FAIL {err.getvalue().strip()}" if failed else
                  f"{c.checker.count} files, {c.checker.nodes} nodes, {c.seconds:.1f}s of {time.time() - t0:.1f}s, "
                  f"{1000 * c.seconds / max(1, c.checker.count):.0f} ms a file"), flush=True)
    print(f"{files} generated files read back in {spent:.0f}s, {bad} runs failed")
    return 1 if bad else 0


READER = ["--reader", "tree"]

if __name__ == "__main__":
    sys.exit(main())
