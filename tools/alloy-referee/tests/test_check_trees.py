#!/usr/bin/env python3
"""check_trees.py fails when a model is not read, and when one that must be refused is read.

Usage: test_check_trees.py
"""
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
MODELS = os.path.join(HERE, "models")
GOOD, REFUSED = os.path.join(MODELS, "restate_single.als"), os.path.join(MODELS, "does_not_compile.als")


def main():
    base = os.path.join(HERE, "out")
    os.makedirs(base, exist_ok=True)
    failures = 0
    with tempfile.TemporaryDirectory(dir=base) as out:
        broken = os.path.join(out, "broken.als")
        with open(GOOD) as good, open(broken, "w") as f:
            f.write("this is not alloy {\n" + good.read())
        for what, args, want, text in (
                ("a good model and a refused one", [GOOD, "--refused", REFUSED], 0, "refused, as it must be"),
                ("a model that does not parse", [GOOD, broken], 1, "broken.als: FAIL not read"),
                ("a model that does not exist", [GOOD, os.path.join(out, "no.als")], 1, "no.als: FAIL not read"),
                ("a missing model that must be refused", ["--refused", os.path.join(out, "no.als"), GOOD], 1, "FAIL not read"),
                ("a good model that must be refused", [GOOD, "--refused", GOOD], 1, "FAIL read, and it must be refused")):
            p = subprocess.run([sys.executable, os.path.join(HERE, "check_trees.py"), *args, "--out", out],
                               capture_output=True, text=True)
            ok = p.returncode == want and text in p.stdout
            failures += not ok
            print(f"{what}: {'ok' if ok else f'FAIL exit {p.returncode}, expected {want}: {p.stdout}{p.stderr}'}", flush=True)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
