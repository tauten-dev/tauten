#!/usr/bin/env bash
# What the verifier refuses in the function as it is written: first as it is, then with the two functions of sets given a meaning.
set -euo pipefail
cd "$(dirname "$0")"
errors() { grep -A2 -E '^error' | grep -vE '^--' || true; }
./wrap.sh ../a-lean/as-is/src as-is
python3 - <<'P'
s = open("target/as-is/lib.rs").read(); t = open("spec.rs").read()
given = "".join(l for l in t[t.index("pub assume_specification"):t.index("/// These follow")].split("\n}\n")[0] + "\n")
k = s.rindex("}")
s = s[:k] + given + "}\n"
open("target/as-is/given.rs", "w").write("#![feature(allocator_ext)]\n" + s)
open("target/as-is/closure.rs", "w").write("#![feature(allocator_ext)]\n" + s.replace(".map(Reason::Error)", ".map(|e| Reason::Error(e))"))
P
for f in lib given closure; do
  echo "== $f"; ./in-image.sh --triggers-mode silent target/as-is/$f.rs 2>&1 | errors || true
done | tee raw/as-is.txt
