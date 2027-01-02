#!/usr/bin/env bash
# Measurement B2: the crate of ../a2-lean with a statement and a proof for the other engine, three times each.
#   VERUS_IMAGE=<image> ./run.sh
# lib.rs: the crate alone. v.rs: with the first statement, and what validate, checked and owes_nothing give. w.rs: with the reasons as well.
set -euo pipefail
cd "$(dirname "$0")"
./wrap.sh ../a2-lean/crate/src form
python3 annotate.py target/form/lib.rs target/form/v.rs
python3 reasons.py target/form/v.rs target/form/w.rs
mkdir -p raw
{ echo "the crate alone:"; ./in-image.sh --triggers-mode silent target/form/lib.rs 2>&1 | grep -A2 -E '^error|^verif' || true; } | tee raw/as-is.txt
TIMEFORMAT='  %R s with the start of the container'
for f in v w; do for i in 1 2 3; do
  echo "$f.rs, run $i, load $(cut -d' ' -f1-3 /proc/loadavg)"
  time ./in-image.sh --triggers-mode silent --time target/form/$f.rs 2>&1 | grep -E 'results|total-time|^error' | sed 's/^ */  /'
done; done 2>&1 | tee raw/run.txt
code() { grep -cvE '^\s*(//|$)' "$1" || true; }
added() { { diff "$1" "$2" || true; } | grep '^>' | cut -c3- >target/added; echo "$(wc -l <target/added); without empty lines and comments: $(code target/added)"; }
trusted() { grep -nE '\bassume\b *\(|assume_specification|external_body|external_fn|\baxiom\b|\badmit\b|verifier::|\bunsafe\b' "$1" | grep -vE '^[0-9]+: *//' || echo "  none"; }
{
  echo "lines of the crate: $(wc -l <target/form/lib.rs)"
  echo "lines added or changed for the first statement: $(added target/form/lib.rs target/form/v.rs)"
  echo "  of these in spec.rs: $(wc -l <spec.rs), $(code spec.rs)"
  echo "  the others, by function of the crate:"
  python3 - <<'Q'
import difflib, re, collections
a, b = (open(f"target/form/{n}.rs").read().splitlines() for n in ("lib", "v"))
n = len(open("spec.rs").read().splitlines()); own = b[:len(b) - n - 1] + ["}"]
c, f = collections.Counter(), {}
name = "(none)"
for i, l in enumerate(own):
    m = re.match(r"(?:    )?(?:pub )?fn (\w+)", l); name = m.group(1) if m else name; f[i] = name
for t, _, _, x, y in difflib.SequenceMatcher(None, a, own, False).get_opcodes():
    if t in ("replace", "insert"): c.update(f[i] for i in range(x, y))
print("    " + ", ".join(f"{k} {v}" for k, v in c.items()))
Q
  echo "lines added or changed for the reasons, on top: $(added target/form/v.rs target/form/w.rs)"
  echo "lines taken on trust in w.rs:"; trusted target/form/w.rs
} | tee raw/sizes.txt
