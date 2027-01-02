#!/usr/bin/env bash
# Measurement B: the crate of step 2-loops of measurement A, with a statement and a proof for the other engine, three times.
#   VERUS_IMAGE=<image> ./run.sh      after a-lean/step.sh 2-loops
set -euo pipefail
cd "$(dirname "$0")"
./wrap.sh ../a-lean/target/crate-2-loops/src loops
python3 annotate.py target/loops/lib.rs target/loops/v.rs
mkdir -p raw
TIMEFORMAT='  %R s with the start of the container'
for i in 1 2 3; do
  echo "run $i, load $(cut -d' ' -f1-3 /proc/loadavg)"
  time ./in-image.sh --triggers-mode silent --time target/loops/v.rs 2>&1 | grep -E 'results|total-time|total verify|smt-run|^ *total' | sed 's/^ */  /'
done 2>&1 | tee raw/run.txt
code() { grep -cvE '^\s*(//|$)' "$1" || true; }
added() { { diff target/loops/lib.rs target/loops/v.rs || true; } | grep '^>' | cut -c3- >target/added; }
added
{
  echo "lines of the crate: $(wc -l <target/loops/lib.rs); with the statement and the proof: $(wc -l <target/loops/v.rs)"
  echo "lines added or changed: $(wc -l <target/added); without empty lines and comments: $(code target/added)"
  echo "  of these in spec.rs: $(wc -l <spec.rs), $(code spec.rs)"
  sed -n '/^pub mod trust/,/^}/p' spec.rs >target/trust
  echo "  of these taken on trust: $(wc -l <target/trust), $(code target/trust)"
} | tee raw/sizes.txt
