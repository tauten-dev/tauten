#!/usr/bin/env bash
# The seam trace: one claim of the tool and one of a product, from the facts to the comparison, at every tier and in
# every mode. Runs the skeleton, compares what it did with the recorded files, and has Lean compute each result again.
#   check.sh            compare
#   check.sh --update   record what is there now
# The tables and the controls are recorded; the values for Lean are not, because they are long and made anew each time.
set -euo pipefail
cd "$(dirname "$0")"
mode=${1:-}
case $mode in "" | --update) ;; *) echo "usage: check.sh [--update]" >&2; exit 2 ;; esac
export CARGO_TERM_QUIET=true
# Below the directory that the image sees.
got=../lean/.lake/trace
rm -rf "$got" && mkdir -p "$got"
(cd ../sketch && nice -n 10 cargo build --locked -p sketch-cargo-tauten)
failed=0
nice -n 10 ../../../target/sketch/debug/sketch-trace "$got" || { echo "trace: a control did not do what it has to" >&2; failed=1; }
# Each equality is a `#guard`, which fails where the two sides differ. The planted file has the first colour turned.
sed '0,/\] = \.green$/s//] = .red/' "$got/Trace.lean" >"$got/Planted.lean"
{
  echo "Lean computes the results of the runs again, from their plans, records and manifests:"
  ../in-image.sh .. bash -c 'lake build --quiet && lake env lean .lake/trace/Trace.lean' | sed 's/^/  /' || { echo "trace: Lean gets another result" >&2; failed=1; }
} >"$got/lean.txt"
if planted=$(../in-image.sh .. lake env lean .lake/trace/Planted.lean 2>&1); then echo "trace: a wrong colour is not seen" >&2; failed=1
elif [ "$(grep -c ': error: ' <<<"$planted")" != 1 ]; then echo "trace: the planted file fails in another way: ${planted:0:600}" >&2; failed=1
else echo "  the same with the colour of one run turned: refused" >>"$got/lean.txt"; fi

for file in trace.tsv controls.txt handovers.tsv count-inputs.tsv machine.tsv lean.txt; do
  if [ "$mode" = --update ]; then cp "$got/$file" "$file"
  elif ! diff -u "$file" "$got/$file"; then echo "CHANGED: $file" >&2; failed=1; fi
done

[ $failed = 0 ] && echo "trace: every cell and every control is the recorded one" || { echo "trace: FAILED" >&2; exit 1; }
