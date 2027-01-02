#!/usr/bin/env bash
# Controls: each wrong copy (wrong/NAME.py) goes through the same commands. It has to translate without an axiom; then the proof of the right
# function, unchanged, is tried on it, and proof/Wrong/NAME.lean proves that the statement is false of it. Writes raw/wrong.txt.
set -euo pipefail
cd "$(dirname "$0")"
WITHOUT=$(cat without.txt); export WITHOUT
for p in wrong/*.py; do
  n=$(basename "$p" .py)
  mkdir -p tries; cp "$p" "tries/wrong-$n.py"; ./form.sh "wrong-$n" all; rm "tries/wrong-$n.py"
  echo "== $n: $(sed -n 's/^"""\(.*\)"""$/\1/p' "$p")"
  grep -E 'status|^  (axiom|none|opaque)' "raw/wrong-$n.txt"; rm "raw/wrong-$n.txt"
  rm -rf "target/proof-$n"
  echo "the proof of the right function:"
  { OUT=proof-$n TRANSLATED=../target/wrong-$n ./lean.sh Translated/Types Translated/Funs Abstract Search Statement Loops Verdict Equal Reasons 2>&1 || true; } |
    grep -E ': error|^⊢|^case|refused|depends' | head -5 | cut -c1-220 | sed 's/^/  /'
  # which statement refuses it
  echo "the statement is false of it:"
  { OUT=proof-$n TRANSLATED=../target/wrong-$n ./lean.sh Abstract Search Statement Example Names Unroll "Wrong/$n" 2>&1 || true; } |
    grep -E 'error|refused|refuted_copy' | head -30 | sed 's/^/  /'
done | tee raw/wrong.txt
