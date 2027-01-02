#!/usr/bin/env bash
# Three runs of the translation of the whole file and of the proof, from nothing. Writes raw/times.txt, and says whether the generated files
# are the ones in proof/Translated.
set -euo pipefail
cd "$(dirname "$0")"
WITHOUT=$(cat without.txt); export WITHOUT
{
  for i in 1 2 3; do
    echo "run $i, load $(cut -d' ' -f1-3 /proc/loadavg)"
    ./form.sh file-plain all
    grep -E '^  [0-9.]+ s$|status' raw/file-plain.txt | sed 's/^ */  /'
    for f in Types Funs; do cmp "target/file-plain/Translated/$f.lean" "proof/Translated/$f.lean" && echo "  $f.lean: as committed"; done
    rm -rf target/proof
    ./lean.sh 2>&1 | grep -E '^[A-Za-z/]+: |^[0-9.]+ s$|axioms|error|sorry|refused' | grep -vE 'warning|Note:|Hint:' | sed 's/^/    /'
  done
} | tee raw/times.txt
