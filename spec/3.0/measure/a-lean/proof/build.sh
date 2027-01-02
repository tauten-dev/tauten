#!/usr/bin/env bash
# Checks the proof in the image: build.sh [FILE...]   (modules in order; default all)
# Lean is called on each file, because lake would want to write beside the packages, which the image keeps read-only.
set -euo pipefail
cd "$(dirname "$0")"
out=../target/proof; mkdir -p $out/Translated
path=$PWD/$out:$PWD/../../../lean/.lake/build/lib/lean:/opt/aeneas/backends/lean/.lake/build/lib/lean
for p in /work/proofs/.lake/packages/*/; do path=$path:$p.lake/build/lib/lean; done
export LEAN_PATH=$path
files=("$@"); [ $# -gt 0 ] || files=(Translated/TypesExternal Translated/Types Translated/FunsExternal Translated/Funs Abstract Loops Verdict Equal Names)
for f in "${files[@]}"; do
  s=$(date +%s.%N)
  lean -j 6 -o "$out/$f.olean" -i "$out/$f.ilean" "$f.lean" || { echo "$f: refused"; exit 1; }
  echo "$f: $(echo "$(date +%s.%N) - $s" | bc 2>/dev/null || awk -v a="$s" -v b="$(date +%s.%N)" 'BEGIN{printf "%.1f", b-a}') s"
done
