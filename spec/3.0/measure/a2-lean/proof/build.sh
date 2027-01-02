#!/usr/bin/env bash
# Checks the proof in the image: [OUT=dir below target] [TRANSLATED=dir] build.sh [FILE...]   (modules in order; default all)
# As in ../../a-lean/proof/build.sh. TRANSLATED is the folder whose Translated/ is used: the right function here, a wrong one for ../wrong.sh.
set -euo pipefail
cd "$(dirname "$0")"
out=../target/${OUT:-proof}; mkdir -p "$out/Translated" "$out/Wrong"
path=$PWD/$out:$PWD/../../../lean/.lake/build/lib/lean:/opt/aeneas/backends/lean/.lake/build/lib/lean
for p in /work/proofs/.lake/packages/*/; do path=$path:$p.lake/build/lib/lean; done
export LEAN_PATH=$path
files=("$@"); [ $# -gt 0 ] || files=(Translated/Types Translated/Funs Abstract Search Statement Loops Verdict Equal Reasons Sorted Validate Names Example Reach Unroll)
TIMEFORMAT='%1R s'
for f in "${files[@]}"; do
  root=.; case $f in Translated/*) root=${TRANSLATED:-.} ;; esac
  echo -n "$f: "
  { time lean -j 6 -o "$out/$f.olean" -i "$out/$f.ilean" --root="$root" "$root/$f.lean" 2>&1; } 2>&1 || { echo "$f: refused"; exit 1; }
done
