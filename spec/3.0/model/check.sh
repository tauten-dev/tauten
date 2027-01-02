#!/usr/bin/env bash
# The server as a relational model (Server.als, Defs.als) against the Lean text: the same cases for the definitions, and the same
# events for the machine. Lean runs in the image, Alloy on this machine under the memory cap of tools/alloy-referee, two runs at most.
#   check.sh            all traces, and each 397th step of the search with the steps before it
#   SEARCH=N check.sh   each Nth step of the search (1: all, for some hours; 0: none)
#   check.sh --mutants  instead: one wrong word at a time in the two models; each has to be seen
set -euo pipefail
cd "$(dirname "$0")"
case ${1:-} in "" | --mutants) ;; *) echo "usage: check.sh [--mutants]" >&2; exit 2 ;; esac
# Below the directory that the image sees.
out=../lean/.lake/model
mkdir -p "$out"
cp Behaviour.lean "$out/"
python3 definitions.py lean >"$out/Cases.lean"
sed -i "s/^def defaultStride.*/def defaultStride : Nat := ${SEARCH:-397}/" "$out/Behaviour.lean"
lean() { ../in-image.sh .. lake env lean ".lake/model/$1.lean" >"$out/$1.txt" || { echo "model: Lean refuses $1.lean" >&2; grep -m3 -A5 'error' "$out/$1.txt" >&2; exit 1; }; }
../in-image.sh .. lake build --quiet Spec3.P07Search
lean Cases
lean Behaviour
failed=0
if [ "${1:-}" = --mutants ]; then
  python3 definitions.py compare "$out/Cases.txt" --out "$out/definitions" --mutants || failed=1
  python3 behaviour.py "$out/Behaviour.txt" --out "$out/behaviour" --mutants || failed=1
else
  python3 behaviour.py "$out/Behaviour.txt" --out "$out/half" --part 0/2 >"$out/half.txt" & half=$!
  python3 definitions.py compare "$out/Cases.txt" --out "$out/definitions" || failed=1
  python3 behaviour.py "$out/Behaviour.txt" --out "$out/other" --part 1/2 || failed=1
  wait $half || failed=1
  cat "$out/half.txt"
fi
[ $failed = 0 ] && echo "model: no difference" || { echo "model: FAILED" >&2; exit 1; }
