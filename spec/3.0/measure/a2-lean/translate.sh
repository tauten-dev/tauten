#!/usr/bin/env bash
# Translates one crate, and stops at the first refusal: translate.sh CRATE OUT START...   Runs in the image, through ../a-lean/in-image.sh.
# One file, for the list of what has no meaning; and two files below OUT/Translated, for the proof.
set -uo pipefail
crate=$1 out=$2; shift 2
mkdir -p "$out"
cd "$crate"
starts=(); for s in "$@"; do starts+=(--start-from "$s"); done
# Derived for the explorer and for tests, and called by no function here.
without=(); [ -z "${WITHOUT:-}" ] || while read -r w; do without+=(--exclude "$w"); done <<<"$WITHOUT"
TIMEFORMAT='  %R s'
time CARGO_NET_OFFLINE=true charon cargo --preset=aeneas "${starts[@]}" "${without[@]}" --dest-file "$out/v.llbc" -- --lib; s=$?
echo "charon: status $s"; [ $s = 0 ] || exit 1
time aeneas -backend lean -no-progress-bar -abort-on-error -dest "$out" "$out/v.llbc"; s=$?
echo "aeneas -abort-on-error: status $s"; [ $s = 0 ] || exit 1
aeneas -backend lean -no-progress-bar -abort-on-error -split-files -namespace translated -subdir Translated -dest "$out" "$out/v.llbc" >/dev/null 2>&1
echo "the same, in files for the proof: status $?"
