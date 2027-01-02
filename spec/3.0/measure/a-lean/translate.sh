#!/usr/bin/env bash
# Translates one of the crates here: translate.sh CRATE START OUT. Runs in the image.
set -uo pipefail
crate=$1 start=$2 out=$3
mkdir -p "$out"
cd "$crate"
name=$(sed -n 's/^name = "\(.*\)"/\1/p' Cargo.toml | tr - _)
time charon cargo --preset=aeneas --start-from "$start" --dest-file "$out/$name.llbc" -- --lib || { echo "charon: status $?"; exit 1; }
time aeneas -backend lean -no-progress-bar -dest "$out" "$out/$name.llbc" || { echo "aeneas: status $?"; exit 1; }
wc -l "$out"/*.lean
