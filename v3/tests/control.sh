#!/usr/bin/env bash
# The control of check.sh (#534): a copy of the workspace with one failing test in one crate has to be red, for that test, and the
# copy without it green.
set -euo pipefail
cd "$(dirname "$0")/.."
copy=$PWD/target/control
rm -rf "$copy/v3" && mkdir -p "$copy/v3"
tar -c --exclude=./target . | tar -x -C "$copy/v3"
cat >"$copy/v3/Cargo.toml" <<'T'
[workspace]
resolver = "3"
members = ["crates/planted"]
T
rm -rf "$copy/v3/crates" "$copy/v3/Cargo.lock" && mkdir -p "$copy/v3/crates/planted/src"
printf '[package]\nname = "planted"\nversion = "0.0.0"\nedition = "2024"\n' >"$copy/v3/crates/planted/Cargo.toml"
plant() { # WHAT
  printf '#[test]\nfn planted() { assert!(%s); }\n' "$1" >"$copy/v3/crates/planted/src/lib.rs"
  (cd "$copy/v3" && cargo generate-lockfile --offline --quiet && ./check.sh --tests) >"$copy/$1.txt" 2>&1
}
plant true || { cat "$copy/true.txt"; echo "control: a workspace with one crate and a good test is red"; exit 1; }
if plant false; then echo "control: a failing test left check.sh green"; exit 1; fi
grep -q '^RED    tests$' "$copy/false.txt" && grep -q '^green  build$' "$copy/false.txt" || { cat "$copy/false.txt"; echo "control: red for another reason"; exit 1; }
