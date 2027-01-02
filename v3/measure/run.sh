#!/usr/bin/env bash
# `cargo tauten check` on the kernel of an adopter and on the largest example of the design: what it refuses, and how long it takes.
#   ADOPTER=<checkout of the adopter> CRATE=<its kernel, below it> measure/run.sh [--bless]
# The crates are copied with `git archive` into target/measure and read there; of the adopter only numbers are written down.
# Red if the numbers differ from recorded/adopter.tsv, or a time passes its limit. --bless writes recorded/.
set -euo pipefail
cd "$(dirname "$0")/.."
commit=bdd7cb3f # the one of spec/3.0/measure, part C
work=$PWD/target/measure
: "${ADOPTER:?the checkout of the adopter}" "${CRATE:?its kernel, below the checkout}"
rm -rf "$work" && mkdir -p "$work"
for v in as-written with-std; do
  mkdir -p "$work/$v"
  git -C "$ADOPTER" archive "$commit" "$CRATE/src" | tar -x -C "$work/$v" --strip-components="$(tr -cd / <<<"$CRATE/" | wc -c)"
  printf '[package]\nname = "adopter-kernel"\nversion = "0.0.0"\nedition = "2024"\n[workspace]\n' >"$work/$v/Cargo.toml"
  echo 'kernels = ["adopter-kernel"]' >"$work/$v/tauten.toml"
done
grep -q '^#!\[no_std\]' "$work/as-written/src/lib.rs"
sed -i '/^#!\[no_std\]/d' "$work/with-std/src/lib.rs"
# The example with the crates of the design that are below it, and no other.
git -C .. archive HEAD:spec/3.0 sketch | tar -x -C "$work"
sed -i 's/^members = .*/members = ["iface-macros", "iface", "proposed", "facts", "cargo-tauten"]/' "$work/sketch/Cargo.toml"
echo 'kernels = ["sketch-cargo-tauten"]' >"$work/sketch/tauten.toml"

while awk '{exit !($1>24)}' /proc/loadavg; do sleep 10; done
./in-image.sh measure/in-image.sh
python3 measure/count.py "$work" recorded "$@"
