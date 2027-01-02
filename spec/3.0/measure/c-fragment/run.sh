#!/usr/bin/env bash
# Measurement C: the rules of attacks/ about every function of a kernel, and not only about those that the tables name.
#   ADOPTER=<checkout of the adopter> CRATE=<its kernel, below it> WORK=<an empty folder outside of the repository> ./run.sh
# The adopter's crate is copied with `git archive` into WORK and read there; nothing of it is written below this folder but counts.
# The probe is the one of attacks/ with probe.patch: no rule and no list is changed, it asks about all functions and keeps all reasons.
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD spec=$(cd ../.. && pwd) repo=$(cd ../../../.. && pwd)
mkdir -p "$WORK/out"
WORK=$(cd "$WORK" && pwd)
git -C "$repo" archive HEAD spec/3.0/attacks spec/3.0/fragment | tar -x -C "$WORK" --strip-components=2
patch -s -d "$WORK/attacks/probe/src" -p1 <probe.patch
git -C "$ADOPTER" rev-parse HEAD >"$WORK/out/commit"
for v in adopter std; do
  rm -rf "${WORK:?}/$v" && mkdir -p "$WORK/$v"
  git -C "$ADOPTER" archive HEAD "$CRATE/src" "$CRATE/Cargo.toml" | tar -x -C "$WORK/$v" --strip-components="$(tr -cd / <<<"$CRATE" | wc -c)"
  mv "$WORK/$v/$(basename "$CRATE")" "$WORK/$v/k"
  cat >"$WORK/$v/k/Cargo.toml" <<T
[package]
name = "adopter-kernel"
version = "0.0.0"
edition = "2024"
[workspace]
T
done
# The second copy differs in one thing: the crate is built with \`std\`, so the compiler prints the paths that the lists have.
sed -i -e '/^#!\[no_std\]/d' "$WORK/std/k/src/lib.rs"
grep -rl '^#!\[no_std\]' "$WORK/std/k/src" && exit 1
while awk '{exit !($1>24)}' /proc/loadavg; do sleep 10; done
nice -n 10 docker run --init --rm --pull never --network none --cpus 6 --memory 12g --user "$(id -u):$(id -g)" \
  -e HOME=/tmp -e CARGO_HOME=/tmp -e CARGO_BUILD_JOBS=6 -e CARGO_TERM_COLOR=never \
  -v "$repo:/work/repo:ro" -v "$WORK:/work/m" -v "$here:/work/here:ro" -v "${CARGO_HOME:-$HOME/.cargo}/registry:/registry:ro" \
  "${SPEC3_IMAGE:-ghcr.io/tauten-dev/tauten-lean:v2.11.1}" bash /work/here/in-image.sh
