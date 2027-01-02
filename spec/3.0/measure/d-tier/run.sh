#!/usr/bin/env bash
# Measurement D: the compiler alone, and the compiler with the rules in it, from nothing and after an edit to one file, three times each.
#   WORK=<the folder of c-fragment/run.sh, after it ran> ./run.sh
# The probe is the one of C: it asks about every function of the crate. It is taken as cargo builds it in `dev` and in `release`.
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD repo=$(cd ../../../.. && pwd)
mkdir -p "$WORK/d" raw
WORK=$(cd "$WORK" && pwd)
rm -rf "$WORK/d/sketch" "$WORK/d/k" && mkdir -p "$WORK/d/sketch" && cp -r "$WORK/std/k" "$WORK/d/k"
git -C "$repo" archive HEAD spec/3.0/sketch crates/tauten-pool-kernel Cargo.toml | tar -x -C "$WORK/d/sketch"
while awk '{exit !($1>24)}' /proc/loadavg; do sleep 10; done
nice -n 10 docker run --init --rm --pull never --network none --cpus 6 --memory 12g --user "$(id -u):$(id -g)" \
  -e HOME=/tmp -e CARGO_HOME=/tmp -e CARGO_BUILD_JOBS=6 -e CARGO_TERM_COLOR=never \
  -v "$WORK:/work/m" -v "$here:/work/here:ro" -v "${CARGO_HOME:-$HOME/.cargo}/registry:/registry:ro" \
  "${SPEC3_IMAGE:-ghcr.io/tauten-dev/tauten-lean:v2.11.1}" bash /work/here/in-image.sh | tee raw/times.txt
