#!/usr/bin/env bash
# Runs the verifier on FILE... (below this folder), without a network: in-image.sh ARGS...
#   VERUS_IMAGE=<an image with verus on its path>; measured with Verus 0.2026.12.27.fb52791, Rust 1.100.1
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
while awk '{exit !($1>24)}' /proc/loadavg; do sleep 10; done
exec nice -n 10 docker run --init --rm --pull never --network none --cpus 6 --memory 12g --user "$(id -u):$(id -g)" \
  -e HOME=/tmp -e CARGO_TERM_COLOR=never -v "$here:/work" -w /work "${VERUS_IMAGE:?}" verus --crate-type lib --edition 2024 "$@"
