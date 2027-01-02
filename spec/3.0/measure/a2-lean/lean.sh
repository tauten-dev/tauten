#!/usr/bin/env bash
# Runs proof/build.sh in the image as the container's root, who alone can read the library of Lean there. What it writes is given back.
#   [OUT=..] [TRANSLATED=..] lean.sh [FILE...]
set -euo pipefail
spec=$(cd "$(dirname "$0")/../.." && pwd)
while awk '{exit !($1>24)}' /proc/loadavg; do sleep 10; done
mkdir -p "$spec/measure/a2-lean/target"
# shellcheck disable=SC2016
exec nice -n 10 docker run --init --rm --pull never --network none --cpus 6 --memory 12g -e HOME=/tmp -e OUT="${OUT:-}" -e TRANSLATED="${TRANSLATED:-}" \
  -e OWNER="$(id -u):$(id -g)" -v "$spec:/work/spec" -w /work/spec/measure/a2-lean "${SPEC3_IMAGE:-ghcr.io/tauten-dev/tauten-lean:v2.11.1}" \
  bash -c 'proof/build.sh "$@"; s=$?; chown -R "$OWNER" target; exit $s' _ "$@"
