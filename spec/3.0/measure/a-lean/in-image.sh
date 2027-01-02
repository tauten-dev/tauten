#!/usr/bin/env bash
# Runs a command in the image of the toolchain, without a network, with spec/3.0 mounted and DIR (below it) as the working directory.
#   in-image.sh DIR COMMAND...
# With ROOT=1 as the container's root, who alone can read the library of Lean there; what it writes is given back.
set -euo pipefail
spec=$(cd "$(dirname "$0")/../.." && pwd)
dir=$1; shift
while awk '{exit !($1>24)}' /proc/loadavg; do sleep 10; done
user=(--user "$(id -u):$(id -g)") command=("$@")
if [ "${ROOT:-}" = 1 ]; then user=(); command=(bash -c '"$@"; s=$?; chown -R '"$(id -u):$(id -g)"' /work/spec/measure/a-lean/target; exit $s' _ "$@"); fi
exec nice -n 10 docker run --init --rm --pull never --network none --cpus 6 --memory 12g "${user[@]}" \
  -e HOME=/tmp -e CARGO_HOME=/tmp -e CARGO_TERM_COLOR=never -v "$spec:/work/spec" -w "/work/spec/measure/$dir" \
  "${SPEC3_IMAGE:-ghcr.io/tauten-dev/tauten-lean:v2.11.1}" "${command[@]}"
