#!/usr/bin/env bash
# Stage 0 for the judge (docs/architecture/3.0/13-frame.md): crates/tauten-verdict, translated to Lean, is the judge of a run of
# spec/3.0/lean/Spec3/P06Interface.lean. It runs without tauten, in the image of the toolchain, without a network.
#   stage0/check.sh           red when anything below does not hold, and when the image is not there: nothing is skipped
#   stage0/check.sh --write   also writes the translation to proof/Translated, after a change to the crate
# inside.sh has what is checked. TAUTEN_IMAGE names another image; TAUTEN_IMAGE=none uses the tools of this machine.
set -euo pipefail
repo=$(cd "$(dirname "$0")/../.." && pwd)
image=${TAUTEN_IMAGE:-ghcr.io/tauten-dev/tauten-lean:v2.11.1}
[ "$image" != none ] || exec nice -n 10 "$repo/v3/stage0/inside.sh" "$@"
if ! docker image inspect "$image" >/dev/null 2>&1; then
  echo "stage 0: RED: no image $image on this machine, so nothing was checked. It is not pulled here." >&2
  exit 1
fi
while awk '{exit !($1>24)}' /proc/loadavg; do echo "stage 0: waits, the load is above 24" >&2; sleep 20; done
mkdir -p "$repo/v3/target/stage0"
# As the container's root, who alone can read the library of Lean in the image. What it writes is given back,
# also when the run fails or is stopped.
# shellcheck disable=SC2016
exec nice -n 10 docker run --init --rm --pull never --network none --cpus 6 --memory 12g -e HOME=/tmp -e OWNER="$(id -u):$(id -g)" \
  -v "$repo:/work/tauten" -w /work/tauten/v3/stage0 --entrypoint bash "$image" \
  -c 'trap "chown -R $OWNER ../target/stage0 proof/Translated" EXIT; ./inside.sh "$@"' _ "$@"
