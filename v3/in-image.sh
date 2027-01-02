#!/usr/bin/env bash
# Runs a command in the image of the toolchain, in v3/, without a network: in-image.sh COMMAND...
# TAUTEN_IMAGE names another image; TAUTEN_IMAGE=none uses the tools of this machine. Nothing is pulled.
# VERUS_IMAGE names the image of the verifier: its files are then at /verifier, for verifier.sh. Nothing is written to the image.
# The registry of this machine has to hold the crates of Cargo.lock: `cargo fetch --locked` in v3/ puts them there.
set -euo pipefail
v3=$(cd "$(dirname "$0")" && pwd) repo=$(cd "$(dirname "$0")/.." && pwd)
image=${TAUTEN_IMAGE:-ghcr.io/tauten-dev/tauten-lean:v2.11.1}
cd "$v3"
[ "$image" != none ] || exec nice -n 10 "$@"
more=()
[ -z "${TAUTEN_ADOPTER:-}" ] || more=(-v "$(cd "$TAUTEN_ADOPTER" && pwd):/work/adopter:ro" -e TAUTEN_ADOPTER=/work/adopter)
[ -z "${VERUS_IMAGE:-}" ] || more+=(--mount "type=image,source=$VERUS_IMAGE,target=/verifier" -e TAUTEN_VERIFIER=/work/tauten/v3/verifier.sh)
# The place of the registry too: docker makes a place that is not there as root, and the caller could not remove it.
mkdir -p target/home/cargo/registry
exec nice -n 10 docker run --init --rm --pull never --network none --cpus 6 --memory 12g --user "$(id -u):$(id -g)" \
  -e HOME=/work/tauten/v3/target/home -e CARGO_HOME=/work/tauten/v3/target/home/cargo -e CARGO_BUILD_JOBS=6 -e CARGO_TERM_COLOR=never \
  -e CARGO_NET_OFFLINE=true -e TMPDIR=/work/tauten/v3/target/home -e TAUTEN_BLESS -e TAUTEN_IMAGE=none \
  -v "$repo:/work/tauten" -v "${CARGO_HOME:-$HOME/.cargo}/registry:/work/tauten/v3/target/home/cargo/registry:ro" "${more[@]}" \
  -w /work/tauten/v3 "$image" "$@"
