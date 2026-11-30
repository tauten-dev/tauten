#!/bin/sh
# The proofs gate from the host (the `[gate] command` of proofs/claims.toml,
# which `cargo tauten proofs` runs): checks for Docker and the pinned image,
# then runs the Compose service (compose.proofs.yaml). A missing tool is a
# `tools: missing` result line and exit 3, never a pass.
set -u
cd "$(dirname "$0")/.."
image="ghcr.io/tauten-dev/proofs-toolchain:lean-4.35.0-aeneas-c5eb4a2-charon-8cae8fd"
missing() {
    printf 'TAUTEN-PROOFS {"stage":"tools","status":"missing","detail":"%s"}\n' "$1"
    echo "proofs: $1" >&2
    exit 3
}
command -v docker >/dev/null 2>&1 || missing "docker is not installed"
docker info >/dev/null 2>&1 || missing "the docker daemon is not reachable"
docker compose version >/dev/null 2>&1 || missing "docker compose is not available"
docker image inspect "$image" >/dev/null 2>&1 \
    || missing "the proofs image $image is not present; pull it first (about 20 GB)"
# What identifies the image the gate runs in (#91): its ID, which a re-pushed
# tag changes. The gate prints it as a `tool` line, and a ship-level run
# reuses recorded kills only while it is the recorded one.
TAUTEN_PROOFS_IMAGE_ID="$(docker image inspect --format '{''{.Id}}' "$image" 2>/dev/null)"
export TAUTEN_PROOFS_IMAGE_ID
# The container's CPU allowance (compose `cpus`). Docker refuses one above
# the daemon's CPU count, so the default of 8 is cut down to it.
if [ -z "${TAUTEN_PROOFS_CPUS:-}" ]; then
    host_cpus="$(docker info --format '{''{.NCPU}}' 2>/dev/null)"
    case "$host_cpus" in '' | *[!0-9]* | 0*) host_cpus=1 ;; esac
    TAUTEN_PROOFS_CPUS=$(( host_cpus < 8 ? host_cpus : 8 ))
    export TAUTEN_PROOFS_CPUS
fi
exec docker compose -f compose.proofs.yaml run --rm -T proofs "$@"
