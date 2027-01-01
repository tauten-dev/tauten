#!/usr/bin/env bash
# Runs a command in the image of the toolchain, without a network, in DIR/lean with DIR mounted:
#   in-image.sh DIR COMMAND...
# SPEC3_IMAGE names another image; SPEC3_IMAGE=none uses the tools of this machine. Nothing is pulled.
set -euo pipefail
dir=$(cd "$1" && pwd)
shift
image=${SPEC3_IMAGE:-ghcr.io/tauten-dev/tauten-lean:v2.11.1}
if [ "$image" = none ]; then
  cd "$dir/lean"
  exec nice -n 10 "$@"
fi
exec nice -n 10 docker run --init --rm --pull never --network none --cpus 8 --memory 12g \
  --user "$(id -u):$(id -g)" -e HOME=/tmp -v "$dir:/work/spec" -w /work/spec/lean "$image" "$@"
