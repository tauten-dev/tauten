#!/usr/bin/env bash
# Which compilations go through a wrapper? Compiles one product of two members with a path dependency
# outside the workspace, a registry dependency with a build script and a registry procedural macro.
# Every run builds in a directory of its own below target/, which nothing else uses.
set -euo pipefail
cd "$(dirname "$0")/product"
mkdir -p ../target
export CARGO_INCREMENTAL=0 CARGO_PROFILE_DEV_DEBUG=0
target=$(mktemp -d "$PWD/../target/run-XXXXXX")
wrapper=$(dirname "$PWD")/log-rustc
n=0
measure() {
  local title=$1 dir
  shift
  n=$((n + 1))
  dir=$target/$n
  mkdir "$dir"
  touch "$dir/log"
  echo "## $title"
  env LOG="$dir/log" "$@" --quiet --offline --locked --target-dir "$dir/build" >"$dir/out" 2>&1 || echo "refused" >>"$dir/log"
  LC_ALL=C sort "$dir/log"
  sed -n 's/^error: \(must be.*\)/  \1/p' "$dir/out"
  echo
}
measure "RUSTC_WORKSPACE_WRAPPER" RUSTC_WORKSPACE_WRAPPER="$wrapper" cargo check
measure "RUSTC_WRAPPER" RUSTC_WRAPPER="$wrapper" cargo check
measure "build.rustc-workspace-wrapper in the configuration" cargo check --config "build.rustc-workspace-wrapper='$wrapper'"
measure "the same, with an empty variable in the environment" RUSTC_WORKSPACE_WRAPPER= cargo check --config "build.rustc-workspace-wrapper='$wrapper'"
measure "RUSTC_WORKSPACE_WRAPPER, and a library that refuses to compile without the reader" \
  RUSTC_WORKSPACE_WRAPPER="$wrapper" cargo check --features with-library
measure "RUSTC_WRAPPER, and the same library" RUSTC_WRAPPER="$wrapper" cargo check --features with-library
measure "no wrapper, the same library, and the flag set by hand" RUSTFLAGS="--cfg reader" cargo check --features with-library
