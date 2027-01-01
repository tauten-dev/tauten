#!/usr/bin/env bash
# End-to-end proof gate for tauten 2.x kernels (parallel Charon + Aeneas drift
# check, Lean 4 proof build with optional TAUTEN_LAKE_CACHE, axiom audit, and
# single-session TautenMachine.Calibrate, #238).
#
# Usage inside tauten-lean / proofs-toolchain container (or with charon/aeneas/lake on PATH):
#   proofs/gate.sh [--update]
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
UPDATE="${1:-}"

TMP_DIR="$(mktemp -d /tmp/tauten-proof-gate.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT

extract_one() {
  local crate_dir="$1"
  local llbc_name="$2"
  local lean_name="$3"

  local work="$TMP_DIR/shadow-$crate_dir"
  mkdir -p "$work/crates" "$TMP_DIR/out-$crate_dir"
  cp -a "$REPO_DIR/crates/$crate_dir" "$work/crates/$crate_dir"
  cat > "$work/Cargo.toml" <<EOF
[workspace]
members = ["crates/$crate_dir"]
resolver = "2"
EOF
  (
    cd "$work/crates/$crate_dir"
    CARGO_TARGET_DIR="$work/target" charon cargo --preset=aeneas --dest-file "$TMP_DIR/out-$crate_dir/$llbc_name.llbc" -- --lib
  )
  aeneas -backend lean -no-progress-bar -abort-on-error -dest "$TMP_DIR/out-$crate_dir" \
    "$TMP_DIR/out-$crate_dir/$llbc_name.llbc"

  local extracted="$SCRIPT_DIR/Extracted/$lean_name.lean"
  if [[ "$UPDATE" == "--update" ]]; then
    cp "$TMP_DIR/out-$crate_dir/$lean_name.lean" "$extracted"
    echo "proofs/gate.sh: updated $extracted"
  else
    diff -u "$extracted" "$TMP_DIR/out-$crate_dir/$lean_name.lean"
    echo "proofs/gate.sh: extraction drift check OK for $crate_dir (0 diffs)"
  fi
}

# 1. Extract both proved tauten 2.x kernels concurrently and verify zero drift.
extract_one "tauten-analyzer-kernel" "tauten_analyzer_kernel" "TautenAnalyzerKernel" &
pid_analyzer=$!
extract_one "tauten-pool-kernel" "tauten_pool_kernel" "TautenPoolKernel" &
pid_pool=$!

status=0
wait "$pid_analyzer" || status=$?
wait "$pid_pool" || status=$?
if [[ "$status" -ne 0 ]]; then
  exit "$status"
fi

# 2. Build Extracted, V2Proofs, and Audit (axiom check + in-Lean calibration).
mkdir -p "$TMP_DIR/work/lean"
cp -a "$SCRIPT_DIR" "$TMP_DIR/work/proofs"
cp -a "$REPO_DIR/lean/tauten-machine" "$TMP_DIR/work/lean/tauten-machine"
rm -rf "$TMP_DIR/work/proofs/.lake"

if [[ -d /work/proofs/.lake/packages ]]; then
  mkdir -p "$TMP_DIR/work/proofs/.lake"
  ln -s /work/proofs/.lake/packages "$TMP_DIR/work/proofs/.lake/packages"
fi

# Optional persistent Lake .olean cache volume (e.g. TAUTEN_LAKE_CACHE=/cache/lake).
if [[ -n "${TAUTEN_LAKE_CACHE:-}" && -d "${TAUTEN_LAKE_CACHE}/build" ]]; then
  mkdir -p "$TMP_DIR/work/proofs/.lake"
  cp -a "${TAUTEN_LAKE_CACHE}/build" "$TMP_DIR/work/proofs/.lake/build"
fi

(
  cd "$TMP_DIR/work/proofs"
  # One shard of the claims is not all of them.
  unset TAUTEN_CALIBRATE_SHARD
  lake build
) | tee "$TMP_DIR/lake.log"

# A build that checked nothing, or a list without claims, proves nothing (#334). Lake prints the
# output of Audit.lean and AuditTest.lean also when it takes the result from its cache, and
# puts a position in front of the first line of each.
missing() {
  echo "proofs/gate.sh: FAILED: lake build did not $1" >&2
  exit 1
}
said() {
  grep -Eq "^(info: [^ ]+:[0-9]+:[0-9]+: )?$1\$" "$TMP_DIR/lake.log"
}
calibrated='CALIBRATE_SUMMARY claims=[1-9][0-9]* perturbations=[1-9][0-9]* failures=0'
if ! said "$calibrated" ||
  grep -E 'CALIBRATE_(SUMMARY|SHARD)' "$TMP_DIR/lake.log" | grep -Ev "$calibrated\$"; then
  missing "calibrate every claim of proofs/Audit.lean"
fi
said 'INVENTORY_OK theorems=[1-9][0-9]* claims=[1-9][0-9]* functions=[1-9][0-9]* unclaimed=[0-9]+' ||
  missing "compare the lists of proofs/Audit.lean with the extraction"
said AUDIT_TEST_OK || missing "run proofs/AuditTest.lean"

if [[ -n "${TAUTEN_LAKE_CACHE:-}" ]]; then
  mkdir -p "$TAUTEN_LAKE_CACHE"
  rm -rf "${TAUTEN_LAKE_CACHE}/build.next"
  cp -a "$TMP_DIR/work/proofs/.lake/build" "${TAUTEN_LAKE_CACHE}/build.next"
  rm -rf "${TAUTEN_LAKE_CACHE}/build"
  mv "${TAUTEN_LAKE_CACHE}/build.next" "${TAUTEN_LAKE_CACHE}/build"
fi

echo "proofs/gate.sh: PASSED"
