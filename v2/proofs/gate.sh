#!/usr/bin/env bash
# End-to-end proof gate for tauten v2 kernels (Charon + Aeneas drift check,
# Lean 4 proof build, axiom audit, and single-session TautenMachine.Calibrate).
#
# Usage inside tauten:local container (or with charon/aeneas/lake on PATH):
#   v2/proofs/gate.sh [--update]
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
V2_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
REPO_DIR="$(cd "$V2_DIR/.." && pwd)"
UPDATE="${1:-}"

TMP_DIR="$(mktemp -d /tmp/tauten-v2-proof-gate.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT

extract_one() {
  local crate_dir="$1"
  local llbc_name="$2"
  local lean_name="$3"

  local work="$TMP_DIR/shadow-$crate_dir"
  mkdir -p "$work/crates" "$TMP_DIR/out-$crate_dir"
  cp -a "$V2_DIR/crates/$crate_dir" "$work/crates/$crate_dir"
  cat > "$work/Cargo.toml" <<EOF
[workspace]
members = ["crates/$crate_dir"]
resolver = "2"
EOF
  (
    cd "$work/crates/$crate_dir"
    charon cargo --preset=aeneas --dest-file "$TMP_DIR/out-$crate_dir/$llbc_name.llbc" -- --lib
  )
  aeneas -backend lean -no-progress-bar -abort-on-error -dest "$TMP_DIR/out-$crate_dir" \
    "$TMP_DIR/out-$crate_dir/$llbc_name.llbc"

  local extracted="$SCRIPT_DIR/Extracted/$lean_name.lean"
  if [[ "$UPDATE" == "--update" ]]; then
    cp "$TMP_DIR/out-$crate_dir/$lean_name.lean" "$extracted"
    echo "v2/proofs/gate.sh: updated $extracted"
  else
    diff -u "$extracted" "$TMP_DIR/out-$crate_dir/$lean_name.lean"
    echo "v2/proofs/gate.sh: extraction drift check OK for $crate_dir (0 diffs)"
  fi
}

# 1. Extract all proved v2 kernels and verify zero drift.
extract_one "tauten-analyzer-kernel" "tauten_analyzer_kernel" "TautenAnalyzerKernel"
extract_one "tauten-pool-kernel" "tauten_pool_kernel" "TautenPoolKernel"

# 2. Build Extracted, V2Proofs, and Audit (axiom check + in-Lean calibration).
mkdir -p "$TMP_DIR/work/v2" "$TMP_DIR/work/lean"
cp -a "$SCRIPT_DIR" "$TMP_DIR/work/v2/proofs"
cp -a "$REPO_DIR/lean/tauten-machine" "$TMP_DIR/work/lean/tauten-machine"
rm -rf "$TMP_DIR/work/v2/proofs/.lake"
if [[ -d /work/proofs/.lake/packages ]]; then
  mkdir -p "$TMP_DIR/work/v2/proofs/.lake"
  ln -s /work/proofs/.lake/packages "$TMP_DIR/work/v2/proofs/.lake/packages"
fi

(
  cd "$TMP_DIR/work/v2/proofs"
  lake build
)
echo "v2/proofs/gate.sh: PASSED"
