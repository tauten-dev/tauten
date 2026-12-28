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

# 1. Extract tauten-analyzer-kernel with Charon + Aeneas and verify zero drift.
mkdir -p "$TMP_DIR/shadow/crates" "$TMP_DIR/out"
cp -a "$V2_DIR/crates/tauten-analyzer-kernel" "$TMP_DIR/shadow/crates/tauten-analyzer-kernel"
cat > "$TMP_DIR/shadow/Cargo.toml" <<'EOF'
[workspace]
members = ["crates/tauten-analyzer-kernel"]
resolver = "2"
EOF
(
  cd "$TMP_DIR/shadow/crates/tauten-analyzer-kernel"
  charon cargo --preset=aeneas --dest-file "$TMP_DIR/out/tauten_analyzer_kernel.llbc" -- --lib
)
aeneas -backend lean -no-progress-bar -abort-on-error -dest "$TMP_DIR/out" \
  "$TMP_DIR/out/tauten_analyzer_kernel.llbc"

EXTRACTED="$SCRIPT_DIR/Extracted/TautenAnalyzerKernel.lean"
if [[ "$UPDATE" == "--update" ]]; then
  cp "$TMP_DIR/out/TautenAnalyzerKernel.lean" "$EXTRACTED"
  echo "v2/proofs/gate.sh: updated $EXTRACTED"
else
  diff -u "$EXTRACTED" "$TMP_DIR/out/TautenAnalyzerKernel.lean"
  echo "v2/proofs/gate.sh: extraction drift check OK (0 diffs)"
fi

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
