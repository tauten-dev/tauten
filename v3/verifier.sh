#!/usr/bin/env bash
# The verifier as `cargo tauten test` starts it in the image of the toolchain: from the verifier's own image, which in-image.sh puts
# at /verifier. That image has the compiler that the verifier is built on.
set -euo pipefail
v=${VERIFIER_ROOT:-/verifier}
[ -x "$v/opt/verus/verus" ] || { echo "no verifier at $v" >&2; exit 127; }
exec env -u RUSTUP_TOOLCHAIN -u RUSTC_WRAPPER RUSTUP_HOME="$v/usr/local/rustup" PATH="$v/opt/verus:$v/usr/local/cargo/bin:$PATH" "$v/opt/verus/verus" "$@"
