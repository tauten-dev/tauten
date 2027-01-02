#!/usr/bin/env bash
# The form of the first measurement, through the flag that #532 asks for. After ../a-lean/step.sh 2-loops. Writes raw/first-form.txt.
set -euo pipefail
cd "$(dirname "$0")"
# shellcheck disable=SC2016
../a-lean/in-image.sh a-lean bash -c 'cd target/2-loops && mkdir -p abort && aeneas -backend lean -no-progress-bar -abort-on-error -dest abort verdict_2_loops.llbc
  echo "aeneas -abort-on-error: status $?"; grep -cE "^axiom" abort/*.lean' 2>&1 | grep -vE '^(Raised|Called|Re-raised)' | sed -E 's/\x1b\[[0-9;]*m|\[9[0-9]m|\[39m//g' | tee raw/first-form.txt
