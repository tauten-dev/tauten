#!/usr/bin/env bash
# One step: the crate as-is with the function `verdict` and its helpers replaced by steps/NAME.rs.
#   step.sh NAME      writes target/NAME/ and raw/NAME.txt
set -euo pipefail
cd "$(dirname "$0")"
./as-is.sh
n=$1 c=target/crate-$1
mkdir -p $c/src
sed "s/verdict-as-is/verdict-$n/" as-is/Cargo.toml >$c/Cargo.toml
cp as-is/src/lib.rs as-is/src/program.rs $c/src/
# Everything up to the function; the last two functions of the file come from the step.
sed '/^\/\/\/ `judge`, with the reasons for red\.$/,$d' as-is/src/verdict.rs >$c/src/verdict.rs
cat steps/$n.rs >>$c/src/verdict.rs
[ ! -f steps/$n.sed ] || sed -i -f steps/$n.sed $c/src/verdict.rs
./in-image.sh a-lean ./translate.sh $c "verdict_${n//-/_}::verdict::verdict" /work/spec/measure/a-lean/target/$n >target/$n.txt 2>&1 || true
# No colours, no stack traces, no times of the shell but `real`.
sed -E 's/\x1b\[[0-9;]*m|\[9[0-9]m|\[39m//g' target/$n.txt | grep -vE '^(Raised|Called|Re-raised|user|sys)' >raw/$n.txt
