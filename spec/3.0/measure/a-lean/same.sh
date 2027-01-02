#!/usr/bin/env bash
# Is the rewritten function still the sketch's? The sketch's own tests of its interfaces, with steps/2-loops.rs in place of the function.
set -euo pipefail
cd "$(dirname "$0")"
w=target/same; rm -rf $w; mkdir -p $w
(cd ../../sketch && tar --exclude target -cf - .) | tar -xf - -C $w
f=$w/iface/src/design/verdict.rs
# Only the interfaces: another member reads a crate from outside the folder.
perl -0pi -e 's/members = \[.*?\]/members = ["iface", "iface-macros"]/s' $w/Cargo.toml
{ sed '/^\/\/\/ `judge`, with the reasons for red\.$/,$d' $f; cat steps/2-loops.rs; echo; sed -n '/^#\[cfg(test)\]$/,$p' $f; } >$w/new.rs
mv $w/new.rs $f
(cd $w/iface && CARGO_TARGET_DIR=$PWD/../../same-target nice -n 10 cargo test -j 6 --offline --lib 2>&1) | grep -E '^test |^error|test result' | tee raw/same.txt
