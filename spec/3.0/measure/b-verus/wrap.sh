#!/usr/bin/env bash
# Puts a crate of measurement A inside the macro of the verifier, with nothing else changed: wrap.sh SRC NAME
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p target/"$2"
{ echo 'use vstd::prelude::*;'; echo 'verus! {'; sed -n '/^#\[derive/,/^}/p;' "$1"/program.rs
  sed -e '/^use crate::program::RunId;$/d' -e 's/^\/\/! .*//' -e 's/pub(super)/pub(crate)/' "$1"/verdict.rs; echo '}'; } >target/"$2"/lib.rs
