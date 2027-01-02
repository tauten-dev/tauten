#!/usr/bin/env bash
# The crate `as-is`: the sketch's verdict.rs without its tests, its types without the sketch's own derive, and `RunId` beside it.
set -euo pipefail
cd "$(dirname "$0")"
src=../../sketch/iface/src/design
mkdir -p as-is/src
sed -e '/^#\[cfg(test)\]$/,$d' -e '/^use tauten_iface_macros::Data;$/d' -e 's/, Data)\]$/)]/' -e 's/^use super::program::RunId;/use crate::program::RunId;/' \
  $src/verdict.rs >as-is/src/verdict.rs
{
  echo '//! `RunId` of the sketch, and nothing else of its module.'
  sed -n '/^pub struct RunId/,/^}/p' $src/program.rs | sed -e '/#\[cfg(test)\]/,+1d' | sed '1i #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]'
} >as-is/src/program.rs
printf 'pub mod program;\npub mod verdict;\n' >as-is/src/lib.rs
cat >as-is/Cargo.toml <<T
[package]
name = "verdict-as-is"
version = "0.0.0"
edition = "2024"
publish = false
[workspace]
T
