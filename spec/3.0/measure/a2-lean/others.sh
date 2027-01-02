#!/usr/bin/env bash
# The two other functions that decide, translator only: others/NAME.rs in a crate of its own, or beside verdict.rs when it uses it.
#   others.sh NAME...      writes raw/others-NAME.txt
set -euo pipefail
cd "$(dirname "$0")"
for n in "$@"; do
  c=target/others-$n/crate; rm -rf "target/others-$n"; mkdir -p "$c/src"
  m=${n%%-*}
  sed "s/verdict-form/$m-form/" crate/Cargo.toml >"$c/Cargo.toml"
  cp "others/$n.rs" "$c/src/$m.rs"; echo "pub mod $m;" >"$c/src/lib.rs"
  if grep -q 'use crate::verdict' "others/$n.rs"; then
    cp crate/src/program.rs "$c/src/"; printf 'pub mod program;\npub mod verdict;\n' >>"$c/src/lib.rs"
    # What is private to the module of the verdict there, and wanted here.
    sed -e 's/^fn within/pub fn within/' -e 's/^impl Hashes {/&\n    pub fn list(\&self) -> \&[Hash256] { \&self.0 }/' crate/src/verdict.rs >"$c/src/verdict.rs"
  fi
  ../a-lean/in-image.sh a2-lean ./translate.sh "$c" "/work/spec/measure/a2-lean/target/others-$n" "${m}_form::$m::${START:-$m}" >"target/others-$n.txt" 2>&1 || true
  {
    sed -E 's/\x1b\[[0-9;]*m|\[9[0-9]m|\[39m//g' "target/others-$n.txt" | grep -vE '^(Raised|Called|Re-raised) '
    f=target/others-$n/V.lean
    [ ! -f "$f" ] || { echo "without a meaning (axiom, opaque, sorry), $(wc -l <"$f") lines:"; grep -E '^ *(noncomputable )?(axiom|opaque)\b|\bsorry\b' "$f" | sed 's/^/  /' || echo "  none"; }
  } >"raw/others-$n.txt"
done
