#!/usr/bin/env bash
# One form: the crate here, with changes of text.
#     tries/NAME.py, if it is there, changes the crate; writes target/NAME/ and raw/NAME.txt
#   form.sh NAME [START...|all]     default: verdict with all it calls; all: the whole crate, as #532 writes the command
# The list at the end of raw/NAME.txt is of everything that came out without a meaning.
set -euo pipefail
cd "$(dirname "$0")"
n=$1; shift
c=target/$n/crate
rm -rf "target/$n"; mkdir -p "$c" raw
cp -r crate/Cargo.toml crate/src "$c"/
if [ -f "tries/$n.py" ]; then python3 "tries/$n.py" "$c/src/verdict.rs"; fi
[ $# -gt 0 ] || set -- verdict_form::verdict::verdict
[ "$1" != all ] || set --
../a-lean/in-image.sh a2-lean env WITHOUT="${WITHOUT:-}" ./translate.sh "$c" "/work/spec/measure/a2-lean/target/$n" "$@" >"target/$n.txt" 2>&1 || true
{
  sed -E 's/\x1b\[[0-9;]*m|\[9[0-9]m|\[39m//g' "target/$n.txt" | grep -vE '^(Raised|Called|Re-raised) '
  for f in "target/$n"/*.lean; do
    [ -f "$f" ] || continue
    echo "without a meaning (axiom, opaque, sorry) in $(basename "$f"), $(wc -l <"$f") lines:"
    grep -E '^ *(noncomputable )?(axiom|opaque)\b|\bsorry\b' "$f" | sed 's/^/  /' || echo "  none"
  done
  (cd "target/$n"; ls Translated 2>/dev/null | sed 's/^/file: /')
} >"raw/$n.txt"
