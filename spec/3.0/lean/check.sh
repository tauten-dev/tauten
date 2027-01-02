#!/usr/bin/env bash
# Builds the formalization, audits the axioms of every theorem, and ties statements/ to the result.
#   ./check.sh          fail on a build error, a `sorry`, an axiom outside Lean's three, or a file of
#                       statements/ or shapes/ that is not what the sources state now
#   ./check.sh --write  the same, but rewrite statements/ and shapes/ first
# statements/ has one file a module, one line a declaration. ../pages quotes the statements from there, and
# checks the names that ../status and ../regress use, so that neither needs Lean. shapes/ has the theorems with
# hypotheses, the cases for them, what each theorem rejects, and the predicates; ../witness is checked against it.
set -euo pipefail
cd "$(dirname "$0")"
case ${1:-} in "" | --write) ;; *) echo "usage: check.sh [--write]" >&2; exit 2 ;; esac
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

lake build

if grep -rnE '\b(sorry|native_decide|bv_decide|axiom|unsafe|implemented_by)\b' Spec3 Spec3.lean; then
  echo "check: forbidden word in the sources (above)" >&2
  exit 1
fi
for file in Spec3/*.lean; do
  module=Spec3.$(basename "$file" .lean)
  grep -qxF "import $module" Spec3.lean || { echo "check: Spec3.lean does not import $module" >&2; exit 1; }
done

# Fails by itself when a declaration rests on any other axiom.
mkdir "$tmp/statements" "$tmp/shapes"
SPEC3_OUT=$tmp/statements SPEC3_SHAPES=$tmp/shapes lake env lean Audit.lean || { echo "check: axiom audit failed" >&2; exit 1; }
theorems=$(cat "$tmp"/statements/*.jsonl | grep -c '"kind":"theorem"') \
  || { echo "check: the audit listed no theorem" >&2; exit 1; }

for made in statements shapes; do
  if [ "${1:-}" = --write ]; then
    mkdir -p "$made"
    rm -f "$made"/*.jsonl
    cp "$tmp/$made"/*.jsonl "$made/"
  fi
  diff -r "$made" "$tmp/$made" > "$tmp/diff" || {
    cut -c1-200 "$tmp/diff" >&2
    echo "check: $made/ is not what the sources state (above); run check.sh --write" >&2
    exit 1
  }
done
echo "check: $theorems theorems, no sorry, no axiom outside propext, Classical.choice, Quot.sound"
