#!/usr/bin/env bash
# Builds the formalization, audits the axioms of every theorem, and ties statements/ to the result.
#   ./check.sh          fail on a build error, a `sorry`, an axiom outside Lean's three, or a file of
#                       statements/ that is not what the sources state now
#   ./check.sh --write  the same, but rewrite statements/ first
# statements/ has one file a module, one line a declaration. ../pages quotes the statements from there, and
# checks the names that ../status and ../regress use, so that neither needs Lean.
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
mkdir "$tmp/statements"
SPEC3_OUT=$tmp/statements lake env lean Audit.lean || { echo "check: axiom audit failed" >&2; exit 1; }
theorems=$(cat "$tmp"/statements/*.jsonl | grep -c '"kind":"theorem"') \
  || { echo "check: the audit listed no theorem" >&2; exit 1; }

if [ "${1:-}" = --write ]; then
  mkdir -p statements
  rm -f statements/*.jsonl
  cp "$tmp"/statements/*.jsonl statements/
fi
diff -r statements "$tmp/statements" > "$tmp/diff" || {
  cut -c1-200 "$tmp/diff" >&2
  echo "check: statements/ is not what the sources state (above); run check.sh --write" >&2
  exit 1
}
echo "check: $theorems theorems, no sorry, no axiom outside propext, Classical.choice, Quot.sound"
