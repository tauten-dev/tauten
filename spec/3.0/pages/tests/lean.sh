#!/usr/bin/env bash
# Plants faults in Lean sources, runs Lean on them, and expects the pages to be red. It works in a copy of the tree, on
# a theorem of its own, so that it does not depend on what the modules of the project state.
set -euo pipefail
cd "$(dirname "$0")/.."
repo=$(cd ../../.. && pwd)
work=$repo/target/spec-pages/lean-faults
rm -rf "$work"
mkdir -p "$work/docs" "$work/spec/3.0"
cp -r "$repo"/docs/architecture "$repo"/docs/wiki "$work/docs/"
# `target/` directories are large and nothing here reads them.
tar -C "$repo/spec/3.0" --exclude=target -cf - . | tar -C "$work/spec/3.0" -xf -
spec=$work/spec/3.0
module=$spec/lean/Spec3/P99Planted.lean
pages() { ./build.sh --root "$work" "$@"; }

state() { # the definition, the theorem
  printf 'namespace Spec3.Planted\n/-- Planted. -/\ndef Small (n : Nat) : Prop := %s\n/-- Planted. -/\n%s\nend Spec3.Planted\n' "$1" "$2" > "$module"
  ../in-image.sh "$spec" ./check.sh --write > "$work/log" 2>&1 || { cat "$work/log" >&2; echo "lean.sh: Lean refused the planted module" >&2; exit 1; }
  pages > /dev/null || true # the author runs the generator; the fault has to survive it
}
expect() { # green or the reason, what was planted
  local said
  said=$(pages --check) && said="$said"$'\n'green
  if grep -qF -- "$1" <<<"$said"; then echo "ok   $2"; else echo "$said" | grep -v '^not converted' >&2; echo "WRONG $2: no \`$1\`" >&2; exit 1; fi
}

echo 'import Spec3.P99Planted' >> "$spec/lean/Spec3.lean"
printf 'planted\tproved\tlean:Planted.small\t-\t0: planted.\n' >> "$spec/status/P00.tsv"
state 'n < 3' 'theorem small : Small 2 := by unfold Small; omega'
pages --pin planted > /dev/null
pages > /dev/null
expect green "the planted theorem is green once it was read"
state 'n < 3' 'theorem small : Small 2 := Nat.lt_succ_self 2'
expect green "another proof of the same statement changes nothing"
state 'n < 3' 'theorem smaller : Small 2 := by unfold Small; omega'
expect 'no Lean declaration `Planted.small`' "a renamed theorem is red"
state 'n < 3' 'theorem small : True := trivial'
expect 'status/P00.tsv: planted: `Planted.small` states `True`' "a theorem that keeps its name and states True is red"
expect 'planted: the Lean statement is not the one this row was written for' "  and by its hash alone"
state 'n < 4' 'theorem small : Small 2 := by unfold Small; omega'
expect 'planted: the Lean statement is not the one this row was written for' "the same words over another definition are red"
# Without --write, Lean's own check sees that the recorded statements are old.
sed -i 's/small : Small 2/small : Small 1/' "$module"
if ../in-image.sh "$spec" ./check.sh > "$work/log" 2>&1; then echo "WRONG lean/check.sh accepts old statements" >&2; exit 1; fi
grep -q 'statements/ is not what the sources state' "$work/log" || { cat "$work/log" >&2; exit 1; }
echo "ok   lean/check.sh is red while the recorded statements are old"
rm -rf "$work"
