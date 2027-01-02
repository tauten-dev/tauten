#!/usr/bin/env bash
# The pure crates under the check of the fragment (#567, K1): `cargo tauten check`, as `cargo build` leaves it, has to accept every function of
# each. They stand in a workspace of their own, with the stored form that the tests of the ratchet take, because the reader cannot read all
# of v3/ yet (#576). The control: with an effect in one function of a copy of the ratchet, the same check refuses.
set -euo pipefail
cd "$(dirname "$0")/.."
v3=$PWD own=$PWD/target/fragment
workspace() { # DIR PLACE-OF-THE-CRATES
  mkdir -p "$1" && ln -sfn "$2" "$1/crates"
  perl -0pe 's/^members = \[.*?\]/members = ["crates\/tauten-ratchet", "crates\/tauten-records", "crates\/tauten-verdict"]/ms or die "no members"' Cargo.toml >"$1/Cargo.toml"
  echo 'kernels = ["tauten-ratchet", "tauten-verdict"]' >"$1/tauten.toml"
  (cd "$1" && cargo generate-lockfile --offline --quiet 2>/dev/null)
}
check() { (cd "$1" && "$v3/target/release/cargo-tauten" tauten check --offline --locked); }

workspace "$own/good" "$v3/crates"
# The command also asks for a law for each function that owes one. These crates have none yet (#535), so it ends with 1, and nothing but
# that may be the reason. How many there are is printed.
status=0
check "$own/good" >"$own/good.txt" 2>&1 || status=$?
if [ $status -gt 1 ] || grep '(rule ' "$own/good.txt" | grep -qv 'OWES A LAW (rule L)$'; then tail -40 "$own/good.txt"; echo "fragment: not accepted"; exit 1; fi
grep '^kernel ' "$own/good.txt"
[ "$(grep -cE '^kernel tauten-(ratchet|verdict) .*, 0 refused; 0 items refused$' "$own/good.txt")" = 2 ] || { cat "$own/good.txt"; echo "fragment: not both crates, or something is refused"; exit 1; }
echo "owed, and not asked here: $(grep -c 'OWES A LAW (rule L)$' "$own/good.txt") functions without a law"

for c in tauten-ratchet tauten-records tauten-verdict; do
  mkdir -p "$own/copy/$c/src"
  cp "crates/$c/Cargo.toml" "$own/copy/$c/" && cp "crates/$c/src/"*.rs "$own/copy/$c/src/"
done
echo 'pub fn writes() { let _ = std::fs::write("a", "b"); }' >>"$own/copy/tauten-ratchet/src/order.rs"
workspace "$own/bad" "$own/copy"
if check "$own/bad" >"$own/bad.txt" 2>&1; then echo "fragment: a function that writes a file is accepted"; exit 1; fi
grep -q 'writes.*(rule B)' "$own/bad.txt" || { tail -40 "$own/bad.txt"; echo "fragment: the control is red for another reason"; exit 1; }
