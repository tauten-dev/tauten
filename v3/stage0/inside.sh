#!/usr/bin/env bash
# What stage 0 checks, in the image: check.sh starts it. Stops at the first thing that does not hold, and only the last line says green.
set -euo pipefail
cd "$(dirname "$0")"
write=no; [ "${1:-}" != --write ] || { write=yes; shift; }
[ $# = 0 ] || { echo "usage: check.sh [--write]" >&2; exit 2; }
proof=$PWD/proof out=$(cd .. && pwd)/target/stage0 spec=$(cd ../../spec/3.0/lean && pwd)
rm -rf "${out:?}/work"; out=$out/work; mkdir -p "$out/lib/Spec3"
green=no; trap '[ $green = yes ] || echo "stage 0: RED"' EXIT
red() { echo "stage 0: $*" >&2; exit 1; }
say() { echo "stage 0: $* (${SECONDS} s)"; }

# The equality, in the order of its imports, and what is on top of it.
equality=(Statement Abstract Search Loops Verdict Equal)
more=(Reasons Sorted Validate Built Names Example Reach)
# What has to be shown, with these three axioms and no other.
theorems=(verdict_is_the_judge verdict_says_why checked_is_sorted asked_is_not_empty validate_lets_through for_valid_records
  verdict_of_built_values there_are_names green_is_reached red_is_reached conditions_can_be_met built_conditions_can_be_met)
axioms='[propext, Classical.choice, Quot.sound]'
most=1000 # lines by hand for the equality, without empty lines and comments: the limit of #532

libraries=${LEAN_LIBRARIES:-/opt/aeneas/backends/lean/.lake/build/lib/lean$(printf ':%s/.lake/build/lib/lean' /work/proofs/.lake/packages/*)}

# The crate as it ships, in DIR: the workspace with this crate alone, so its edition, lints and profiles are those of v3/Cargo.toml.
copy() { # DIR
  mkdir -p "$1/crates"
  cp -r ../crates/tauten-verdict "$1/crates/"
  perl -0pe 's/^members = \[.*?\]/members = ["crates\/tauten-verdict"]/ms or die "no members"' ../Cargo.toml >"$1/Cargo.toml"
}
# DIR/Translated/{Types,Funs}.lean, or a failure: a refusal, or a function or type of the library that comes out without a meaning.
translate() { # DIR
  local d=$1
  (cd "$d/crates/tauten-verdict" && CARGO_NET_OFFLINE=true CARGO_TARGET_DIR="$d/target" charon cargo --preset=aeneas --dest-file "$d/v.llbc" -- --lib) >"$d/charon.txt" 2>&1 ||
    { tail -30 "$d/charon.txt"; echo "$d: charon ends with a failure"; return 1; }
  aeneas -backend lean -no-progress-bar -abort-on-error -split-files -namespace translated -subdir Translated -dest "$d" "$d/v.llbc" >"$d/aeneas.txt" 2>&1 ||
    { tail -30 "$d/aeneas.txt"; echo "$d: aeneas -abort-on-error ends with a failure"; return 1; }
  if [ "$(cd "$d/Translated" && echo *)" != "Funs.lean Types.lean" ] ||
    grep -nE '^ *(@\[[^]]*\] *)*((noncomputable|private|protected|public) +)*(axiom|opaque)\b|\bsorry\b' "$d"/Translated/*.lean; then
    grep -hE '^ *axiom' "$d"/Translated/*Template.lean 2>/dev/null
    echo "$d: functions or types without a meaning in the translation"; return 1
  fi
  # Where in the source a function is does not belong to its meaning.
  sed -i -E "s/^( *Source: '[^']*'), lines [0-9:-]+/\1/" "$d"/Translated/*.lean
}
# Checks modules in order, into DIR/lib. Translated/ is that of DIR, the rest is proof/.
lean_in() { # DIR MODULE...
  local d=$1 f root; shift
  mkdir -p "$d/lib/Translated" "$d/lib/Wrong"
  for f in "$@"; do
    case $f in Translated/* | Audit) root=$d ;; *) root=$proof ;; esac
    LEAN_PATH=$d/lib:$out/lib:$libraries lean -j 2 -o "$d/lib/$f.olean" -i "$d/lib/$f.ilean" --root="$root" "$root/$f.lean" >"$d/$(basename "$f").txt" 2>&1 ||
      { grep -A8 error "$d/$(basename "$f").txt" | cut -c1-240 | head -20; echo "$f: refused"; return 1; }
  done
}

say "rustc $(rustc -vV | sed -n 's/^release: //p; s/^host: /for /p' | paste -sd' '), $(lean --version | sed -E 's/.*version ([^,]*).*/Lean \1/')"
! perl -0pe 's{/-.*?-/}{}gs; s/--.*//g' "$proof"/*.lean "$proof"/Wrong/*.lean |
  grep -nwE 'sorry|axiom|native_decide|unsafe|opaque|admit|ofReduceBool|implemented_by|extern|bv_decide' || red "not allowed in a proof by hand"

# 1. The crate.
copy "$out/right"; translate "$out/right" || red "the crate is not translated"
say "translated: status 0 under -abort-on-error, 0 functions or types without a meaning"
if [ $write = yes ]; then mkdir -p "$proof/Translated"; cp "$out"/right/Translated/*.lean "$proof/Translated/"; fi
followed=yes
diff -r "$proof/Translated" "$out/right/Translated" >"$out/diff.txt" || followed=no

# 2. The proof, always from nothing and always of the translation that was just made.
for f in P06Interface P04Evidence P06Verdict; do
  LEAN_PATH=$out/lib:$libraries lean -o "$out/lib/Spec3/$f.olean" -i "$out/lib/Spec3/$f.ilean" --root="$spec" "$spec/Spec3/$f.lean" >"$out/$f.txt" 2>&1 || { cat "$out/$f.txt"; red "Spec3/$f"; }
done
lean_in "$out/right" Translated/Types Translated/Funs "${equality[@]}" "${more[@]}" || red "the proof does not hold of this crate"
{
  printf 'import %s\n' "${equality[@]}" "${more[@]}"
  echo "example : translated.IsTheJudge ∧ translated.TheReasons := ⟨translated.verdict_is_the_judge, translated.verdict_says_why⟩"
  printf '#print axioms translated.%s\n' "${theorems[@]}"
} >"$out/right/Audit.lean"
lean_in "$out/right" Audit || red "a theorem is missing, or does not say what it has to"
sed 's/^/  /' "$out/right/Audit.txt"
diff <(printf "'translated.%s' depends on axioms: $axioms\n" "${theorems[@]}") "$out/right/Audit.txt" >/dev/null || red "other axioms than $axioms"
lines=$(for f in "${equality[@]}"; do perl -0pe 's{/-.*?-/}{}gs' "$proof/$f.lean"; done | grep -cvE '^\s*(--|$)')
[ "$lines" -le $most ] || red "$lines lines by hand for the equality, and the limit is $most"
say "the proof holds: ${#theorems[@]} theorems, each with the three standard axioms; $lines lines by hand for the equality"
if [ $followed = no ]; then
  head -20 "$out/diff.txt"
  red "the crate changed and proof/Translated did not. Run stage0/check.sh --write, read the difference, and commit it with the change"
fi

# 3. The wrong copies: each is translated by the same commands, the proof does not hold of it, and the statement is shown false of it.
wrong() { # NAME
  local d=$out/$1
  copy "$d" || return 1; python3 wrong.py "$1" "$d/crates/tauten-verdict" || return 1
  translate "$d" || return 1
  lean_in "$d" Translated/Types Translated/Funs Statement Abstract Search || return 1
  if lean_in "$d" Loops Verdict Equal Reasons >"$d/stops.txt"; then echo "the proof of the right crate holds of it"; return 1; fi
  lean_in "$d" Example Names Unroll "Wrong/$1" || return 1
  { echo "import Wrong.$1"; echo "theorem refuted : ¬ (translated.IsTheJudge ∧ translated.TheReasons) := translated.refuted_copy"; echo "#print axioms refuted"; } >"$d/Audit.lean"
  lean_in "$d" Audit || return 1
  [ "$(cat "$d/Audit.txt")" = "'refuted' depends on axioms: $axioms" ] || { cat "$d/Audit.txt"; return 1; }
  echo "$(tail -1 "$d/stops.txt" | cut -d: -f1).lean"
}
mapfile -t names < <(python3 wrong.py)
[ ${#names[@]} -ge 4 ] || red "the wrong copies are missing"
pids=(); for n in "${names[@]}"; do wrong "$n" >"$out/$n.txt" 2>&1 & pids+=($!); done
bad=0
for i in "${!names[@]}"; do
  if wait "${pids[$i]}"; then echo "  ${names[$i]}: translated; the proof stops in $(tail -1 "$out/${names[$i]}.txt"); refuted, with $axioms"
  else bad=1; echo "  ${names[$i]}: NOT refuted"; sed 's/^/    /' "$out/${names[$i]}.txt"; fi
done
[ $bad = 0 ] || red "a wrong copy was not refuted"
say "${#names[@]} wrong copies refuted"
green=yes
say "green"
