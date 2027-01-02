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

# In the order of their imports. Everything is the theorem; Unroll runs the translated functions on closed inputs.
common=(Statement Abstract Search Example Names Unroll)
the_proof=(Loops Validate Verdict Reasons Sorted Made Equal Everything Reach)
# What has to be shown, in the words of Statement.lean, with these three axioms and no other. That a statement is not too weak, the
# wrong copies show: each of them is refuted from the same Everything.
declare -A says=([everything]=Everything [reached]=Reached)
axioms='[propext, Classical.choice, Quot.sound]'
most=1500 # lines by hand, all of proof/ but Translated/, without empty lines and comments

libraries=${LEAN_LIBRARIES:-/opt/aeneas/backends/lean/.lake/build/lib/lean$(printf ':%s/.lake/build/lib/lean' /work/proofs/.lake/packages/*)}

# The crate as it ships, in DIR: the workspace with this crate alone, so its edition, lints and profiles are those of v3/Cargo.toml,
# and its entry of v3/Cargo.lock.
copy() { # DIR
  mkdir -p "$1/crates"
  cp -r ../crates/tauten-verdict "$1/crates/"
  perl -0pe 's/^members = \[.*?\]/members = ["crates\/tauten-verdict"]/ms or die "no members"' ../Cargo.toml >"$1/Cargo.toml"
  perl -0ne '/\A(.*?)(?=\[\[package\]\])/s or die; print $1; /(\[\[package\]\]\nname = "tauten-verdict"\n(?:[^\n]+\n)*)/ or die "not in Cargo.lock"; print $1' ../Cargo.lock >"$1/Cargo.lock"
}
# One text, and one meaning of it: nothing outside src/ decides what is compiled, so what is translated is what every build gets.
closed() { # DIR
  (cd "$1" && CARGO_NET_OFFLINE=true cargo metadata --locked --format-version 1) >"$1/metadata.json" || return 1
  python3 - "$1" <<'E' || return 1
import json, pathlib, re, sys
crate = pathlib.Path(sys.argv[1]) / "crates/tauten-verdict"
[package] = json.load(open(f"{sys.argv[1]}/metadata.json"))["packages"]
bad = [f"{what}: {package[what]}" for what in ("dependencies", "features", "links") if package[what]]
bad += [f"a target {t['kind']}" for t in package["targets"] if t["kind"] not in (["lib"], ["test"]) or t["kind"] == ["lib"] and t["src_path"] != str(crate / "src/lib.rs")]
bad += [str(f) for f in crate.rglob("*") if f.is_file() and not re.fullmatch(r"Cargo\.toml|(src|tests)/\w+\.rs", str(f.relative_to(crate)))]
# Comments are searched too: a word in one of them is written in another way.
word = r"\bcfg(_attr)?\s*[(!]|\b(include\w*|env|option_env|macro_rules)\s*!|\[\s*path\b|\bextern\b|\bunsafe\b(?!_code)"
bad += [f"{f.name}: {m.group()}" for f in (crate / "src").iterdir() for m in re.finditer(word, f.read_text())]
sys.exit("\n".join(bad) or None)
E
}
# DIR/Translated/{Types,Funs}.lean, or a failure: a refusal, or a function or type of the library that comes out without a meaning.
translate() { # DIR
  local d=$1
  (cd "$d/crates/tauten-verdict" && CARGO_NET_OFFLINE=true CARGO_TARGET_DIR="$d/target" charon cargo --preset=aeneas --dest-file "$d/v.llbc" -- --locked --lib) >"$d/charon.txt" 2>&1 ||
    { tail -30 "$d/charon.txt"; echo "$d: charon ends with a failure"; return 1; }
  # It starts a thread for each core that it sees, and they wait for one another where a container has fewer: 120 s in place of 3.
  local core=$((RANDOM % $(nproc))) few=()
  ! taskset -c "$core" true 2>/dev/null || few=(taskset -c "$core,$(((core + 1) % $(nproc)))")
  "${few[@]}" aeneas -backend lean -no-progress-bar -abort-on-error -split-files -namespace translated -subdir Translated -dest "$d" "$d/v.llbc" >"$d/aeneas.txt" 2>&1 ||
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
# In the text as it is, comments too. What a proof leaves open would come out as an axiom below.
! grep -nE '\b(sorry|axiom|native_decide|unsafe|opaque|ofReduceBool|implemented_by|extern|bv_decide|elab|run_cmd|run_tac|run_meta|initialize|skipKernelTC)\b|debug\.' \
  "$proof"/*.lean "$proof"/Wrong/*.lean || red "not allowed in a proof by hand"
[ -z "$(comm -3 <(cd "$proof" && ls -- *.lean) <(printf '%s.lean\n' "${common[@]}" "${the_proof[@]}" | sort))" ] || red "a file of proof/ is not checked, or is missing"
lines=$(cat "$proof"/*.lean "$proof"/Wrong/*.lean | perl -0pe 's{/-.*?-/}{}gs' | grep -cvE '^\s*(--|$)')
[ "$lines" -le $most ] || red "$lines lines by hand, and the limit is $most"

# 1. The crate.
copy "$out/right"; closed "$out/right" || red "something outside src/ decides what is compiled"
translate "$out/right" || red "the crate is not translated"
say "translated: status 0 under -abort-on-error, 0 functions or types without a meaning"
if [ $write = yes ]; then mkdir -p "$proof/Translated"; cp "$out"/right/Translated/*.lean "$proof/Translated/"; fi
followed=yes
diff -r "$proof/Translated" "$out/right/Translated" >"$out/diff.txt" || followed=no

# 2. The proof, always from nothing and always of the translation that was just made.
for f in P06Interface P04Evidence P06Verdict P07Ratchet; do
  LEAN_PATH=$out/lib:$libraries lean -o "$out/lib/Spec3/$f.olean" -i "$out/lib/Spec3/$f.ilean" --root="$spec" "$spec/Spec3/$f.lean" >"$out/$f.txt" 2>&1 || { cat "$out/$f.txt"; red "Spec3/$f"; }
done
lean_in "$out/right" Translated/Types Translated/Funs "${common[@]}" "${the_proof[@]}" || red "the proof does not hold of this crate"
{
  printf 'import %s\n' "${common[@]}" "${the_proof[@]}"
  for t in "${!says[@]}"; do printf 'theorem pinned_%s : translated.%s := translated.%s\n#print axioms pinned_%s\n' "$t" "${says[$t]}" "$t" "$t"; done
} >"$out/right/Audit.lean"
lean_in "$out/right" Audit || red "a theorem is missing, or does not say what it has to"
sed 's/^/  /' "$out/right/Audit.txt"
diff <(printf "'pinned_%s' depends on axioms: $axioms\n" "${!says[@]}") "$out/right/Audit.txt" >/dev/null || red "other axioms than $axioms"
say "the proof holds, with the three standard axioms; $lines lines by hand, the wrong copies included"
if [ $followed = no ]; then
  head -20 "$out/diff.txt"
  red "the crate changed and proof/Translated did not. Run stage0/check.sh --write, read the difference, and commit it with the change"
fi

# 3. The wrong copies: each is translated by the same commands, and Everything is shown false of it.
wrong() { # NAME
  local d=$out/$1
  copy "$d" || return 1; python3 wrong.py "$1" "$d/crates/tauten-verdict" || return 1
  translate "$d" || return 1
  lean_in "$d" Translated/Types Translated/Funs "${common[@]}" "Wrong/$1" || return 1
  { echo "import Wrong.$1"; echo "theorem refuted : ¬ translated.Everything := translated.refuted_copy"; echo "#print axioms refuted"; } >"$d/Audit.lean"
  lean_in "$d" Audit || return 1
  [ "$(cat "$d/Audit.txt")" = "'refuted' depends on axioms: $axioms" ] || { cat "$d/Audit.txt"; return 1; }
  rm -rf "$d/target" "$d/lib"; touch "$d/refuted"
}
mapfile -t names < <(python3 wrong.py | sort)
[ "${#names[@]}" -ge 17 ] && [ "$(cd "$proof/Wrong" && ls)" = "$(printf '%s.lean\n' "${names[@]}")" ] || red "the wrong copies and proof/Wrong differ"
for n in "${names[@]}"; do
  while [ "$(jobs -rp | wc -l)" -ge 5 ]; do sleep 0.2; done
  wrong "$n" >"$out/$n.txt" 2>&1 &
done
wait
bad=0
for n in "${names[@]}"; do
  if [ -f "$out/$n/refuted" ]; then echo "  $n: translated, and refuted"; else bad=1; echo "  $n: NOT refuted"; sed 's/^/    /' "$out/$n.txt"; fi
done
[ $bad = 0 ] || red "a wrong copy was not refuted"
say "${#names[@]} wrong copies refuted"
green=yes
say "green"
