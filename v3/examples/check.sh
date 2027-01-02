#!/usr/bin/env bash
# Runs `cargo tauten test` on the example, and on copies of it in which one thing is changed. Started by ../check.sh, in the image of
# the toolchain with the verifier beside it; TAUTEN_VERIFIER names the program.
#   1  no law, a law, a waiver, a law that calls something else
#   2  wrong copies of each function: its law has to refuse each. A law that refuses none is named, and this is red
#      and laws that do not depend on the answer: each is red
#   3  the verifier stopped, late, of another version, without a report, with one name missing; and what it takes on trust
#   4  the time, for a kernel of 50 functions too, and how much is written for the verifier
#   5  small kernels, each with the answer that it has to get (cases.py)
set -uo pipefail
cd "$(dirname "$0")" || exit 2
example=$PWD/locker work=$PWD/../target/examples
tauten=$PWD/../target/release/cargo-tauten real=${TAUTEN_VERIFIER:-verus}
RUSTUP_TOOLCHAIN=$(basename "$(rustc --print sysroot)") && export RUSTUP_TOOLCHAIN
rm -rf "${work:?}" && mkdir -p "$work" || exit 2
red=0 status=0 dir='' name=''
decide=src/decide.rs laws=src/laws.rs

new() { # NAME: a fresh copy
  name=$1 dir=$work/${1//[^a-z0-9]/-}
  [ ! -e "$dir" ] || { echo "two cases with the name $1"; exit 2; }
  mkdir -p "$dir" && cp -r "$example"/{Cargo.toml,tauten.toml,src} "$dir"
}
edit() { # FILE SED...: each edit has to change something
  local file=$dir/$1 e
  shift
  for e in "$@"; do
    cp "$file" "$work/before"
    sed -i -E "$e" "$file"
    ! cmp -s "$work/before" "$file" || { echo "RED    $name: '$e' changes nothing"; red=$((red + 1)); }
  done
}
waive() { printf '[[waived]]\nfunction = "%s"\nbecause = "it is tried here"\n' "$1" >>"$dir/tauten.toml"; }
run() { (cd "$dir" && "$tauten" tauten test --offline "$@") >"$dir/out" 2>"$dir/err"; status=$?; }
says() { # STATUS TEXT...: what the last run has to answer
  local want=$1 t bad=''
  shift
  [ "$status" = "$want" ] || bad="status $status and not $want; "
  for t in "$@"; do grep -qF -- "$t" "$dir/out" || bad+="it does not say '$t'; "; done
  if [ -z "$bad" ]; then echo "ok     $name"; else echo "RED    $name: $bad"; sed 's/^/         /' "$dir/out" "$dir/err"; red=$((red + 1)); fi
}
now() { date +%s%N; }

echo "-- what is owed"
new "as it is"
run
says 0 'verdict: green' 'counted relaxations: 0' '5 functions owe a law: 5 have one, 0 waived, 0 without' 'not checked: how much of the answer a law fixes' \
  'verified: locker::decide::fits by' 'verified: locker::decide::charge by' 'verified: locker::decide::may_open by' \
  'verified: locker::decide::next by' 'verified: locker::decide::first_free by'
if [ -n "${TAUTEN_BLESS:-}" ]; then # what the tests of tauten-engines read
  cp "$dir"/target/tauten/run/*/locker-*/copy/trusted.json ../recorded/locker/report.json
  cp "$dir"/target/tauten/run/*/locker-*/copy/trusted.messages ../recorded/locker/messages
  for h in "$dir"/target/tauten/run/*/locker-*/hidden-*; do
    cp "$h/proofs.json" "../recorded/locker/${h##*/}.json"
    cp "$h/proofs.messages" "../recorded/locker/${h##*/}.messages"
  done
  cp "$dir"/target/tauten/run/*/locker-*/known/proofs.json ../recorded/locker/known.json
  cp "$dir"/target/tauten/run/*/locker-*/known/proofs.messages ../recorded/locker/known.messages
  cp "$dir/target/tauten/result.json" ../recorded/locker/result.json
fi
new "without laws"
edit src/lib.rs '/^pub mod laws;/d'
run
says 1 'verdict: RED' '0 have one, 0 waived, 5 without' 'not shown: `locker::decide::fits` by no law' 'not shown: `locker::decide::charge` by no law' \
  'not shown: `locker::decide::may_open` by no law' 'not shown: `locker::decide::next` by no law' 'not shown: `locker::decide::first_free` by no law'
without_fits='/^\/\/\/ A parcel fits exactly/,/^pub fn fits_by_width/d'
new "one function without a law"
edit $laws "$without_fits" 's/ fits,//'
run
says 1 'verdict: RED' 'locker::decide::fits: the answer is `bool`: OWES A LAW' 'verified: locker::decide::charge by'
new "a waiver in the place of the law"
edit $laws "$without_fits" 's/ fits,//'
waive locker::decide::fits
run
says 0 'verdict: green' 'counted relaxations: 1' 'waived: `locker::decide::fits`: it is tried here' '4 have one, 1 waived, 0 without'
new "a waiver for every function"
edit src/lib.rs '/^pub mod laws;/d'
for f in fits charge may_open next first_free; do waive "locker::decide::$f"; done
run
says 1 'verdict: RED' 'nothing is asked for' 'counted relaxations: 5'
new "a law that does not call its function"
edit $laws 's/\{ fits\(parcel, locker\) == \(width\(parcel\) <= width\(locker\)\) \}/{ width(parcel) <= width(locker) || width(parcel) > width(locker) }/' 's/ fits,//'
run
says 1 'verdict: RED' 'locker::decide::fits: the answer is `bool`: OWES A LAW' 'not shown: `locker::decide::fits` by no law'
new "a new function"
printf 'pub fn empty(wall: &[Locker]) -> bool { wall.len() == 0 }\n' >>"$dir/$decide"
run
says 1 'locker::decide::empty: the answer is `bool`: OWES A LAW' 'not shown: `locker::decide::empty` by no law'

echo "-- wrong copies of each function under its own law"
declare -A refused=()
wrong() { # FUNCTION WHAT SED...
  local f=$1 law
  new "$f: $2"
  shift 2
  edit $decide "$@"
  run
  says 1 'verdict: RED' "NOT CONCLUDED: locker::decide::$f by"
  # Refused by the law itself, and not by what the function says of itself, nor because the verifier could not read it.
  law=$(sed -n "s/^  NOT CONCLUDED: locker::decide::$f by \([^ ]*\): the law is not shown.*/\1/p" "$dir/out")
  ! grep -q 'came to no function' "$dir/out" || { echo "RED    $name: the verifier could not read it"; red=$((red + 1)); }
  [ -n "$law" ] || echo "         refused by the specification of $f, before its law"
  [ -z "$law" ] || refused[$law]=$((${refused[$law]:-0} + 1))
}
wrong fits "a large parcel goes anywhere" 's/\(Size::Large, Size::Large\) => true/(Size::Large, _) => true/'
wrong fits "a medium one into a small locker" 's/Size::Medium \| Size::Large\) => true/_) => true/'
wrong fits "nothing fits" 's/=> true/=> false/'
wrong charge "a day less" 's/days > LAST_DAY/days >= LAST_DAY/'
wrong charge "the free days are paid" 's/\(days - FREE_DAYS\) \*/days */'
wrong charge "a third free day" 's/days <= FREE_DAYS/days <= FREE_DAYS + 1/'
wrong may_open "one try more" 's/wrong >= TRIES/wrong > TRIES/' 's/TRIES - wrong - 1/TRIES - wrong/'
wrong may_open "any code opens" 's/given == code/given == given/'
wrong may_open "a wrong number of tries" 's/TRIES - wrong - 1/TRIES - wrong/'
wrong next "the alarm does not end" 's/\(Door::Alarm, Event::Reset\) => Door::Shut/(Door::Alarm, Event::Reset) => Door::Alarm/'
wrong next "a reset opens the door" 's/\(Door::Shut, Event::Unlocked\)/(Door::Shut, Event::Unlocked | Event::Reset)/'
wrong next "an open door is forgotten" 's/=> Door::Alarm,/=> Door::Open,/'
wrong first_free "a taken locker" 's/if !wall\[i\]\.taken \&\& /if /'
wrong first_free "a taken locker and its annotations say the same" 's/if !wall\[i\]\.taken \&\& /if /' 's/ \&\& !wall@\[i as int\]\.taken//' 's/wall@\[k\]\.taken \|\| //'
wrong first_free "not the first" 's/^( *)i \+= 1;/\1i += 1;\n\1if i + 1 < wall.len() { i += 1; }/'
wrong first_free "its annotations say less" '/^ *forall\|k: int\| 0 <= k < \(if/d' 's/(wall@\[i as int\]\.size\)),$/\1))]/'
for law in $(sed -n 's/^pub fn \([a-z_]*\)(.*/\1/p' "$example/$laws"); do
  n=${refused[locker::laws::$law]:-0}
  echo "       $law refuses $n wrong copies"
  [ "$n" -gt 0 ] || { echo "RED    no wrong copy fails the law $law"; red=$((red + 1)); }
done

echo "-- a law that says nothing of the answer"
nothing() { # WHAT BODY: of the law of `fits`
  new "$1"
  edit $laws "s/\{ fits\(parcel, locker\) == \(width\(parcel\) <= width\(locker\)\) \}/{ $2 }/"
  run
  says 1 'verdict: RED' 'by locker::laws::fits_by_width: the law does not depend on the answer of `locker::decide::fits`' 'verified: locker::decide::charge by'
}
nothing "it calls and answers true" 'fits(parcel, locker); true'
nothing "it ignores the answer" 'let _ = fits(parcel, locker); true'
nothing "it says something of the input only" 'let _ = fits(parcel, locker); width(parcel) >= 10 \&\& width(locker) <= 50'
nothing "true of each answer" 'fits(parcel, locker) || !fits(parcel, locker)'
nothing "the same twice" 'fits(parcel, locker) == fits(parcel, locker)'
nothing "about two and depends on one" 'let _ = fits(parcel, locker); crate::decide::charge(15).is_none()'
new "the law is true and calls nothing"
edit $laws 's/\{ fits\(parcel, locker\) == \(width\(parcel\) <= width\(locker\)\) \}/{ true }/' 's/ fits,//'
run
says 1 'verdict: RED' 'the law `laws::fits_by_width` calls no function of this crate' 'not shown: `locker::decide::fits` by no law'
new "a law about a function that changes its parameter"
printf '%s\n' '#[cfg_attr(verus_keep_ghost, verus_spec(done => ensures done == !old(l).taken, final(l).taken))]' \
  'pub fn take(l: &mut Locker) -> bool { let free = !l.taken; l.taken = true; free }' >>"$dir/$decide"
printf '%s\n' '#[cfg_attr(tauten_reader, tauten::law)]' 'pub fn taken_once(l: Locker) -> bool { let mut l = l; crate::decide::take(&mut l); !crate::decide::take(&mut l) }' >>"$dir/$laws"
run
says 0 'verdict: green' 'verified: locker::decide::take by'

new "a loop without annotations"
edit $decide '/^ *#\[cfg_attr\(verus_keep_ghost/,/\)\]$/d'
run
says 1 'loop must have a `decreases` clause' 'verified: locker::decide::fits by'

echo "-- the verifier"
with() { # TEXT: a program in the place of the verifier; $real is the true one, and answers which conditions hold for it
  printf '#!/usr/bin/env bash\nreal=%q\ncase " $* " in *" --print "*) exec "$real" "$@" ;; esac\n%s\n' "$real" "$1" >"$dir/verifier" && chmod +x "$dir/verifier"
}
instead() { TAUTEN_VERIFIER=$dir/verifier run "$@"; }
new "stopped in the middle"
with '"$real" "$@" & p=$!; sleep 0.3; kill -KILL $p; wait $p'
instead
says 1 'verdict: RED' 'the verifier was stopped or crashed'
new "out of time"
with 'sleep 20'
instead --stop-after 1
says 1 'verdict: RED' 'the verifier ran out of time'
new "another version"
with '"$real" "$@" | sed s/0.2026.12.27/0.2026.12.28/; exit ${PIPESTATUS[0]}'
instead
says 1 'verdict: RED' 'the verifier is version 0.2026.12.28'
new "an empty report"
with 'exit 0'
instead
says 1 'verdict: RED' 'the report of the verifier is empty'
new "no verifier"
TAUTEN_VERIFIER=$dir/none run
says 1 'verdict: RED' 'the verifier was not started'
new "one claim less in the report and the same total"
with '"$real" "$@" | sed "0,/\(\"def-path\": \"[^\"]*\)tauten_holds_/s//\1tauten_other_/"; exit ${PIPESTATUS[0]}'
instead
says 1 'verdict: RED' 'the report does not name the claim'
trust='s/^(pub fn rest)/#[cfg_attr(verus_keep_ghost, verifier::external_body)]\n\1/'
new "one function taken on trust"
edit $decide "$trust"
run
says 0 'verdict: green' 'counted relaxations: 1' 'taken on trust by the verifier: the function `decide::rest`, src/decide.rs:'
new "two functions taken on trust"
edit $decide "$trust"
printf '#[cfg_attr(verus_keep_ghost, verifier::external_body)]\npub fn twice(n: u32) -> u32 { n.saturating_add(n) }\n' >>"$dir/$decide"
run
says 0 'verdict: green' 'counted relaxations: 2'
new "what is taken on trust cannot be true"
edit $decide 's/^(pub fn charge)/#[cfg_attr(verus_keep_ghost, verifier::external_body)]\n#[cfg_attr(verus_keep_ghost, verus_spec(ensures false))]\n\1/'
run
says 1 'verdict: RED' 'counted relaxations: 1' 'contradicts itself'
new "compiled under a condition"
edit $decide 's/^(pub fn rest)/#[cfg(not(windows))]\n\1/'
run
says 0 'verdict: green' 'verified: locker::decide::charge by'
new "a verifier with a condition more"
with '"$real" "$@"; case " $* " in *" --print "*) echo more ;; esac'
sed -i '/^case .*exec/d' "$dir/verifier"
instead
says 1 'verdict: RED' 'the verifier cannot be given this build: `more` holds for the verifier and not in the build'

echo "-- the time, against the 60 s of tier b"
timed() { # WHAT
  local from took
  from=$(now)
  run
  took=$((($(now) - from) / 1000000))
  says 0 'verdict: green' >/dev/null
  printf '%-7s%s: %d.%03d s, exit %d\n' "$([ $took -lt 60000 ] && echo met || echo MISSED)" "$1" $((took / 1000)) $((took % 1000)) $status
  [ $took -lt 60000 ] || red=$((red + 1))
}
new "time"
timed "from nothing"
edit $decide 's/cents\.saturating_sub\(paid\)/if paid > cents { 0 } else { cents - paid }/'
timed "after an edit of one line"

new "three builds"
printf '\n[profile.%s]\ninherits = "release"\n%s\n' ends 'panic = "abort"' small 'opt-level = "s"' >>"$dir/Cargo.toml"
for p in release ends small; do printf '[[released]]\npackage = "locker"\nprofile = "%s"\n' $p >>"$dir/tauten.toml"; done
timed "three builds that are released"
says 0 'build 3 of 3: the library of `locker`, profile small' 'builds: 3' 'the library of `locker`, profile ends: green'

./cases.py --many 50 60 || red=$((red + 1))

echo "-- the conditions that the verifier sets and the compiler of the product does not"
# The comparison of the two programs knows these three, and asks the compiler for each use of them. Another one would be a hole.
more=$(comm -13 <(rustc --print cfg | sort -u) <("$real" --print cfg | sort -u) | paste -sd' ')
if [ "$more" = "verus_keep_ghost verus_keep_ghost_body verus_only" ]; then echo "ok     $more"; else echo "RED    they are: $more"; red=$((red + 1)); fi

echo "-- what is written for the verifier"
# Lines that are neither empty nor a comment. An annotation is the lines from `#[cfg_attr(verus_keep_ghost` to the one that ends with `)]`.
awk '
  /^ *(\/\/|$)/ { next }
  /#\[cfg_attr\(verus_keep_ghost/ { inside = 1; all++ }
  inside { notes++; waiting++; if (/\)\]$/) inside = 0; next }
  /^pub fn / { name = $3; sub(/\(.*/, "", name); code = 0; own = 0; open = 1 }
  open { code++; own += waiting; waiting = 0 }
  open && (/^}/ || /^pub fn .*}$/) { printf "       %-12s %2d lines of code, %d of annotation\n", name, code, own; codes += code; open = 0 }
  END {
    printf "       together     %2d lines of code, %d of annotation in %d annotations\n", codes, notes, all
    printf "%-7s%d lines of annotation, of 6\n", (notes > 6 ? "MISSED" : "met"), notes
    exit notes > 6
  }' "$example/$decide" || red=$((red + 1))
awk '/^ *(\/\/|$)/ { next } /cfg_attr\(tauten_reader/ { marks++; next } { lines++ } END { printf "       the laws     %2d lines, and %d marks of one line\n", lines, marks }' "$example/$laws"
echo "-- small kernels"
./cases.py || red=$((red + 1))
echo "examples: $red red"
[ $red = 0 ]
