#!/usr/bin/env bash
# ask.sh NAME CHECKOUT PROMPT.md [FILE.md ...]
# One question about the design NAME to a model of another maker, through `pi`, with reading tools only.
# At most two questions a design; the second goes on in the session of the first.
# SECOND_OPINION_MODEL names the model and has no default; SECOND_OPINION_THINKING sets its effort.
# State is kept per project, named after the main checkout of CHECKOUT.
set -euo pipefail

thinking=${SECOND_OPINION_THINKING:-max}

[ $# -ge 3 ] || { sed -n '2,7s/^# //p' "$0" >&2; exit 2; }
name=$1 tree=$(realpath -e "$2") prompt=$(realpath -e "$3")
shift 3
[[ $name =~ ^[a-z0-9][a-z0-9-]*$ ]] || { echo "a name is lower-case letters, digits and -" >&2; exit 2; }
[ -f "$tree/.git" ] || { echo "$tree is no linked work tree: git worktree add --detach DIR HEAD" >&2; exit 2; }
model=${SECOND_OPINION_MODEL:-}
[ -n "$model" ] || { echo "set SECOND_OPINION_MODEL to a strong model of another maker" >&2; exit 2; }
command -v pi > /dev/null || { echo "pi is not installed" >&2; exit 2; }

project=$(basename "$(dirname "$(git -C "$tree" rev-parse --path-format=absolute --git-common-dir)")")
state=${XDG_STATE_HOME:-$HOME/.local/state}/$project-second-opinion
mkdir -p "$state/$name"
cd "$state/$name"
exec 9> lock
flock -n 9 || { echo "a question on $name is still open" >&2; exit 3; }
round=1
[ -s 1.md ] && round=2
[ -s 2.md ] && { echo "both rounds on $name are used; settle the rest by a run, a proof or the owner" >&2; exit 3; }

files=("@$prompt")
for f in "$@"; do files+=("@$(realpath -e "$f")"); done
out=$state/$name/$round.md
status=0
(cd "$tree" && timeout 3000 pi -p --model "$model" --thinking "$thinking" \
    --session-dir "$state/$name/session" --session-id "$name" \
    --tools read,grep,find,ls --no-mcp --no-extensions --no-skills --no-context-files --no-approve \
    "${files[@]}" < /dev/null > "$out.part" 2> "$state/$name/$round.err") || status=$?
if [ "$status" -ne 0 ] || [ ! -s "$out.part" ]; then
    echo "no answer (exit $status); this round is not used up:" >&2
    tail -n 5 "$state/$name/$round.err" >&2
    exit 1
fi
mv "$out.part" "$out"
echo "round $round of 2: $out"
