#!/usr/bin/env bash
# ask.sh NAME CHECKOUT PROMPT.md [FILE.md ...]
# One question about the design NAME to a model of another maker, which can read and not write.
# At most two questions a design; the second goes on in the session of the first, with the same runner.
# SECOND_OPINION_MODEL names the model and has no default; SECOND_OPINION_THINKING sets its effort.
# SECOND_OPINION_RUNNER is `pi` (the default: reading tools only) or `codex` (a read-only sandbox).
# State is kept per project, named after the main checkout of CHECKOUT.
set -euo pipefail

thinking=${SECOND_OPINION_THINKING:-max}
runner=${SECOND_OPINION_RUNNER:-pi}

[ $# -ge 3 ] || { sed -n '2,8s/^# //p' "$0" >&2; exit 2; }
name=$1 tree=$(realpath -e "$2") prompt=$(realpath -e "$3")
shift 3
[[ $name =~ ^[a-z0-9][a-z0-9-]*$ ]] || { echo "a name is lower-case letters, digits and -" >&2; exit 2; }
[ -f "$tree/.git" ] || { echo "$tree is no linked work tree: git worktree add --detach DIR HEAD" >&2; exit 2; }
model=${SECOND_OPINION_MODEL:-}
[ -n "$model" ] || { echo "set SECOND_OPINION_MODEL to a strong model of another maker" >&2; exit 2; }
case $runner in pi | codex) ;; *) echo "SECOND_OPINION_RUNNER is pi or codex" >&2; exit 2 ;; esac
command -v "$runner" > /dev/null || { echo "$runner is not installed" >&2; exit 2; }

project=$(basename "$(dirname "$(git -C "$tree" rev-parse --path-format=absolute --git-common-dir)")")
state=${XDG_STATE_HOME:-$HOME/.local/state}/$project-second-opinion
mkdir -p "$state/$name"
cd "$state/$name"
exec 9> lock
flock -n 9 || { echo "a question on $name is still open" >&2; exit 3; }
round=1
[ -s 1.md ] && round=2
[ -s 2.md ] && { echo "both rounds on $name are used; settle the rest by a run, a proof or the owner" >&2; exit 3; }

# A round 1 from before the runner was recorded was asked through pi.
if [ "$round" -eq 2 ] && [ "$(cat runner 2> /dev/null || echo pi)" != "$runner" ]; then
    echo "round 1 on $name went through another runner; its session is there" >&2
    exit 2
fi

files=("$prompt")
for f in "$@"; do files+=("$(realpath -e "$f")"); done
out=$state/$name/$round.md
err=$state/$name/$round.err

ask_pi() {
    timeout 3000 pi -p --model "$model" --thinking "$thinking" \
        --session-dir "$state/$name/session" --session-id "$name" \
        --tools read,grep,find,ls --no-mcp --no-extensions --no-skills --no-context-files --no-approve \
        "${files[@]/#/@}" < /dev/null > "$out.part" 2> "$err"
}

# The user's configuration is left out because the servers it names run outside the sandbox. Without
# `never`, a resumed session may ask to leave the sandbox, and an automatic reviewer may allow it.
ask_codex() {
    local events=$state/$name/$round.jsonl session=$state/$name/codex-session resume=() f
    [ "$round" -eq 1 ] || resume=(resume "$(cat "$session")")
    for f in "${files[@]}"; do printf '<file name="%s">\n' "$(basename "$f")"; cat "$f"; printf '\n</file>\n'; done |
        timeout 3000 codex exec --sandbox read-only --ignore-user-config --ignore-rules \
            -c approval_policy="never" -c project_doc_max_bytes=0 -m "$model" -c model_reasoning_effort="\"$thinking\"" \
            --json -o "$out.part" "${resume[@]}" - > "$events" 2> "$err" || {
        local failed=$?
        grep -E '"type":"(error|turn\.failed)"' "$events" >> "$err"
        return "$failed"
    }
    [ "$round" -eq 2 ] && return
    sed -n 's/.*"type":"thread.started","thread_id":"\([^"]*\)".*/\1/p' "$events" > "$session"
    [ -s "$session" ] || { echo "codex named no session, so round 2 could not go on in it" >> "$err"; return 1; }
}

rm -f "$out.part"
status=0
(cd "$tree" && "ask_$runner") || status=$?
if [ "$status" -ne 0 ] || [ ! -s "$out.part" ]; then
    echo "no answer (exit $status); this round is not used up:" >&2
    tail -n 5 "$err" >&2
    exit 1
fi
mv "$out.part" "$out"
echo "$runner" > runner
echo "round $round of 2: $out"
