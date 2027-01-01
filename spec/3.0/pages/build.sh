#!/usr/bin/env bash
# Fills the blocks of the 3.0 pages and writes ../STATUS.md.
#   ./build.sh                    write
#   ./build.sh --check            write nothing; fail when a page is stale, says more than its status row, or has a
#                                 formula typed by hand, and when a row of ../status or ../regress is not right
#   ./build.sh --check --strict   also fail while a page is not converted or a regression row is owed
#   ./build.sh --pin NAME...      accept what the Lean statements behind these rows say now: a label of ../status,
#                                 an id of ../regress, or a whole table such as P06
set -euo pipefail
cd "$(dirname "$0")"
exec nice -n 10 cargo run --quiet --locked -- "$@"
