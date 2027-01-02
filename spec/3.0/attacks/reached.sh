#!/usr/bin/env bash
# Measures which functions of the standard library, and which constructs, the kernels of the three skeletons use, and
# which of the listed ones a program of the corpus tries. Compares with ../fragment/reached.txt.
#   ATTACKS_IMAGE=<image with the toolchain> ./reached.sh            compare
#   ATTACKS_IMAGE=<image with the toolchain> ./reached.sh --bless    record
# run.sh does not call it, ../check.sh does: it needs the crates that the sketch's macros are built with, from Cargo's registry on this
# machine (run ../sketch/check.sh once), and it changes whenever a skeleton does.
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
if [[ -n "${ATTACKS_IMAGE:-}" ]]; then
  repo=$(cd ../../.. && pwd)
  exec docker run --init --pull never --network none --cpus 6 --memory 12g --user "$(id -u):$(id -g)" --rm \
    -e HOME=/tmp -e CARGO_HOME=/tmp/cargo -v "$repo:/work/repo" \
    -v "${CARGO_HOME:-$HOME/.cargo}/registry:/registry:ro" -w /work/repo/spec/3.0/attacks \
    "$ATTACKS_IMAGE" bash -c 'mkdir -p $CARGO_HOME && ln -s /registry $CARGO_HOME/registry && exec ./reached.sh "$@"' _ "$@"
fi
export CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-6}" CARGO_TERM_QUIET=true
RUSTUP_TOOLCHAIN=$(basename "$(rustc --print sysroot)") # and not the one that the sketch names
export RUSTUP_TOOLCHAIN
work=$here/target/reached
mkdir -p target/runs
out=$(mktemp -d "$here/target/runs/reached-XXXXXX")
(cd probe && nice -n 10 cargo build --locked --offline)
export ATTACKS_TABLES=$here/reached ATTACKS_RULES=new PROBE_OUT=$out RUSTC_WORKSPACE_WRAPPER=$here/probe/target/debug/probe
# The form before optimisation, in the crates below the kernels too; otherwise bodies of the library are copied into them.
export RUSTFLAGS="--cfg tauten_reader -Zmir-opt-level=0" CARGO_PROFILE_DEV_OPT_LEVEL=0
# The probe answers while it compiles, so each package is compiled again.
rm -rf "$work"/debug/build/sketch-* "$work"/debug/.fingerprint/sketch-* "$work"/debug/build/e4-* "$work"/debug/.fingerprint/e4-*
(cd ../sketch && nice -n 10 cargo check --locked --offline --target-dir "$work" -p sketch-batch -p sketch-interactive -p sketch-cargo-tauten)
mapfile -t corpus < <(cut -f1 reached/e4.tsv | grep -v '^#')
nice -n 10 cargo check --locked --offline --target-dir "$work" "${corpus[@]/#/-p}"

names() { sed -n "s/^ *$1 //p" "${@:2}" | cut -f1 | sort -u; } # entry or construct, accounts...
kernels=("$out"/sketch-*.txt)
programs=("$out"/e4-*.txt)
for k in "${kernels[@]}"; do
  grep -q '^answer  0 entries' "$k" && { echo "reached: nothing was read of $(basename "$k" .txt)" >&2; exit 1; }
done
listed() { grep -v '^#' ../fragment/entries.tsv | awk -F'\t' '$2 == "listed" { print $1 }' | sort -u; }
allowed() { grep -v '^#' ../fragment/constructs.tsv | awk -F'\t' '$2 != "unknown" { print $1 }' | sort -u; }
{
  echo "entries listed            $(listed | wc -l)"
  echo "entries refused by name   $(grep -v '^#' ../fragment/entries.tsv | awk -F'\t' '$2 == "refused"' | wc -l)"
  echo "reached by a kernel       $(names entry "${kernels[@]}" | wc -l)"
  echo "  and not on the list     $(comm -23 <(names entry "${kernels[@]}") <(listed) | wc -l)"
  echo "tried by a program        $(comm -12 <(names entry "${programs[@]}") <(listed) | wc -l)"
  echo "constructs allowed        $(allowed | wc -l)"
  echo "used by a kernel          $(names construct "${kernels[@]}" | wc -l)"
  echo "used by a program         $(comm -12 <(names construct "${programs[@]}") <(allowed) | wc -l)"
  echo
  for k in "${kernels[@]}"; do
    echo "$(basename "$k" .txt) $(sed -n 's/^answer  //p' "$k")"
    # What keeps a kernel out of the fragment today, one line a reason.
    { grep -E '^ +unknown: ' "$k" || true; } | sed 's/^ *//' | sort -u | sed 's/^/  /'
  done
  echo
  echo "listed, and no program tries it:"
  comm -13 <(names entry "${programs[@]}") <(listed) | sed 's/^/  /'
} >"$out/reached"
if [[ "${1:-}" == --bless ]]; then cp "$out/reached" ../fragment/reached.txt; fi
diff ../fragment/reached.txt "$out/reached" >&2 || { echo "CHANGED fragment/reached.txt: another set of functions is reached" >&2; exit 1; }
head -8 ../fragment/reached.txt
