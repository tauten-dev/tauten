#!/usr/bin/env bash
# The full release.yml proof job (never publishes). No persistent build
# cache in this service: every run gets the pinned image's prebuilt deps.
# Run from the pinned ordinary clone; results go outside that checkout.
set -eu -o pipefail
[[ $(git rev-parse HEAD) == e0cd58bad07f7192db22670cc6560ae90c88be83 && -z $(git status --porcelain) ]]
out=$(realpath -m "$1"); mkdir "$out"
export COMPOSE_PROJECT_NAME="tauten135proofs-$$" TAUTEN_PROOFS_CPUS=4 TAUTEN_PROOFS_MEMORY=8g
compose=(docker compose -f compose.proofs.yaml)
trap '"${compose[@]}" down -v' EXIT
"${compose[@]}" pull proofs >"$out/pull.log" 2>&1
printf 'project,case,pair,target,wall_s,container_cpu_s,exit\n' >"$out/times.csv"
for pair in 1 2 3; do
  for state in first repeat; do
    log="$out/$pair-$state.log"
    start=$(date +%s%N); status=0
    "${compose[@]}" run --rm proofs sh -c '
      cpu() { awk "\$1 == \"usage_usec\" { print \$2 }" /sys/fs/cgroup/cpu.stat; }
      start=$(cpu); rc=0; sh /repo/proofs/container.sh || rc=$?
      echo "container_cpu_usec=$(($(cpu)-start))"; exit "$rc"
    ' >"$log" 2>&1 || status=$?
    stop=$(date +%s%N); used=$(awk -F= '/^container_cpu_usec=/{print $2}' "$log")
    awk -v p="$pair" -v s="$state" -v dt="$((stop-start))" -v cpu="$used" -v rc="$status" \
      'BEGIN {printf "tauten,proofs,%d,%s,%.3f,%s,%d\n",p,s,dt/1e9,(cpu==""?"NA":sprintf("%.3f",cpu/1e6)),rc}' >>"$out/times.csv"
    [[ $status == 0 ]] || exit "$status"
  done
done
