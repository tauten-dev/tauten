#!/usr/bin/env bash
# Run in a disposable ordinary clone (compose mounts just the repo, not a
# linked worktree's gitdir). Sysfs accounts the container's descendants,
# unlike /usr/bin/time around the docker client. Excludes image build/pull.
# Usage: bash tauten-gate.sh /outside/checkout/new-output-dir
set -eu -o pipefail
[[ $(git rev-parse HEAD) == e0cd58bad07f7192db22670cc6560ae90c88be83 && -z $(git status --porcelain) ]]
out=$(realpath -m "$1"); mkdir "$out"
export COMPOSE_PROJECT_NAME="tauten135-$$" TAUTEN_CPUS=4 TAUTEN_JOBS=4 TAUTEN_MEMORY=6g
cleanup() { docker compose down -v >&2; }
trap cleanup EXIT
printf 'project,case,pair,target,wall_s,container_cpu_s,exit\n' > "$out/times.csv"
for pair in 1 2 3; do
  for state in cold warm; do
    log="$out/$pair-$state.log"
    start=$(date +%s%N)
    status=0
    docker compose run --rm gate sh -c '
      cpu() { awk "\$1 == \"usage_usec\" { print \$2 }" /sys/fs/cgroup/cpu.stat; }
      start=$(cpu); rc=0; scripts/gate || rc=$?
      echo "container_cpu_usec=$(($(cpu)-start))"; exit "$rc"
    ' > "$log" 2>&1 || status=$?
    stop=$(date +%s%N); used=$(awk -F= '/^container_cpu_usec=/{print $2}' "$log")
    awk -v p="$pair" -v s="$state" -v dt="$((stop-start))" -v cpu="$used" -v rc="$status" \
      'BEGIN {printf "tauten,gate,%d,%s,%.3f,%s,%d\n",p,s,dt/1e9,(cpu==""?"NA":sprintf("%.3f",cpu/1e6)),rc}' >> "$out/times.csv"
    # No warm timing of a gate that never finished. Inspect its first error.
    [[ $status == 0 ]] || exit "$status"
  done
  cleanup  # fresh target, registry and git volumes for the next pair
 done
