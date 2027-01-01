#!/usr/bin/env bash
# The referee gate: every test here that solves nothing, on the Alloy package named in
# alloy-pin.json. Run by the `referee` gate of .ci/pilot.json and by ci.yml.
#
# Needs bash, python3, curl, tar and Docker (for the pinned JDK image). `xtask gate` fails
# when a test program in tests/ is not named here.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"

work="$(mktemp -d)"
container=
cleanup() {
  [[ -z "$container" ]] || docker rm "$container" >/dev/null || true
  rm -rf "$work"
}
trap cleanup EXIT

step() { echo "referee gate: $*"; }

step "fetch the pinned Alloy package"
origin="$(python3 -c 'import json; o = json.load(open("alloy-pin.json"))[0]["origin"]; print(o["url"], o["sha256"])')"
read -r url sha <<<"$origin"
curl -sSfL --retry 3 -o "$work/alloy.tar.gz" "$url"
echo "$sha  $work/alloy.tar.gz" | sha256sum -c
mkdir "$work/alloy"
tar xzf "$work/alloy.tar.gz" -C "$work/alloy" --strip-components 1
export PATH="$work/alloy/bin:$PATH"

step "take the JDK out of the image that reader.py pins"
image="$(python3 -c 'import reader; print(reader.JDK_IMAGE)')"
container="$(docker create "$image")"
docker cp -q "$container:/opt/java/openjdk" "$work/jdk"

step "compile AlsTree.java in the pinned JDK image"
python3 reader.py build --docker
step "example trees, positions and refusals, on the runtime bundled with Alloy"
python3 tests/test_reader.py --java "$work/alloy/lib/runtime/lib/server/libjvm.so"
step "the same with a JDK, which compiles the reader on first use"
rm -r build
JAVA_HOME="$work/jdk" python3 tests/test_reader.py
step "referee tests that solve nothing"
python3 tests/run_tests.py --no-alloy --skipped-to "$work/skipped"
skipped="$(cat "$work/skipped")"
[[ "$skipped" =~ ^[0-9]+$ ]]
step "the inventory from the tree"
python3 tests/test_tree.py
step "the tree check, on planted faults and on every file generated for the models here"
python3 tests/test_treecheck.py
python3 tests/test_check_trees.py
models=()
for model in tests/models/*.als ../../models/relational/*.als; do
  [[ "$model" == tests/models/does_not_compile.als ]] || models+=("$model")
done
python3 tests/check_trees.py "${models[@]}" --refused tests/models/does_not_compile.als
# The CI puts this count in the gate's receipt and in the status of the run.
if [[ -n "${CI_GATE_REPORT:-}" ]]; then
  echo "{\"skipped\": $skipped}" > "$CI_GATE_REPORT"
fi
echo "tools/alloy-referee/gate.sh: PASSED, $skipped test case(s) skipped on this machine"
