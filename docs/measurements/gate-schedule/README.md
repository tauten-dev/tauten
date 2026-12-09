# Gate schedule baseline (#135) — measurement log

**Partial baseline.** A component is not a whole PR or RC. Times below are
seconds, not estimates of defect reduction. Blank/not run is not zero.
The timings are for these source trees, not for whatever is now on `main`:

| Project | Immutable source | What is on the critical path at this pin |
|---|---|---|
| Tauten | `e0cd58bad07f7192db22670cc6560ae90c88be83` | Local `cargo tauten check`; PR `.github/workflows/ci.yml` (plus `proofs.yml` on its path filters). Local RC = ordinary gate + committed record check. Publication additionally needs full proofs in the tag workflow. |
| Strop | [`ef777130`](https://github.com/stropdev/strop/tree/ef777130e9dd01459340cbc48e6faae5d98bce07) | `.github/scripts/tauten-structure.sh` checks two workspaces. The PR includes Linux `test` and `ssh-pythonfree` and a **Windows** GUI build; structure alone is not that PR. `release-local.sh qualify` also requires green CI on the exact SHA and local proofs. |
| Gripsack | [`c4916bc4`](https://github.com/gripsack-dev/gripsack/tree/c4916bc4c1fd182f8df8cc4600d87c52401cd621) | Two Tauten checks in the Dockerfile `test` build step. The trusted qualification runs the gates in `.ci/pilot.json`: test, e2e, audit, proofs, model, package, smoke. A local check is not qualification. |

## Local check samples

[Commands](local.py) · [raw wall/CPU/exit for each sample](local.csv).
2026-12-09, one x86-64 Linux/WSL2 host (6.18.58.1, Ryzen 9 9950X3D,
32 logical CPUs, 30 GiB RAM). Native commands confined to logical CPUs
8–11, at most four Cargo build jobs. Rust 1.98.0 and the SHA256SUMS-checked
0.9.1 `cargo-tauten` Linux release (build `01bc4d37`). The Strop layer gate
uses that exact pre-downloaded binary. With ordinary disposable clones in
`$copies/{tauten,strop,gripsack}` at the pins above and that binary on PATH:

```sh
taskset -c 8-11 python3 local.py "$copies" > local.csv
```

Three **paired** samples of each command. Cold = empty Cargo *target*
directory, warm = immediately repeat with the same target; dependency
registry, pinned executables and OS page cache are not flushed. A structural
pass may still load metadata but does not compile the program. Wall time is
monotonic elapsed time; CPU is summed native child user+system time. The
CPU cap is not a reservation: #126 and other builds ran concurrently. These
are noisy workstation samples, not latency promises. Nonzero exit is kept:
at this Tauten pin the committed record has 215 carried results and is
ship-level, so checking `--require-level full` **refuses by design**.

| Local lane | Cold / warm median wall (s) | Result (three pairs each) |
|---|---:|---|
| Tauten workspace check | 22.48 / 4.39 | pass |
| Strop layer script (both workspaces) | 75.42 / 55.02 | pass; allowlisted scope only, not every finding |
| Gripsack's two tier checks together | 87.49 / 16.57 | pass |
| Gripsack full-level record read | 1.19 / 1.10 | pass; 59 claims |

## PR and release paths

- Tauten ordinary gate: [`tauten-gate.sh`](tauten-gate.sh) from the pinned
  disposable clone, after `docker compose --profile build build tools`.
  The primed tools image is outside the timer. Three fresh Compose projects'
  worth of cache volumes (cold) and immediate repeat (warm); remove volumes
  between pairs, never prune a shared builder. Docker Engine 29.10.1,
  Compose v5.8.1, four CPU quota, 6 GiB. Wall includes invocation and
  teardown of the run container; CPU comes from its cgroup v2 `usage_usec`,
  not from timing the Docker client. Stops on a failing gate.
- Tauten full proof leg: [`tauten-proofs.sh`](tauten-proofs.sh) from the same
  pin, four CPUs and 8 GiB. Timings exclude pulling the pinned image. The
  service starts with image-provided dependencies every time; it does **not**
  persist the prior Lean build. First/repeat describes that policy; don't
  infer a persistent warm-target speedup.
- Strop release qualifier: `taskset -c 8-11 /usr/bin/time -f '%e %U %S %x'
  sh .github/scripts/release-local.sh qualify 0.81.0`. [Raw refusals](strop-qualify.csv):
  fresh command then repeat, three pairs. The [required CI run](https://github.com/stropdev/strop/actions/runs/48377115984)
  on this source was cancelled. **No release qualification time was observed**;
  bypassing its check to collect a number would time a different policy.
- [Adopter Compose collector](adopter-compose.py): `taskset -c 12-15 python3
  adopter-compose.py PROJECT CLONE NEW_OUTPUT_DIR`. This runs Gripsack's
  listed pilot gate commands (not Buildbot queueing or promotion), and Strop's
  `qualify 0.81.0` on `9718bd1e1e66224156ebdeee25382039046f87b8`, a green CI
  pin with the same CI workflow as the cancelled pin. Each pair gets its own
  BuildKit worker and four-CPU affinity, 6 GiB per container. The CPU columns
  separate the host CLI subprocess tree from the worker and services' cgroups;
  they exclude Docker daemon overhead. No shared-builder pruning or public
  status updates. Failed commands stop the run.
- The Strop Windows lane and remaining project-wide PR/RC success costs have
  no completed three-pair baseline in this log yet. Do not rank schedules
  for #136 using this partial data or add parallel-job durations as wall time.

## Negative rehearsals

[Executable commands](rehearse.py) · [transcripts](rehearsal.txt).
`python3 rehearse.py /path/to/tauten /path/to/gripsack` with the pinned CLI on
PATH. Uses additional disposable clones without remotes and a `touch` marker
in place of submission. Tauten uses `c2e9f774`, a **full** record, so a
pre-existing level failure cannot explain the negative. Each case first
requires the clean scoped check and full-record check to pass.

- Tauten: disable overflow checks → TAU-H001. Gripsack: remove `sha2` from
  the manifest crate's closed dependency list → TAU-T003.
- Carry the original record into a commit changing the gate script: fails
  freshness, 0/76 (Tauten) and 0/59 (Gripsack), though still full.
- Change only the README: full record **still passes**. Comparing the
  candidate to the SHA qualified before the edit rejects both. No marker,
  registry upload, remote tag, draft release, or release asset in any case.

Separately `python3 scripts/test_release_workflow.py` exercises the checked-in
job graph and plants missing edges and status overrides. Replacing just the
`publish.if` expression in a copy of the actual YAML by `always()` makes
`ReleaseWorkflow.test_checked_in_graph` fail, exit 1. This tests the workflow
declaration; no local script claims to emulate the GitHub Actions scheduler.
