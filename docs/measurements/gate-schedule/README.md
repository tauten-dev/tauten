# What qualification costs (#135)

Use these wall-time bands to choose a schedule, **not** to compare machines or
infer defect reduction. On 2026-12-09 we selected the last ten successful
runs per workflow and event (all nine available for Tauten's PR gate).
A workflow span is the first successful job's start to the last one's finish:
it includes gaps between jobs but not queueing before the first job. Parallel
jobs overlap. These are medians of successful runs, not pass rates or CPU
times; pins, caches, gate scope and runners changed across the sample.

| Project | Edit and pull request | Release qualification |
|---|---|---|
| Tauten | Self-check on the already-built workspace: **seconds** (median 24 s). Ordinary PR gate: **tens of minutes**, median 32 min, range 29–81 min. The scenario stage took about 2–3 min in the two runs with that stage. Scanner mutation stage: median 24 min (21–68 min). | Full nightly proofs: **about two hours** (median 119 min, 74–191 min). Successful tag workflow including gate, full proofs and publication: median 108 min, 78–196 min. Its proof job alone: median 103 min. Do not add the gate job to it. |
| Strop | Layer check across the two workspaces: **about a minute** (55–57 s in the three runs with that named job). The whole PR including Windows GUI, Linux and SSH: **tens of minutes** (median 30 min, 13–35 min). | `release-local.sh qualify` requires green CI for the exact SHA **and** runs local tests and native proofs. The PR band is not an end-to-end RC measurement. There is no hosted release job to time. |
| Gripsack | Weekly hosted audit: **seconds to a few minutes** (median 13 s); **not** the PR gate. The required Buildbot pilot's `test` stage, which includes the tier checks: median 2½ min (19 s–3 min) in the ten most recent completed local qualifications. No standalone timing of the split lint invocations. | The seven-stage pilot includes package/smoke. **Tens of minutes**: median 28 min (23–40 min) from first stage start to last finish. Native proofs: median 22 min (16–33 min). This is not the time to upload the already-qualified bytes. |

**Reproduce from history; no builds:**

```sh
python3 actions.py > actions.csv
python3 gate-stages.py > gate-stages.csv
python3 buildbot.py ~/.local/share/buildbot-ci > buildbot.csv
```

- [`actions.py`](actions.py) uses `gh run list --workflow … --event … --status
  success --limit 10` and `gh run view ID --json jobs`; [raw rows](actions.csv)
  include the project, commit, run ID and timestamps. To audit a row use
  `gh run view ID -R OWNER/REPO`. [`gate-stages.py`](gate-stages.py) reads
  `gh run view ID --log` for those Tauten PRs and subtracts adjacent
  `scripts/gate` stage markers ([raw stage spans](gate-stages.csv)). The
  historical scanner selections were not all the size of today's selection.
- `gh workflow list -R gripsack-dev/gripsack` has audit, fuzz and upstream
  watch, not the current required PR/release gate. Historical PR `ci.yml`
  runs are from October, before the current pilot. Instead of mislabelling
  an audit or rerunning CI, [`buildbot.py`](buildbot.py) reads existing
  qualification and receipt records for the [project-owned gate list](https://github.com/gripsack-dev/gripsack/blob/c4916bc4c1fd182f8df8cc4600d87c52401cd621/.ci/pilot.json).
  [Sanitized rows](buildbot.csv) contain only UTC finish, source commit,
  stage and duration. Exact candidate qualification, not publication, was
  measured. Stage medians need not sum to the overall median.
- The earlier concurrent workstation runs are **void for cost**. Only their
  [local exit statuses](local-outcomes.csv), [Strop refusals](strop-qualify-outcomes.csv)
  and control observations are retained. `--require-level full` refused
  Tauten's ship record (215 carried results); Gripsack's 59 claims met full
  level. Strop's [cancelled CI run](https://github.com/stropdev/strop/actions/runs/48377115984)
  stopped qualification as intended. On [the green pin](https://github.com/stropdev/strop/actions/runs/48373776628)
  the stopped BuildKit worker yielded **no** successful qualification.
- The ordinary gate at `e0cd58b` caught 197/223 scanner mutants (26 unviable)
  and 64/64 in the second selection. It then **failed** `cargo deny`:
  `serde_json` 1.0.154, RUSTSEC-2026-0649/-0650/-0659. The lock update in
  `3dcbcda` (1.0.157) must still pass the real gate. A failed baseline gate
  is never evidence for a release.

## Local-only costs

No cold/warm matrix. Never repeat a gate simply because it ran outside
GitHub Actions: prefer its existing CI receipt. Where only a local gate can
answer the question, record its commit, command, `uptime` (1/5/15-minute
load), CPU cap, nice value, exit and approximate duration **once**. Docker's
client affinity/niceness does not cap the container: apply the cap and
scheduling priority to the work itself. Do not overlap heavy jobs. No further
local observations are required for #135. For a ship run needing full
recalibration, budget **hours**: `gh run list -w release.yml` and the
`proofs / proofs` job rows in `actions.csv` show 9,710 s at v0.9.1
(run 47529064443), 11,485 s at v0.8.0 (47433797007), and 7,183 s at
v0.7.0 (47329888792). Those jobs run full proofs, not the incremental
ship planner. With reuse the historical [D2 trial](../../archive/STATUS.md) took
about 1–2 min with zero or one mutant re-run.

## Negative rehearsals

[Commands](rehearse.py) · [transcripts](rehearsal.txt).
`python3 rehearse.py /path/to/tauten /path/to/gripsack` with the pinned
0.9.1 CLI on PATH. Disposable clones without remotes, a `touch` marker in
place of submission. Tauten uses `c2e9f774`, a full record, so a pre-existing
level failure cannot explain the negative. Each control first checks that the
clean scoped check and full-record check pass.

- Tauten: disable overflow checks → TAU-H001. Gripsack: remove `sha2` from
  the manifest crate's closed dependency list → TAU-T003.
- Carry the record into a commit changing the gate script: freshness fails,
  0/76 (Tauten) and 0/59 (Gripsack), though still full.
- Change only the README: the full record **still passes**. Comparing the
  candidate with the SHA qualified before the edit rejects both. No marker,
  registry upload, remote tag, draft release or asset in any case.

`python3 scripts/test_release_workflow.py` checks the real job graph and
plants missing dependencies and status overrides. Replacing `publish.if`
with `always()` makes the checked-in-graph test fail, exit 1. No local script
claims to emulate the GitHub Actions scheduler.
