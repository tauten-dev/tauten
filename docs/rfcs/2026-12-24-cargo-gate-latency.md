---
rfc: "2026-12-24-cargo-gate-latency"
title: "Measure and reduce Cargo gate latency without changing coverage"
status: draft
implementation: not-started
authors:
  - astra
created: 2026-12-24
updated: 2026-12-24
issue: null
milestone: null
supersedes: []
superseded_by: []
blocked_on: []
---

# RFC: Measure and reduce Cargo gate latency without changing coverage

## Summary

Keep Cargo authoritative. Collect comparable stage timings from existing CI logs first. Use them to choose **one** experiment: scanner mutation scheduling, compiler caching across isolated worktrees, or test execution. Specify a reusable diagnostic report so that different workspaces can answer the same question without adopting a common gate.

## Motivation

[Historical measurements](../ADOPTING.md#L302) put the built-workspace self-check at 24 seconds median, the two scanner selections together at 24 minutes median (21–68 minutes), and scheduled full proofs around two hours median. These are different workloads, not a breakdown of one run. We don't know the compilation share. [An eight-CPU comparison](2026-11-28-bounded-build-resources.md#L453) cut proof time from 47 to 37 minutes by changing concurrency. That is a reason to test scheduling, not a predicted saving for Rust mutants.

[CI](../../.github/workflows/ci.yml) wraps the entire [gate](../../scripts/gate) in one step and removes the volumes afterwards. Inside, `step` already prints headings. A timestamped log can distinguish build from test, but not both scanner commands from one another. Repeated Cargo invocations alone do not show repeated compilation.

## Proof obligations

None: no decision logic changes. The report is tested, not proved. No time, cache hit or missing sample changes a verdict, test selection, deadline, proof binding, calibration or release requirement. [Trust boundaries](../../proofs/TRUST.md) stay in force. Failed-run proof reuse belongs to [#125](https://github.com/tauten-dev/tauten/issues/125); check effectiveness to [#136](https://github.com/tauten-dev/tauten/issues/136). Neither is a timing shortcut.

## Behaviour and design

An offline reader takes one timestamped gate log plus CI metadata and writes `target/gate-times.jsonl` (overwritten per invocation, not committed). No change to Cargo commands, gate exit status, `claims.json` or release artifacts. Example row, synthetic:

```json
{"v":1,"run":"42:1","sha":"abc123","lane":"pr","runner":"ubuntu-24.04","image":"unknown","target":"empty","stage":"build","start_ms":4100,"elapsed_ms":72000,"basis":"log","complete":true}
```

`run` includes attempt. Times are relative to the start of the enclosing step, measured between top-level markers, not CPU time. Use an allowlist of exact headings for the gate revision, not arbitrary command output. `complete` means a bounded interval, never success. Join job conclusion separately. An absent end, ambiguous marker, backwards timestamp or truncated run yields `complete:false` and null duration for affected intervals; never impute zero. Leave startup, tail and gaps unassigned; reconcile intervals against enclosing wall time. Do not charge Compose teardown to the last command. Report missing stages separately. No raw logs, absolute paths or environment dumps in artifacts.

If history cannot resolve a significant interval, add markers only in a subsequent measurement change: bracket both scanner commands and the final stage separately with stable IDs and monotonic offsets (`basis:clock`). Preserve `set -euo pipefail`, snapshot cleanup and the original failure status. Do not time by wrapping shell functions in a conditional. Avoid nested or parallel totals; proof jobs, image rehearsal and queue delay are separate series.

## Rollout and proposed GitHub issue bodies

Propose `later` for triage, A first. Link each issue to this RFC and check live duplicates before filing. B–D depend on A; use ordinary CI for comparisons, not a local build matrix. A negative or inconclusive report is a valid deliverable. No tool enters the pinned image by this decision.

### A. Attribute PR gate wall time from timestamped CI logs

- Take the last 20 completed ordinary PR gate attempts with available logs in one gate revision/runner class. Publish run links, selection window, exclusions and actual sample count. Separate failures, cold image rehearsals, retries, missing logs and unknown cache state. Report medians and ranges for complete successful runs only.
- Implement the reader above. Separate workspace build, workspace tests (including any further compilation), scenarios, self-check, scanner campaigns, fresh packaging and unassigned time. Use Cargo's own completion lines to identify test compilation where available; otherwise label the combined interval. Do not infer test execution by summing per-test durations.
- Deliver a table in `docs/dry-runs/` ranking seconds per run and frequency. If unassigned time exceeds 10% of median gate duration, resolve the largest gap before ranking. For worktree latency use separate developer observations, never extrapolate from CI's empty volumes.

### B. Compare scanner mutation worker counts under a fixed CPU budget

- [CI](../../.github/workflows/ci.yml) sets a two-CPU quota. The [runner](../../crates/cargo-tauten/src/mutants/tool.rs) clamps workers to `available_parallelism()`: when that reports two, requests for four versus two are identical. Record the effective count first. Compare two workers against one on two CPUs; four against two only on an eight-CPU runner. Keep the two current file/regex selections separate, serial and unchanged, including their 180-second timeouts. Record per-selection baseline, build and test wall times where available, peak memory, throttling and total elapsed time.
- Compare exact selected sites and outcomes, not just counts. Reject any missing site, changed result, new timeout, worker interference or infrastructure failure. Keep worker targets isolated. Recommend a default change only for at least 15% lower median combined elapsed time with no higher peak memory or end-to-end regression. Do not change proof-mutant scheduling.

### C. Measure bounded sccache across fresh worktrees

- Pick up only with evidence of repeated Rust compilation. Compare normal `cargo build --locked --workspace --all-targets` with the same command using a pinned sccache and `CARGO_INCREMENTAL=0`; include an uncached nonincremental control. Compare empty cache, priming cost, a new checkout at another path with a populated cache, then the same small leaf edit per arm. Each checkout owns `target/`.
- Limit the temporary compiler cache to 5 GiB within one trusted job. Report wall time, bytes, hits, misses, non-cacheable calls and builds to amortize priming. No global wrapper: exclude Tauten's Clippy wrapper, packaging (must use a fresh target), proof, mutant and release jobs. Never import untrusted PR artifacts.
- Recommend opt-in only for at least 30% faster populated-cache fresh builds versus normal Cargo, at most 5% warm-edit regression and matching test results on the same inputs. Delete the trial cache afterwards.

### D. Compare nextest with Cargo including doctests

- Pick up only if actual test execution accounts for at least 15% of median ordinary gate time. Compare `cargo test --locked --workspace` with pinned `cargo nextest run --locked --workspace` **plus** `cargo test --locked --workspace --doc` from equivalent post-build targets. Include discovery and recompilation. Same concurrency budget, no retries.
- Compare test identities by package, target and name, ignored tests, doctests, compile-fail fixtures and outcomes. Plant a failing unit test and a failing doctest in separate disposable copies; both paths must refuse both. Leave playground and mutation runners unchanged.
- Recommend adoption only for at least 20% lower median combined test time, unchanged coverage and no whole-gate regression. Otherwise keep Cargo alone.

## Evidence and tests

For A, replay synthetic complete, failed, repeated-heading, missing-stage, truncated and out-of-order logs; compare a hand-timed example and ensure no interval is counted twice. If adding markers, force a nonzero exit and check status, remaining stages and snapshot cleanup against the original gate.

For B–D, use at least five matched CI pairs per comparison before recommending adoption. Alternate order, fix SHA, image, lockfile, CPU/memory limits and initial target state within pairs. Publish paired deltas and range, failures and exclusions. If noise obscures the gain, report inconclusive. Thresholds are proposed human review criteria, not CI checks. Follow [workstation limits](../../AGENTS.md); no repeated local heavy runs. Normal project gates still apply to implementation.

## Compatibility, reversibility and alternatives

Remove the reader and any optional markers to revert. Unknown report versions are not comparable. A second build graph would add parity obligations before we have measured duplicate work. A shared writable target would compromise isolation. Doing nothing leaves scanner scheduling and compilation costs indistinguishable at CI step granularity.

## Decision log

- 2026-12-24: Proposed historical attribution before any new dependency or gate default. No pilot results yet.
