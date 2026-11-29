---
rfc: "2026-11-28-read-only-adoption-additions"
title: "Three read-only additions: check one package, show the ship plan, a versioned agent profile"
status: accepted
implementation: complete
authors:
  - fable
created: 2026-11-28
updated: 2026-11-29
issue: https://github.com/tauten-dev/tauten/issues/87
milestone: "0.3.0"
supersedes: []
superseded_by: []
blocked_on: []
---

# RFC: Three read-only additions for adopters

Covers [#87](https://github.com/tauten-dev/tauten/issues/87),
[#93](https://github.com/tauten-dev/tauten/issues/93) and
[#86](https://github.com/tauten-dev/tauten/issues/86) in milestone 0.3.0.
Each part can be accepted or rejected on its own.

## Summary

1. `cargo tauten check --package <crate>` (and `obligations`): run the
   structural and Clippy checks for the named crates only. Rules that need
   the whole workspace are reported as **not run**, never as clean.
2. `cargo tauten proofs --level ship --plan`: print what a ship run would
   re-run and why, start no process, write nothing.
3. The agent profile carries the version of the CLI that wrote it;
   `cargo tauten init --refresh-profile` rewrites it; `check` warns when
   the committed copy is not the running CLI's.

None of them changes a verdict that exists today.

## Motivation

- **Gripsack and Strop** each have one proved `no_std` kernel crate and a
  large IO-heavy remainder. The only question worth asking first is what
  the kernel tier says about that crate, Clippy included. Today that means
  copying the crate into a one-member workspace by hand, which drops the
  workspace's lint tables and profiles
  ([gripsack#392](https://github.com/gripsack-dev/gripsack/issues/392)).
  Gripsack's open decision, whether the check becomes a gate for
  `gripsack-kernel` only
  ([gripsack#419](https://github.com/gripsack-dev/gripsack/issues/419)),
  cannot be taken up without it.
- **The ship plan** can only be seen by starting the gate (#93: a real
  274-mutant run was started by accident).
- **Writfold's** committed profile was the 18 November text from tauten
  0.0.2 to 0.2.0; its pin-move procedure now regenerates it in a scratch
  workspace because `init` leaves an existing file alone (#86).

## Proof obligations

- **`--package`: kernel.** A rule's scope joins the rule facts in `rule`
  (`Scope::Crate | Scope::Workspace`), and one function decides what a
  selection may report:

  ```rust
  pub enum Ran { Ran, NotRun }
  pub const fn ran(scope: Scope, selected: bool, whole_workspace: bool) -> Ran;
  ```

  Theorems: `ran_spec`; `workspace_rule_not_run_under_selection` (a
  workspace-scope rule under a selection is `NotRun`);
  `unselected_crate_not_run`; `whole_workspace_runs_all` (without
  `--package` every rule runs: today's behaviour). The run's result goes
  through the existing `control::admit` reading, where `Seen::NotRun`
  never satisfies a control, so "not run" cannot be summarised as clean.
  Mutants: `workspace-rule-runs-under-selection` (breaks `ran_spec`,
  `workspace_rule_not_run_under_selection`); `unselected-runs` (breaks
  `ran_spec`, `unselected_crate_not_run`); `selection-default`
  (`whole_workspace` ignored; breaks `ran_spec`, `whole_workspace_runs_all`).
- **`--plan`:** none: no decision logic changes. It prints the result of
  the planner a real run uses (`ship_plan`, decided by `binding::fresh`).
- **Profile:** the comparison is `binding::same_bytes` (proved), as the
  generated-file stage uses. The new finding is a rule-table row with its
  fixtures.
- **Tested and unproved:** argument parsing, the `cargo clippy -p`
  invocation, output rendering; the `ship.rs` harness asserts that the
  mutants `--plan` lists are the mutants a real run then runs.

## Behaviour

### `--package`

```console
$ cargo tauten check --package gripsack-kernel --assume-tier gripsack-kernel=kernel
...
250 error(s), 0 warning(s)
not run (package selection): TAU-T001, TAU-T002, TAU-H001; <n> other crate(s)
```

- A tier is needed only for the named crates (manifest or `--assume-tier`).
- The workspace's own lint tables and profiles apply, unlike the
  one-member copy.
- `--format json` ends with one line
  `{"not_run":["TAU-T001","TAU-T002","TAU-H001"],"reason":"package selection","crates_not_run":<n>}`.
- A baseline is matched only for the named crates; entries of other crates
  are neither matched nor reported stale (TAU-R001 is not run for them).
- Exit code: as today, over what ran.
- ADOPTING gains a fourth route, "one kernel crate", and says that a gate
  built on it is a check of that crate, not of the workspace.

### `--plan`

`cargo tauten proofs --level ship --plan` prints, per claim, fresh or
stale with the first input that moved; per mutant, reuse or run; the
unbound inputs; and the refusals a real run would hit before the gate
(TAU-R002, a pending record, a mutant site). Exit 0 when a plan was
computed, 1 when a real run would be refused, 2 when tauten could not run.

### Agent profile

- First line: `<!-- tauten agent profile, cargo-tauten 0.3.0. Generated: do not edit; project rules go in AGENTS.md. -->`.
- `cargo tauten init --refresh-profile` rewrites `AGENTS.tauten.md` and
  nothing else. `init --write` still leaves an existing file alone and now
  says how to refresh it.
- `check` adds a warning, `TAU-R004`, when `AGENTS.tauten.md` exists and
  its bytes are not the running CLI's profile. No finding when the file is
  absent: committing the profile stays optional.

## Design

`--package` filters the crates the structural scan visits and passes
`-p <crate>` to the Clippy pass; the workspace model is still loaded
whole, so tiers, lint tables and dependency edges are read as today.
`--plan` returns after the planner, before `[gate] command` or `try`. The
profile text is the one embedded in the binary (`agent_profile()`), with
the version line added.

## Compatibility and reversibility

All three are additive. Without the new flags nothing changes, except the
`TAU-R004` warning for a project with a committed older profile (a
warning: exit code unchanged). Reverting removes flags and one rule.

## Alternatives

- **Document the one-member-workspace recipe** (#87's no-fit exit). It
  works today and stays the interim route, but it drops workspace settings
  and cannot be a gate on the real tree.
- **`--no-write` for the plan.** It still starts the gate.
- **A profile checksum in the manifest.** A second place to keep in step;
  comparing the file with the binary's own text needs none.
- **Report workspace rules as clean under a selection.** Rejected: that is
  the silent pass the acceptance gate forbids.

## Evidence and tests

- `--package` on tauten's own workspace: findings for one crate equal the
  findings for that crate in a whole-workspace run.
- On disposable copies of Gripsack and Strop: the kernel-crate result
  equals the recorded one-member-workspace counts, or the difference is
  explained by a workspace lint table.
- `--plan` against a real ship run in the `ship.rs` harness.
- Profile: a stale fixture warns; `--refresh-profile` makes it pass.

## Rollout

1. `--plan` (no proof work).
2. Kernel `ran`, theorems and mutants through the proofs gate; then
   `--package` and the ADOPTING route.
3. Profile version, `--refresh-profile`, `TAU-R004`.

## Unresolved questions

1. **Owner:** does `baseline` also take `--package` (a baseline for one
   crate of an otherwise untiered workspace)? Default: yes, writing only
   that crate's entries; without it the one-crate route cannot become a
   gate.
2. **Owner:** `TAU-R004` at warn in every tier, or an error once a project
   has committed the profile? Default: warn.

## Decision log

- 2026-11-28: drafted from the adoption review of Writfold and Gripsack.
- 2026-11-29: accepted by the owner, all three parts, who delegated the open questions to the defaults: (1) `baseline` also takes `--package` and writes only the named crates' entries; (2) `TAU-R004` is a warning in every tier.
- 2026-11-29: implementation complete on `main` (integration 0c0dc93, proof record dd8df85: 65/65 claims, record version 2; gate and proofs CI green). Issues #87, #93, #86 closed. Ships in 0.3.0.
