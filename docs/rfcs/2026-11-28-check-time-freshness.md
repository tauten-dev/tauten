---
rfc: "2026-11-28-check-time-freshness"
title: "Check-time freshness per claim, and a stale proof record as its own finding"
status: accepted
implementation: not-started
authors:
  - fable
created: 2026-11-28
updated: 2026-11-29
issue: https://github.com/tauten-dev/tauten/issues/101
milestone: "0.3.0"
supersedes: []
superseded_by: []
blocked_on: []
---

# RFC: Check-time freshness per claim, and a stale proof record as its own finding

Covers [#101](https://github.com/tauten-dev/tauten/issues/101),
[#99](https://github.com/tauten-dev/tauten/issues/99) and
[#100](https://github.com/tauten-dev/tauten/issues/100), the cut line of
milestone 0.3.0.

## Summary

`cargo tauten check` decides whether a recorded claim still discharges a
kernel finding from **named inputs per claim**, with the proved
`binding::fresh`, instead of one fingerprint per crate. An edit that is not
an input of a claim (a file under `tests/`, a comment or an `[[amend]]` in
`proofs/claims.toml`, another claim's entry) no longer withdraws its
subsumption.

When a claim is stale, `check` says so **once**, as a new finding
`TAU-R003`, and marks each site that is an error only for that reason as
*owed* to it. The sites stay errors and the exit code stays 1.

Nothing changes for ship-level reuse, for the gate protocol, or for a
project with no proof record.

## Motivation

Writfold made `check` a required quality step
([writfold#173](https://github.com/writfold-dev/writfold/issues/173)). On
`9afa5942` it printed 188 errors; 182 had one cause, a record seven commits
old, and nothing in the output said so (#100). Its step now compares the
record's commit with `git diff` over two directories before calling
tauten, an approximate copy of a decision tauten makes exactly. Any edit
under `crates/writfold-core/` or `proofs/`, including a unit test or
retiring a spent `[[amend]]` (#99), needs a proof-gate run before the push
(#101). Gripsack and Strop would meet the same rule on the day they record
claims.

## Proof obligations

- **Kernel, freshness:** `binding::fresh(recorded, current)`, unchanged. No
  new theorem: `fresh_iff`, `missing_key_never_fresh`,
  `extra_key_never_fresh` and `changed_never_fresh` already say that a
  moved, added or removed input is never fresh. What changes is the list of
  inputs the shell hands it.
- **Kernel, standing of a site:** new in `subsume`:

  ```rust
  pub enum Standing { Subsumed, Owed, Open }
  pub const fn standing(tier: Tier, finding: Finding,
                        listed: bool, proved: bool, fresh: bool) -> Standing;
  pub fn any_stale(fresh: &[bool]) -> bool;
  ```

  `Owed` is a site that would be subsumed if its claim were fresh.
- **Theorems** (`proofs/Tauten/Subsume.lean`):
  - `standing_spec`: the full case table.
  - `standing_subsumed_iff_subsumes`: `standing … = Subsumed ↔ subsumes … = true`
    (the existing function and its four theorems keep their meaning).
  - `owed_iff`: `Owed ↔ kernel ∧ arithmetic-or-indexing ∧ listed ∧ proved ∧ ¬fresh`.
  - `unproved_never_owed`: with `proved = false` or `listed = false` the
    result is `Open`. A new unproved site is never hidden as owed.
  - `owed_never_subsumed`: an owed site is not subsumed.
  - `any_stale_iff`: true exactly when some entry is `false`; false on the
    empty list (no record, no finding).
- **Mutants** (`proofs/mutants.py`), each with the theorems it must break:
  - `owed-without-proved` (drop `proved`): `standing_spec`, `owed_iff`,
    `unproved_never_owed`.
  - `owed-without-listed`: `standing_spec`, `owed_iff`, `unproved_never_owed`.
  - `owed-when-fresh`: `standing_spec`, `owed_iff`.
  - `owed-outside-kernel`: `standing_spec`, `owed_iff`.
  - `owed-is-subsumed` (return `Subsumed` for the owed case):
    `standing_spec`, `standing_subsumed_iff_subsumes`, `owed_never_subsumed`.
  - `stale-needs-all` (`any_stale` true only when every entry is false):
    `any_stale_iff`.
- **Rule table:** `TAU-R003` is a row of the rule table, so the existing
  table and fixture theorems (`Table`, `Rule`) cover it; it needs a reject
  fixture (`rej-stale-record`) and an accept fixture.
- **Tested and unproved:** the shell that lists the inputs (below). It is
  a scanner, tested by one fixture per input class: an edit that must
  stale, and an edit that must not. `proofs/TRUST.md` names the condition
  the verdict rests on: the listed inputs include every file the
  translation and proofs of the claim are produced from. Check-time
  subsumption is therefore "decided by the kernel over inputs listed by a
  tested scanner", as ship-level reuse already is.

## Behaviour

Illustrative output (the counts and names are examples):

```console
$ cargo tauten check
error[TAU-R003]: proofs/claims.json is stale for 3 of 195 claims (recorded at 9095a233)
  = first moved input: rust:crates/writfold-core/src/bind.rs (claim `bind::answered`)
  = fix: run `cargo tauten proofs` and commit the record
error[TAU-P003] (owed to TAU-R003): crates/writfold-core/src/bind.rs:78: indexing may panic
...
9 error(s) (8 owed to a stale proof record), 1384 warning(s), 217 accepted by the baseline
```

JSON: the `TAU-R003` line carries `stale_claims`, `claims`, `commit` and
`moved` (claim and first moved input key, at most 20). An owed site
carries `"owed_to":"TAU-R003"`. Exit code: unchanged.

What an existing project can notice (the changelog entry): fewer edits
stale a record; a stale record adds one `TAU-R003` line and an `owed_to`
key; a record written by 0.3.0 has one more key per claim.

## Design

**Inputs of one claim at check time.** The record gains a per-claim map
`check_inputs`; `check` recomputes the same map from the working tree and
asks `binding::fresh`.

| Key | Bytes | Why it is an input |
|---|---|---|
| `claim` | the claim's own entry in `claims.toml`, canonical form | the claim that was proved |
| `gate` | the `[gate]` table | what ran |
| `rust:<path>` | each Rust source file of the claimed crate and of the workspace members it depends on, except files under `tests/`, `benches/` and `examples/` | `check` has no drift stage, so the Rust side is bound directly |
| `manifest:<path>`, `toolchain` | the crate and workspace `Cargo.toml` (versions removed, as today) and the toolchain file | extraction reads them |
| `lean:`, `proof:`, `mutant:`, `exact:` | the claim's ship inputs (`claim_inputs`), unchanged | the translation reached, the proof files, the mutants |
| `proofs:<path>` | every other file under `proofs/` that is not a Lean file, `claims.toml` or `claims.json` | gate scripts, image pin, lakefile: not yet bound more finely ([#91](https://github.com/tauten-dev/tauten/issues/91)) |

Not inputs, so they stale nothing: `[[amend]]` entries (#99 needs only its
fixture), comments and other claims' entries in `claims.toml`, and files
under `tests/`, `benches/`, `examples/`. The exclusion of those three
directories is dropped, and the whole crate directory bound as today, if
any bound Rust file names a path outside `src/` with `#[path]`, `include!`,
`include_str!` or `include_bytes!`.

**What this does not yet narrow.** A Rust file under `src/` that the
translation does not reach (Writfold's `diag/`) still stales every claim
of the crate. A claim with an exact-set mutant is bound to every Lean file
(0.2.1), so any proof-file edit still stales it until
[#92](https://github.com/tauten-dev/tauten/issues/92). Step 2 below is the
proposal for the first; it is not part of acceptance.

**Step 2 (later, behind evidence): only the translated files.** Aeneas
writes `Source: '<path>', lines …` on every extracted declaration. The
`rust:` inputs of a claim become the files named on the declarations it
reaches, plus the crate roots, build scripts and every file that contains
`macro_rules!`. This rests on the scanner more than step 1 does. It ships
only after a differential run (on tauten and on one adopter copy):
generated edits to files outside the bound set leave a fresh translation
byte-identical. The scenario harness
([#112](https://github.com/tauten-dev/tauten/issues/112)) is the place for
it. Until then the project-side route is to move untranslated code out of
the kernel crate.

**Stale finding.** `check` computes `fresh` per recorded claim, `standing`
per site, and emits `TAU-R003` when `any_stale`. A pending merge record
and a missing record are as today: no subsumption, no `TAU-R003`.

## Compatibility and reversibility

- A record without `check_inputs` (written before 0.3.0) is decided by the
  crate-level fingerprint, as today. No recalibration at upgrade; the next
  recording run writes the new map.
- The record's readers refuse unknown fields, so `check_inputs` is a
  format change: record version 2, admitted by `version::admit`; 0.3.0
  reads 1 and 2. An older binary refuses a version 2 record by name.
- Ship-level reuse ignores `check_inputs`. `fingerprint` is still written.
- Reverting: stop reading `check_inputs`; the fingerprint rule returns.

## Alternatives

- **Do nothing; the adopter compares commits itself.** Writfold's
  stopgap. It is approximate, per project, and unproved.
- **Use the ship inputs alone at check time.** Unsound: they are read from
  the committed translation, which only the gate's drift stage ties to the
  Rust source. A function edited without re-extraction would look fresh.
- **Let a stale record pass CI as "owed".** Rejected as a default; see
  question 2.
- **Bind per Rust item, not per file.** Line spans move with any edit
  above them, and the drift stage already fails on a moved span.

## Evidence and tests

- Fixture per input class (stale / not stale), including: a `tests/` edit,
  a retired `[[amend]]`, a `claims.toml` comment, another claim's entry, a
  `src/` edit, a `#[path]` escape, a gate script edit.
- Property kept by test: whenever the new rule says fresh, the old
  crate-level fingerprint differs only by excluded inputs.
- On a copy of Writfold at a commit with a lagging record: one `TAU-R003`,
  the owed count equals the sites that become subsumed after a recording
  run, and the remaining errors are the real ones.
- Quality, unit and the full proofs gate.

## Rollout

1. Kernel `standing` and `any_stale`, theorems and mutants, through the
   proofs gate (0.3.0).
2. `check_inputs` in the record and the check-time decision; #99's fixture
   (0.3.0).
3. `TAU-R003` and `owed_to`, RULES.md, the agent profile, ADOPTING (0.3.0).
4. Step 2, only with its differential evidence (not before 0.4.0).

## Unresolved questions

1. **Owner:** record version 2 in 0.3.0, or hold `check_inputs` for the
   0.4.0 record batch (#85, #91, #94, #92) so that the format changes
   once? Default: version 2 now, because no recalibration is needed and
   0.3.0's goal depends on it.
2. **Owner:** may an adopter's CI pass while sites are owed (Writfold's
   fallback, "fail on new findings, report a stale record as owed")?
   Default: no. `TAU-R003` is an error; a project that wants the weaker
   gate filters `owed_to` in its own step and labels that step itself.
3. **Owner:** should `cargo tauten baseline` refuse to record owed sites?
   Default: yes, with the `TAU-R003` message; recording them creates slots
   that go stale (TAU-R001) at the next recording run.

## Decision log

- 2026-11-28: drafted from the adoption review of Writfold and Gripsack.
- 2026-11-29: accepted by the owner, who delegated the open questions to the defaults: (1) record version 2 in 0.3.0; (2) no, `TAU-R003` is an error and owed sites stay errors; (3) yes, `baseline` refuses to record owed sites. Step 2 (translated files only) stays outside acceptance, behind its differential evidence.
