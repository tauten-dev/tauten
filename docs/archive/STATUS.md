# Status

> **Archived.** Describes tauten 0.x, which the 2.0 rewrite replaced; many names in it no longer exist. Kept for the record ([index](README.md)).

Updated 2026-12-20. Name final: tauten; license MIT; code at github.com/tauten-dev/tauten (public). Every line says how far an item got:
**specified → implemented → exercised**. "Exercised" means it ran against
real input in this repository, and the evidence is named. Versions 0.0.1
0.0.2, 0.0.3, 0.0.4, 0.0.5, 0.0.6, 0.1.0, 0.2.0, 0.2.1, 0.2.2, 0.3.0, 0.4.0, 0.5.0, 0.6.0, 0.7.0, 0.8.0, 0.9.0 (without `cargo-tauten`) and 0.9.1 are on crates.io; the site is at tauten.dev. Benchmark: no
defect-reduction benefit established (ceiling; held-out run stopped by its
go/no-go rule; audited findings were not defects).

## 0.11.0 qualification

The full and lite candidates share the CLI and non-proof tools. See the
[measured layers](ADOPTING.md#build-measurements), [bounded examples and
controls](ADOPTING.md#kani-loom-and-tlc-by-hand-from-the-image) and
[proof-base parity](../../CHANGELOG.md#0110). The gate and mutants use lite;
the proof gate and new projects use full. `scripts/rehearse-images --candidate both`
builds both locally without publishing. The tag job, not the rehearsal,
pushes to GHCR. [#155](https://github.com/tauten-dev/tauten/issues/155)
tracks the separate public pull check.

## 0.10.1 qualification

`cargo tauten mutants` is implemented. The [real-tool fixtures](https://github.com/tauten-dev/tauten/blob/v0.12.0/scripts/test_mutant_runner.py) exercise capped and uncapped allocation, changed lines versus changed crates, stale entries, and sharding. The [Strop comparison](https://github.com/tauten-dev/tauten/issues/126) tracks real-adopter evidence separately from release qualification. The public tools image is not the proofs image; a successful tagged `tools-image` job is the publication record.

## 0.10.0 (2026-12-10)

- **Qualification before publication: exercised** (#135). [Gate schedule,
  cost evidence and negative rehearsals](../measurements/gate-schedule/README.md).
- **Test-suite calibration: exercised**, not proved (#126 step 1). The
  [three-project report](../dry-runs/mutation-calibration-2026-12-09.md) names
  the tests that kill each mutant and the survivor swaps a count misses.
  The mutation-policy RFC is still a draft for the owner.

## 0.9.1 (2026-12-05)

- **Re-runnable publish: implemented** (`scripts/publish`). It publishes in
  dependency order and skips a version already on crates.io. It retries a
  failure, and checks that its list names every publishable crate.
  Exercised by the 0.9.1 release run.

## 0.9.0 (2026-12-05)

- **`rsys_inv_of_spec`: proved** (#121). Audited; used by
  `Tauten.MachineWorld.counter_behind_spec`.
- **Crash restarts: proved** (#122). `Crash`, `SysCrashReachable`,
  `RSysCrashReachable`, their inductions and transfers, audited. The
  miniature `publisher_old_or_new` holds across crashes. A tearing crash, a
  restart from the dropped write, and a crash-free-only invariant each fail,
  and each failure is proved.
- **Quiet runs: proved** (#117). `rrun` and its lemmas, `QuietReachable`,
  `rsys_quiet_bounded`, `rsys_quiet_converges` and `rsys_quiet_can_finish`,
  audited. `countdown` shows both the bound and convergence. Separate
  examples show that the adversary would break the bound
  (`adversary_runs_on`) and that a retrying machine can still finish but
  with no bound (`retrying_unbounded`). Adopter use: Gripsack's T2
  (gripsack#490), not yet.
- **Narrowed field-notation binding: implemented and exercised** (#124).
  The full gate at 70b396c reported zero `uses` misses on 76 claims.
  Writfold measured zero misses on 2603 theorems with a replica. Unit,
  `ship.rs` and playground-trial tests cover it, and the planted defect is
  still found.
- **`proofs try` names: implemented and exercised** (Writfold #401).
  Comma lists, and unknown names refused with exit 2:
  `crates/cargo-tauten/tests/proofs.rs`.

## 0.8.0 (2026-12-04)

- **Partial runs share one baseline: implemented and exercised** (#120,
  reported by Gripsack). A run judges only the baseline entries of the
  crates it visited and, under `--structure-only`, of the structural pass;
  `crates/cargo-tauten/tests/ratchet.rs` on `fixtures/cases`.
- **An existing proof gate: documented and exercised** (#118).
  `docs/ADOPTING.md`, "An existing proof gate"; `fixtures/own-gate` (a
  hand-written gate that prints the result lines and checks no proof) and
  `crates/cargo-tauten/tests/own_gate.rs`: proved, subsumed, owed to
  TAU-R003 after an edit, each missing line failing the claim, and
  `--check-record --require-level full`. No gap found, so no RFC.

## 0.7.0 (2026-12-04)

- **Closed dependency lists: proved, implemented and exercised** (#115).
  `layout::t003` and `layout::t003_declared` over a `DepList`, proved in
  `proofs/Tauten/Layout.lean` with six mutants; read from `allowed-deps` and
  `kernel-deps`; exercised by eight fixtures under `fixtures/cases`
  (`rej-dep-*`, `acc-dep-*`) on path stubs in `fixtures/stubs`.
- **`ureq` in the network list: implemented and exercised** (#119),
  fixture `rej-ambient-http` on a path stub.
- **Declared bans: implemented and exercised** (#114). Decided by Clippy
  over resolved paths, severity by the proved `rule::finding_severity`;
  the reader and the mapping of an unresolved path are tested
  (`crates/cargo-tauten/tests/bans.rs` on `fixtures/bans`).

## 0.6.0 (2026-11-30)

- **Record provenance: proved and exercised** (#85). Kernel
`provenance::meets` (`proofs/Tauten/Provenance.lean`: `meets_full_iff`,
`meets_ship_iff`, `unknown_level_never_meets`, `carried_never_full`,
`full_implies_ship`, five mutants) decides whether a record meets a level.
The record (version 3) names the `cargo-tauten` that wrote it, the level of
the run and, per mutant result, whether this run observed it or carried it;
`proofs --check-record [--require-level full|ship]` checks it read-only.
Full record at 8f4ae51: 75 of 75 claims, 150 mutants.
- **Ship binds the gate and the tools: exercised** (#91). Ship-level inputs
gain the support files under `proofs/`, the `[gate] code` files and the tool
identities the gate reports (image ID, Lean, Charon, Aeneas); a record with
no tool identity is never reused, and a moved tool stops the gate with the
record untouched.
- **Ship-versus-full trial covers the narrowings: exercised** (#112, #94,
#92). The generator now covers what the narrowed
bindings depend on (translation files importing each other, proof files
importing a subset of them and each other, bare, qualified, field and decoy
mentions, an audit file importing everything, an unrelated file built or
not), and two wrong narrowings are planted beside the historical defects:
the mention rule without field notation (#94) and an import cone without
downward imports (#92), found in 5 and 4 cases and reduced to reproducers
of 13 and 16 lines with one edit. About 90 seconds of gate time.
- **Narrower bindings (#94, #92): tested, measured on a real split
translation without the real Lean build.** On a pinned read-only copy of
Writfold's proofs (HEAD df4a4629: 247 claims, 44 translation modules in
`Extracted/WritfoldCore/`, 72 other Lean files), the mean number of `lean:`
inputs per claim goes from 341.6 to 183.1 with the narrowed mention rule
(median 416 to 201, max 531 to 398); on tauten's own 75 claims from 185.0 to
112.4. With `mutant_roots = ["Writfold.lean"]` an exact-set mutant that
changes one translation module is bound to a mean of 57.6 of 116 Lean
files (median 64, range 2 to 98) for the 357 of Writfold's 415 (claim,
mutant) pairs whose Rust file names a translation module (24 distinct
cones; the other 58 keep the every-file binding). That is computed with
`changed` set to the module named like the mutated Rust file: Writfold's
gate reports no `changed` today, so its real binding stays every-file until
it does. Without `mutant_roots` every cone is 114 of 116 files (the audit
file imports everything). No import in the
built files was unresolved. Not measured: the `rebuilt` control against a
real Lake build of that copy (it needs the Lean toolchain with Mathlib and
the Aeneas support library, absent here), the completeness control on
Writfold's proofs (the `USES` report needs the same build). On tauten's
own 75 claims the completeness control is **measured**: the full gate at
8f4ae51 reports zero `uses` misses (the first run reported 78, all through
Lean auxiliaries such as `match_1` and `_proof_1` that Lean shares between
identical definitions; the audit now follows them without reporting them).
Writfold's binding is therefore **tested**, checked by the `uses` control
on its next full gate, not shown complete.

## 0.5.0 (2026-11-30)

- **Campaign verdicts in the kernel: proved** (#103). `campaign::seen`,
`keep` and `calibrated` (10 theorems in `proofs/Tauten/Campaign.lean`, 7
mutants) decide when a generated-test campaign passes, which shrink
candidate is kept, and whether a property has a negative control. Full
record at 43f71aa: 74 of 74 claims, 145 mutants.
- **Property-testing playground: exercised** (#103). The unpublished
`playground/scenarios` runner, with its queue example, runs in the commit
gate (27 tests). The planted FIFO defect reduces to `push 0; push 1; pop`
and replays; the no-op control fails; without negative controls the result
is `uncalibrated`; a timeout, a missing tool, broken setup or cleanup,
zero cases, exhausted rejections, another property and a failure that does
not reproduce each give their own result and never a pass. Verdicts are
`tested`, never `proved`.
- **Ship-versus-full trial on tauten's own planner: exercised** (#112).
Generated extracted layouts, claims, mutants and edit sequences; ship
reuse from the previous record must equal a full run on the same tree.
The current planner passes 60 cases. The historical defects of #79
(per-file closure of `lean:` inputs) and #80 (empty fingerprint for an
undefined mutant), planted only in a copy built under the target directory,
are found in 5 and 3 cases and reduced to reproducers of 13 and 19 lines
that replay.
## 0.4.0 (2026-11-30)

- **Subsumption under the allocation bound: exercised** (#89).
`fixtures/proofs-subsume` has a recorded gate run: 4 of 7 claims proved, 2
proved under the named assumption `ALLOC.object-size`, whose sites are
reported "subsumed under" and counted apart (`tests/proofs.rs`). Kernel
`outcome::total_ok`, `subsume::ground` and `subsume::credit` are proved
(13 theorems, 11 mutants) in tauten's own record, 71 of 71 claims, 138
mutants. Not yet run on an adopter: the RFC's trial on a copy of Strop's
kernel (20 obligations in `intervals.rs`).
- **Subject-bound stamps: implemented and proved** (#96). Kernel
`stamp::verify` and `advance` (9 theorems, 6 mutants); `Marked` replaces
`Versioned`; the example `Counter` in `tauten-proof-instances` proves that
other subjects and other incarnations are refused. The Strop boundary trial
that waits on it is #110.
- **Persisted-shape lock and TAU-R005: exercised** (#113). On a disposable
copy of Gripsack at the commit before its 0.59 receipt regression
(`0ecafe30~1`), two entries were declared: `PackageReceipt` alone, and
`PackageReceipt` with `CondaRuntimeReceipt` and `SystemRuntime`, the types
its fields reach. `--record` locked both (0.1 s). Applying the regressing
commit (`SystemRuntime` gains the defaulted `required_by`) made the second
entry `changed (item:…/conda/validate.rs::SystemRuntime)`, `persisted`
exit 1, `--record` refused, and `check --structure-only` report one
`TAU-R005` error; `--accept --disposition migrated` cleared it. The first
entry stayed current: the scanner does not see the definition of a field's
type unless it is declared, as documented.
- **TAU-H002 (kernel-scoped overflow checks): rejected at step 1** (#88).
A package override traps only non-generic, non-inlined code of the crate
(rustc 1.98.0, with and without LTO), so the rule would be unsound; the
TAU-H001 explanation documents the override with that limit.

## 0.3.0 (2026-11-29)

- **Check-time freshness per claim: exercised** (#101, #99). Claims record
`check_inputs` (record version 2) and `check` decides each claim's freshness
with the proved `binding::fresh`. On tauten itself, the 0.3.0 version bump
(manifests only) made `check` report the record stale for 65 of 65 claims,
with first moved input `manifest:Cargo.toml`. On the same tree,
`proofs --level ship --plan` reported all 65 claims fresh for ship reuse,
because the translation did not move. Narrower inputs (tests, comments,
other claims, retired amendments) are covered by the freshness tests and
fixtures/rej-stale-record.
- **TAU-R003, a stale record as one finding: exercised** (#100). The finding
above is one error naming the claim and the moved input, not one kernel
error per site. Owed sites are marked `owed_to`, and `baseline` refuses
them (tests in `tests/proofs.rs`). Kernel `subsume::standing` and
`any_stale` are proved in Subsume.lean, with measured mutants.
- **`check --package`: exercised** (#87). `check --package
tauten-check-kernel` on tauten checked one crate and printed `not run
(package selection): TAU-H001, TAU-R005, TAU-T001, TAU-T002; 5 other crate(s)`. Which
rules do not run is decided by the proved `rule::ran`. Gripsack's
kernel-only gate (gripsack#419) is the adopter trial.
- **`proofs --level ship --plan`: exercised** (#93). Shown above: it
starts nothing and writes nothing.
- **Versioned agent profile, `init --refresh-profile`, TAU-R004:
implemented and tested** (#86, tests in `tests/init.rs`).

## 0.2.2 (2026-11-29)

- **Real two-parent reconcile: exercised** (#62). On a scratch two-crate-free workspace (one kernel crate `arith`, the stock
`init --proofs` template) and the pinned image
`ghcr.io/tauten-dev/proofs-toolchain:lean-4.35.0-aeneas-c5eb4a2-charon-8cae8fd`,
with `cargo-tauten` built from b2c695d. Base 2b71166 (`min_u32`, proved);
parent A 1295ab5 adds `max_u32`, parent B 0f6e687 adds `dist_u32`, each with
a theorem, claim and mutant and each gated (2 of 2 proved). Merging B into A
conflicts in `lib.rs`, `Proofs/Arith.lean`, `claims.toml`,
`Extracted/Arith.lean` and `claims.json`. Only the first three were resolved
by hand; `proofs reconcile` regenerated the translation (17 s) and wrote a
`pending-merge` record for exactly those two parents with a three-claim
registry and no verdicts. At the merge commit 679cb29 that tree, file list
included, is byte-identical (sha256 957680a5…) to a clean extraction of a
fresh clone with `Extracted/` deleted. While pending, `proofs export`
refused ("a pending merge record, not evidence") and `check` subsumed
nothing. `--level ship` on the merge reported no evidence to reuse, ran the
full gate and promoted the record (version 1, commit 679cb29, 3 of 3
proved). Ship against full, each from its own clean clone of one later
commit: a75f174 (one function changed, all proofs in one file) re-ran all
three mutants on ship, because the shared proof file binds every claim to
every definition it names (#94); ce477e4 (proofs split one file per
function, then the same kind of change) ran only `dist-swapped` and reused
the other two. Both pairs agree on every claim and (claim, mutant) pair
(outcome, badge, assumptions, status, broken theorems, direct set). With a
fresh record `check` reported both TAU-N001 findings in `dist_u32` as
subsumed; with a record made stale by an uncommitted `Cargo.toml` edit it
reported them as plain errors with no staleness finding (#100, #101).

## 0.2.1 (2026-11-28)

Milestone 0.2.1 fixes closed: #79, #80, #77, #81, #75, #78 (PR #95, on
`main` at a611328), plus the bounded proof gate (#82, open until the serial
qualification run). Exercised: the full proof gate on 430fbd2 proved 62 of
62 claims (3 under named assumptions) and calibrated 109 mutants under the
bounded gate (8 CPUs, 2 jobs × 4 Lean threads; 3281 s, 3822 MiB peak). Ship
against full with the real tools (#83 parity: per claim outcome, badge and
assumptions; per (claim, mutant) status, broken ∩ theorems and exact
`direct`): on a changed commit (a comment in a bound proof file, 49a37bf)
ship re-ran 108 mutants, reused none, and agreed with full on 62 claims and
156 (claim, mutant) pairs; on an unchanged commit (a611328) ship ran no
mutant, reused all 62 claims, and agreed with the full record. Reuse on
tauten's own proofs is therefore all-or-nothing today: mutants with an exact
`direct` set are bound to every Lean file (the sound-first fallback; finer
reuse is #92). Input discovery and timings are **tested/measured**, not
Lean-proved. From 0.6.0 the gate scripts, `[gate] code` files and the
reported tool identities are bound (#91), and the record says which level
produced it and whether each result was observed or carried (#85).
Not exercised: a real-tool split-translation run (non-blocking follow-up);
the serial #82 qualification run.

## 0.2.0 (2026-11-22)

Milestone 0.2 core items closed: #65, #64, #60, plus #61 (no fit recorded)
and #68 (site part live). Exercised: the full proof gate on 91699a2 proved
62 of 62 claims (3 under named assumptions) and calibrated 109 mutants
(5278 s); `rsys_inv_of_step` and the `MachineWorld` miniature build and pass
the axiom audit; bounded `ReadDir` reads are tested on a real directory and
on chunked, interrupted and failing readers (exact limit, one over, at most
one probe byte past the limit, `u64::MAX`, IO error after a prefix, UTF-8),
and the 0.1 calls fail to compile (doctests). The Writfold inventory
comparison (#61) matched 108 of 160 shared claims and is recorded as no fit
(#71–#74). Not exercised: `rsys_inv_of_step` in an adopter proof (#69);
bounded reads in an adopter crate.

## 0.1.0 (2026-11-21)

Milestone 0.1.0 closed: #54, #55, #58, #14, #38; #13 (A9) and #35 (D1)
moved to 0.2 by the owner (see `docs/ROADMAP.md` and `CHANGELOG.md`).
Exercised: the full proof gate on 95676aa proved 62 of 62 claims (3 under
named assumptions) and calibrated 109 mutants, each breaking exactly its
expected theorems (4612 s); publication to a previously absent target is
proved old-or-new under SyncFile and durable under all three named laws,
with a necessity theorem for each; the fixtures/inherit consumer inherits
`tauten-check-kernel@0.1.0:charge` from the shipped kernel `claims.json`;
`init --write` and custom target roots by integration tests on real
`cargo metadata`. Not exercised: the helpers in an adopter crate; bounded
reads (#64) and rustdoc warnings (#65) are in 0.2.

## 0.0.6 (2026-11-21)

Milestone 0.0.6 closed: #49, #50, #51, #52, #53, #57, #59 (see
`docs/ROADMAP.md` and `CHANGELOG.md`). Exercised: the release workflow
skipped publishing when proofs failed on a drifted commit, and rehearsed a
publish after the gate (24 min) and full proofs (65 min) passed on main;
`proofs draft` re-drafted a removed claim on a real proof gate, which then
proved it; `proofs reconcile` on an adopter-shaped two-parent fixture with
a stand-in generator. Not exercised: `proofs draft --inventory` on a real
custom gate (#61), and `reconcile` with a real Charon/Aeneas translation.

## 0.0.5 (2026-11-21)

Discipline and proofs roadmap items closed on `main`: T4, T5, T6, T7, A5, A7,
A11, A12, D3 and B6; milestone 0.0.5 closed (D2, #39, #42, #46, A7b; see
`docs/ROADMAP.md`). tauten's own proof gate: 58 claims (3 of them
`proved-under` named filesystem assumptions), 103 calibrated mutants; the
fact-extracting scanners are calibrated by `cargo-mutants` in the CI gate
(0 surviving); the gate runs as the checkout's owner, not root. Writfold has
merged its adoption (156 of 156 claims proved).

D2 measured on tauten (2026-11-20; full gate 3577 s on 6d5012d): an edit to
Rust code outside the translation ran `--level ship` in 64 s with 0 mutants
(58 claims reused); renaming a local in the kernel's `compiler::passes`
re-calibrated exactly that claim (1 mutant, killed) in 89 s. The owner
released 0.0.5 without a corresponding Writfold measurement. Writfold now
has [a record with named inputs](https://github.com/writfold-dev/writfold/blob/010420beb1174a610754a555429fa1da8adc143b/proofs/claims.json);
its [first ship run](https://github.com/writfold-dev/writfold/blob/010420beb1174a610754a555429fa1da8adc143b/docs/rfcs/2026-11-22-release-speed.md#L96-L105)
changed the gate configuration and recalibrated every claim. That is not
the one-function-edit measurement.

Published 2026-11-21 by `release.yml` from tag `v0.0.5` on 0fb7651. The first
tag (c167c36) failed `cargo publish` verification before uploading anything:
`templates/new` was left out of the `cargo-tauten` package because its
subdirectories held `Cargo.toml` files. 0fb7651 renames them to
`Cargo.toml.in`, and the CI gate now packages every published crate from its
tarball in a fresh target directory.

## Milestones (see PLAN.md §6)

| # | Item | State | Evidence |
|---|---|---|---|
| M0 | Plan, mapping, agent profile, rule table (45 rules, ~200 banned API paths) | **done** | `docs/`, `crates/tauten-check/agents.md`, `crates/tauten-check/rules.toml`, generated `docs/RULES.md` (drift-checked) |
| M0 | Fixtures ported from Sovel examples | **exercised** | `fixtures/cases`: 50 reject + 8 accept crates (plus workspace fixtures `layers`, `rej-overflow`, `generated`, `inherit`, `extract`, `proofs-subsume`, `bans`, `own-gate`), exact expected IDs, one tier per crate (`tests/fixtures.rs`) |
| M0b | Writfold dry run | **exercised** | `docs/dry-runs/writfold-2026-11-18.md`. It found 4 defects in tauten, now fixed. |
| M1 | `cargo tauten check` (human/JSON), `explain` (+`--markdown`), `profile`, `--assume-tier` | **exercised** | fixtures, self-check, writfold |
| M1 | Ratchet: `cargo tauten baseline`, `--baseline`, stale-baseline rule TAU-R001, increases refused | **exercised** | unit tests; `tests/ratchet.rs`; writfold clone (707 accepted → 1 new `unwrap` = 1 error → stale slot = R001 → increase refused) |
| M1 | `init` (proposes tiers; `--write` adds them and `AGENTS.tauten.md`) | **exercised** | `crates/cargo-tauten/tests/init.rs` (explicit, dotted and inline metadata, checked with `cargo metadata`; idempotent; refusal before writing; #54) and `tests/targets.rs` (declared `[lib]`/`[[bin]]` paths; #55), 2026-11-21 |
| M2 | `tauten`: `Authority`, `Clock`/`SystemClock`/`ManualClock`, `Env`, `dir` (feature `fs`, cap-std) | **exercised** | doc tests; `crates/tauten/tests/ui/forged_authority.rs`; fixture `rej-authority-alias` |
| M2 | `tauten-macros`: `#[newtype]`, `#[refined]`, `#[requires]`, `#[ensures]` with `old()` | **exercised** | `crates/tauten/tests/behaviour.rs` (runtime), 6 trybuild compile-fail tests; generated code proved in Lean for listed instances (P3) |
| M2 | `tauten::origin` carriers and `#[effects]`: `Evidence` and `Permit` (compiler-enforced), `Stamped` (runtime mark check, `stamp::verify` proved; `stale_refused`, `fresh_accepted`, `other_subject_refused`, `other_incarnation_refused` and `exhausted_unchanged` proved for one example action), `#[derive(Bindings)]` (tested), `#[effects(..)]` with TAU-F001 (proved comparison of a declared row with the signature; facts read by type name) | **exercised** | `crates/tauten/tests/ui` (permit and evidence compile-fail cases), `crates/tauten/tests/behaviour.rs`, fixture `rej-effects`, claims for `effects.rs` and `stamped.rs` in `proofs/claims.toml`; labels per row in `docs/MAPPING.md`. Limits: a stamp is only as good as the subject's `Marked` impl (producer contract); effect rows are the signature's grant, with no transitive inference, polymorphism or capability boundary |
| P0 | Proof plan probe: Charon/Aeneas on tauten-shaped code | **exercised** (local, 32 CPUs) | `docs/proofs/probe.md`; probe retired in P1 (kept at `2885ee1`) |
| P1 | `tauten-check-kernel` (tier order, severity, lint exceptions); `tauten-check` calls it; 13 Lean theorems over the extraction; axiom + coverage audit; drift check; 9 mutants; `proofs.yml` workflow | **exercised** (local and GitHub CI) | `docs/proofs/README.md`; `proofs.yml` green on main 2026-11-18 (gate 2 min, job 7 min incl. image pull). Every claim is broken by at least one mutant |
| P2 | Baseline ratchet in `tauten-check-kernel` (`apply`, `stale`, `count_errors`, `increases`); `tauten-check` interns keys and calls it; 14 more Lean claims (R-conserve, R-cover, R-stale, R-exact, R-headroom, R-shrink, 2 non-vacuity examples); 8 more mutants; differential test against the old `BTreeMap` ratchet | **exercised** (local and GitHub CI) | `docs/proofs/README.md`; local proof gate passed (27 claims, 17 mutants); interning is trusted and covered by the differential test; `proofs.yml` green on main 2026-11-18 (gate 206 s) |
| P3 | Proofs over what the macros generate, for listed instances: `crates/tauten-proof-instances` (unpublished; 4 `#[refined]` types, a `#[newtype]` control, 4 contract functions incl. `&mut` and `old`); a schematic shape per macro; per instance a shape theorem plus Plyward F01 targets 1, 2, 3, 5 and the contract claims; constructor audit; 60 more Lean claims (87 in all); 10 macro-source mutants | **exercised** (local and GitHub CI) | `docs/proofs/README.md` (P3 section); local proof gate passed (87 claims, 27 mutants). Wording: "proved for listed instances"; the macros themselves are not verified. `proofs.yml` green on main 2026-11-19 (gate 408 s) |
| P4 | Rule-table well-formedness in `tauten-check-kernel` (`table::validate`: unique IDs, unique lint owner, API bans name existing rules, every emitted ID present); `Profile::parse` interns names and calls it; `validate_ok_iff` + non-vacuity examples (2 claims, 89 in all); 5 mutants (32 in all); differential test against the old checks; reject fixture `fixtures/profiles/rej-missing-r001.toml` | **exercised** (local and GitHub CI) | `docs/proofs/README.md` (P4 section); local proof gate passed (89 claims, 32 mutants, 339 s warm). Error order is not a theorem; the differential test compares error texts on 3,000 random tables |
| P5 | Proof tier for users (M3): `proofs/claims.toml`; `cargo tauten proofs` (JSON outcome per claim: proved, drift, build-failed, audit-failed, mutant-survived, tool-missing; records `proofs/claims.json` with a source fingerprint); template `crates/cargo-tauten/templates/proofs` + `cargo tauten init --proofs`; N001/P003 findings in kernel functions with a fresh, total, proved claim reported as subsumed (kernel `subsume::subsumes`, 4 claims, 4 mutants); `proofs/TRUST.md`; badge data `proofs/claims.json` | **exercised** (local and GitHub CI) | Worked example `bench/hosts/ledger` (`apply_spec`, 2 mutants, `proved`, gate 53 s cold); fixture `fixtures/proofs-subsume` with a recorded gate run and `tests/proofs.rs` (fresh/stale/non-total/unclaimed, tool-missing without the toolchain); tauten's own gate via `cargo tauten proofs`: 20 of 20 claims `proved` (93 audited claims, 36 mutants, 409 s cold). CI does not run `cargo tauten proofs` yet; the site's proofs page is rendered from `claims.json` |
| M3 | Proof tier for users (Aeneas/Lean template from writfold) | **exercised** (local and GitHub CI) | see P5; `proofs.yml` green on main 2026-11-19 (93 claims, 36 mutants, gate 928 s) |
| M4 | Benchmark harness: host, 4 dev tasks, runner, analysis, admission gate | **exercised with built-in agents only** | `bench/README.md` (validation table); `scripts/bench-validate` in the gate |
| M4 | Pilot with a real agent (dev split) | **exercised** | `bench/reports/2026-11-18-pilot`: 36 trials, Sonnet 5.5. Ceiling: 0 escaped defects in every arm; enforcement removed unchecked arithmetic (A 6/12, B 5/12, C 0/12 trials). Calibration rounds 1-3 (200 trials, 2 escaped) and the E1 audit: see Known gaps |
| M5 | Repo (public), CI gate, tag-driven release workflow with crates.io trusted publishing (no stored token) | **exercised** | 0.0.1 (stored token) and 0.0.2 (trusted publishing) of all four crates published 2026-11-18 by `release.yml` after the gate passed. `tauten-check-kernel` first published 0.0.2 with a one-off token (2026-11-19), then trusted publishing; 0.0.3, 0.0.4 and 0.0.5 of all five crates by `release.yml` |
| M7 | Website (tauten.dev) | **exercised** (live) | `tauten-dev/tauten-dev.github.io`, generated from a pinned commit with drift checks; benchmark section shows the dev-split pilot |
| M8 | Writfold adoption | **exercised** (merged into writfold main, 2026-11-20) | Developed on branch `tauten-adoption` (2026-11-18/19): tiers, 19 reasoned expects, baseline 712 → 679; proof claims subsumed 130 of 159 kernel N001/P003 findings (baseline 549); four helpers rewritten to be total and re-proved (151 claims, 105-minute gate), giving 142 subsumed and baseline 527. Merged on the owner's word 2026-11-20; writfold reported 156 of 156 claims proved after the merge. Counts are as of those dates |
| — | Plyward review | done | `docs/reviews/plyward-2026-11-18.md`; three defects fixed in `e7fbc8c` |

## Quality

- Gate (`docker compose run --rm gate`):
  - format;
  - build;
  - unit, fixture, ratchet, behaviour and compile-fail tests;
  - self-check (tauten passes its own profile);
  - `docs/RULES.md` drift check;
  - benchmark admission;
  - `cargo deny`.
- Mutation testing (`docker compose run --rm mutants`): first run 14 of 137
  viable mutants missed in `tauten-check`; after the new tests, 0 missed.

## Design decisions made while building (with reasons)

- **The CLI is the rustc wrapper.** One `cargo check` with
  `RUSTC_WORKSPACE_WRAPPER=cargo-tauten`, so each crate gets exactly its own
  tier's flags. `cargo clippy -- flags` applied flags to dependencies too.
- **Lints compile at warn level; the profile assigns severity.** With deny
  levels, rustc fails and dependents are never checked.
- **No rustc `forbid`.** Derive macros (clap, among others) emit
  `#[allow(clippy::...)]`, which rustc rejects under forbid. "No exceptions"
  is a structural check instead (TAU-X004).
- **Separate profile for test targets** (`in_tests`). Calibrated on writfold,
  where most panic and IO findings were legitimate test code.
- **Refined types live in a private generated module**, so even the defining
  module cannot bypass `try_new`.
- **Contracts only on `Result`-returning functions.** A violation is a
  returned error in every build profile; there is no release-mode disabling
  and no panic.
- **Baseline keyed without line numbers, and it may only shrink.**
- **The build directory is keyed by a hash of the profile and tier map**,
  because cargo does not fingerprint what a wrapper adds.

## Known gaps

- Ship-level reuse does not bind files `proofs/mutants.py` imports; after
  changing them, run full (#78). Check-time freshness (`check`) sees an
  edited image pin but not a re-pushed tag: only a ship-level run, whose
  gate reports tool identities, stops on a moved tool (#91).
- The narrowed mention rule (#94) reads a local variable named like a
  namespace of the translation (`helpers.val` where `helpers` is a variable)
  as the namespace and may under-bind it; the audit's `USES` report is the
  control, and only a gate that prints it has one. The import cone (#92)
  rests on the named conditions `LEAN.module-isolation` and
  `EXTRACT.item-local`; a gate that reports no `changed` keeps the
  every-Lean-file binding, as tauten's own gate does.
- The capability rule is discipline, not confinement (see MAPPING.md).
- `Stamped` compares a mark (subject, incarnation, revision) with the
  proved `stamp::verify`; whether a project's `Marked` impl gives distinct
  subjects distinct identities and advances the revision on every change
  (the producer contract) is not checked. The instance claims are for one
  example action.
- Contracts: `ensures` checks only `Ok` results, a violation is detected
  after the effects and does not roll them back, and `old(..)` takes `Copy`
  snapshots only (see MAPPING.md).
- The kernel's arithmetic and indexing rules duplicate what an Aeneas proof
  already establishes (dry-run report). P5 subsumes them only for functions
  with a recorded, current, total proof. Writfold's adoption branch
  subsumes 142 of its 159 extracted-kernel findings this way, after
  rewriting four helpers to be total (`get` instead of indexing; 10 more
  findings disappeared with the indexing). The remaining 7 are in `splice`,
  whose only panic is a length overflow past `usize::MAX`.
- No credit through callers: a helper with a precondition gets no
  subsumption even when every caller is proved total.
- tauten trusts the project's gate output, including its total-shape check;
  it does not re-check the Lean theorems itself.
- Check-time subsumption uses a crate-level fingerprint. Ship-level
  mutant reuse is a separate decision over each claim’s named inputs.
  [#79](https://github.com/tauten-dev/tauten/issues/79) tracks missing
  cross-file dependencies; [#80](https://github.com/tauten-dev/tauten/issues/80)
  tracks unbound mutant definitions. Where coverage is in doubt, use full.
- Since [#39](https://github.com/tauten-dev/tauten/issues/39), the stock gate
  can require exact direct failures (including audited helpers) separately
  from affected claims. That is not measured parity with both adopters’ native gates.
- S002 (placeholder comments) is a heuristic.
- The benchmark hits a ceiling. Three calibration rounds without the
  profile (200 trials, Sonnet 5.5 and Haiku 5.5, 7 tasks on 3 hosts, hidden
  oracles in dev and release builds) had 2 escaped defects. The
  preregistered go/no-go rule (10-26 of 40 on the probe tasks) came out
  no-go (Sonnet 1/40, Haiku 0/40), so the held-out run was not started.
- Finding validity (audit E1, registered before classifying): of 120
  sampled deny-level findings in that agent-written code, two independent
  classifiers confirmed **0** as reachable defects (exact 95% interval
  0-3.0%); 118 refuted with a written bound argument, 2 undetermined. Neither
  escaped defect was on a flagged line. On these hosts the profile's
  findings are predominantly not defects. Untested: whether those bounds
  survive later edits (maintenance chains, not run).
- `#[refined]` wraps only `tauten::refine::Frozen` types (primitives,
  `String`, std containers of those): interior mutability or a user-written
  `Clone` could break a checked predicate (external review, 2026-11-19).
  Predicates are arbitrary closures, not a checked fragment.
- Contracts do not yet support `async fn` or generic newtypes; they have no
  Kani (`cfg(kani)`) lowering yet.
- **No defect-reduction benefit established.** The pilot could not
  separate the arms, the held-out run was stopped by its own go/no-go rule,
  and audited findings were not defects; nothing here supports a claim that
  the profile reduces escaped defects.
