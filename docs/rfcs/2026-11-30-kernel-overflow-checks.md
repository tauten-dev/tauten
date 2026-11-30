---
rfc: "2026-11-30-kernel-overflow-checks"
title: "TAU-H002: kernel crates are compiled with overflow checks in release builds"
status: rejected
implementation: partial
authors:
  - fable
created: 2026-11-30
updated: 2026-11-30
issue: https://github.com/tauten-dev/tauten/issues/88
milestone: "0.4.0"
supersedes: []
superseded_by: []
blocked_on: []
---

# RFC: TAU-H002, kernel crates are compiled with overflow checks in release builds

Covers [#88](https://github.com/tauten-dev/tauten/issues/88) in milestone
0.4.0.

## Summary

A new rule, `TAU-H002`: every kernel-tier crate is compiled with
`overflow-checks` in release builds. It is satisfied by the workspace
setting that `TAU-H001` asks for, or by a package override for that crate:

```toml
[profile.release.package.my-kernel]
overflow-checks = true
```

`TAU-H001` is unchanged. The two facts are reported separately, so that a
project can hold the kernel-scoped one in CI while the workspace-wide one
stays an owner decision recorded in the baseline.

The decision is two new functions in `tauten_check_kernel::manifest`. The
combination the shell computes today for `TAU-H001` (an override set to
`false` undoes the workspace setting) moves into the kernel with them.

## Motivation

Aeneas models integer overflow as failure. A claim with a bound hypothesis
(`… ≤ Usize.max`) says the function succeeds inside the bound and says
nothing outside it. There the model fails, and a release build without
overflow checks wraps and carries on. For a proved kernel crate the
package-level setting makes shipped behaviour match the model, without
changing how any dependency is compiled.

- Gripsack declined the workspace setting for the dependency reason
  ([gripsack#383](https://github.com/gripsack-dev/gripsack/issues/383)).
- Writfold needed a separate owner decision before moving its pin, because
  "that decision changes the shipped binary".
- Strop ships `lto = "fat"` and no `overflow-checks`, while
  [`share_spec` needs `t.val * room.val ≤ Usize.max`](https://github.com/stropdev/strop/blob/a143c297c57aa23a2ea3ec7bd0f7a423b676ee34/proofs/Kernel/Layout.lean#L104-L105)
  over a raw multiplication.

Today tauten reads a package override only as a way to turn the workspace
setting off. A project that sets the narrower option gets no credit and no
check that it stays set.

**Is this a per-scope switch?** [#30](https://github.com/tauten-dev/tauten/issues/30)
dropped "per-scope profile switches": a way for a project to change a
rule's level per scope. This is not one. It is a second fact with its own
fixed rule, required for every kernel crate, with no setting that turns it
off. What justifies the narrower scope is the proof model, which is the
same in every project that proves a kernel.

## Proof obligations

- **Kernel** (`crates/tauten-check-kernel/src/manifest.rs`), beside the
  existing `Fact` and `hardening`:

  ```rust
  /// What the manifests say in a package override for one crate.
  pub enum Override {
      /// No override names the crate.
      Absent,
      /// One override names it and sets the option to `true`.
      On,
      /// One override names it and sets the option to `false`.
      Off,
      /// An override that may name it was not understood.
      Unparsed,
  }

  /// Whether one crate is compiled with the option. `base` is the
  /// effective `[profile.release]` value, before any override.
  pub const fn crate_fact(base: Fact, over: Override) -> Fact;

  /// Whether everything the workspace builds is: `overrides` holds every
  /// package override the manifests contain, for any package.
  pub fn workspace_fact(base: Fact, overrides: &[Override]) -> Fact;
  ```

  `crate_fact`: `Unparsed` if either argument is `Unparsed`; otherwise
  `Yes` for `On`, `No` for `Off`, and `base` for `Absent`.
  `workspace_fact`: `Unparsed` if `base` or any override is `Unparsed`;
  otherwise `No` if any override is `Off`; otherwise `base`. Each feeds the
  existing `hardening(required, fact)`.
- **Theorems** (`proofs/Tauten/Manifest.lean`):
  - `crate_fact_spec`: the full case table. Never fails.
  - `override_on_checks_crate`: for a parsed `base`,
    `crate_fact base On = Yes`. The new credit.
  - `override_off_never_yes`: for a parsed `base`,
    `crate_fact base Off = No`, whatever the workspace sets.
  - `crate_unparsed_never_yes`: if `base` or `over` is `Unparsed`, the
    result is `Unparsed`. With the existing `unparsed_never_clean`, a
    setting tauten could not read is a finding for every kernel crate.
  - `workspace_yes_iff`: `workspace_fact base os = Yes` exactly when
    `base = Yes` and every override is `Absent` or `On`.
  - `workspace_unparsed_iff`: `Unparsed` exactly when `base` or some
    override is.
  - `workspace_yes_implies_crate_yes`: if `workspace_fact base os = Yes`
    and `o` is `Absent` or a member of `os`, then `crate_fact base o = Yes`.
    When `TAU-H001` holds, `TAU-H002` holds for every crate.
  - `kernel_finding_iff`: `hardening required (crate_fact base over)` is a
    finding exactly when `required` and the crate is not shown checked.
- **Mutants** (`proofs/mutants.py`), with the theorems each must break. The
  sets are predictions; the measured sets are recorded in the decision log.
  - `package-override-not-read` (`On` returns `base`): `crate_fact_spec`,
    `override_on_checks_crate`, `kernel_finding_iff`.
  - `off-override-ignored` (`Off` returns `base`): `crate_fact_spec`,
    `override_off_never_yes`, `workspace_yes_implies_crate_yes`.
  - `unparsed-override-is-absent`: `crate_fact_spec`,
    `crate_unparsed_never_yes`.
  - `on-beats-unparsed-base`: `crate_fact_spec`, `crate_unparsed_never_yes`.
  - `workspace-ignores-off-override`: `workspace_yes_iff`,
    `workspace_yes_implies_crate_yes`.
  - `workspace-ignores-unparsed-override`: `workspace_yes_iff`,
    `workspace_unparsed_iff`.
  - The existing `unparsed-is-clean` and `not-required-still-fires` keep
    their sets and must also break `kernel_finding_iff`.
- **Rule table:** `TAU-H002` is a row, so the `Table` and `Rule` theorems
  cover it. Scope `crate`: under `--package` it runs for the selected kernel
  crates (`rule::ran`), while `TAU-H001` (scope `workspace`) is reported not
  run, as in 0.3.0.
- **Tested and unproved:** the reader of `Cargo.toml` and
  `.cargo/config.toml` (`tauten_check::manifest`), which turns tables into
  `Fact` and `Override`. Unit tests per case below, and it is already in the
  scanner mutation gate (`cargo-mutants` over `manifest.rs`).

## Behaviour

Illustrative output:

```console
$ cargo tauten check
error[TAU-H001]: release builds of the workspace do not check integer overflow
error[TAU-H002]: kernel crate `my-kernel` is not compiled with overflow checks in release builds
  = fix: add `overflow-checks = true` under `[profile.release]`, or for this crate alone under `[profile.release.package.my-kernel]`
```

| Manifests | TAU-H001 | TAU-H002 for kernel crate `k` |
|---|---|---|
| `[profile.release] overflow-checks = true` | clean | clean |
| only `[profile.release.package.k] overflow-checks = true` | finding | clean |
| workspace `true`, `[profile.release.package.k]` `false` | finding | finding |
| neither | finding | finding |
| any value that is not a boolean, an unreadable config, or a package key that may name `k` in a form the reader does not resolve | finding | finding |

- Levels: `kernel = "deny"`; the rule does not apply to `core` and `edge`
  crates. A workspace with no kernel crate never sees it.
- `--format json`: an ordinary diagnostic with the crate name.
- `cargo tauten check --package k` runs `TAU-H002` for `k` and lists
  `TAU-H001` as not run.
- `docs/RULES.md` states what the fact covers and what it does not (below).

What an existing project can notice: a workspace that has a kernel crate and
no overflow checks gets one more error per kernel crate, beside the
`TAU-H001` it already has. A project with a baseline records it like any
other finding, or sets the override.

## Design

**Reading the override for one crate.** Cargo's precedence for a workspace
member is: a named `[profile.release.package.<spec>]`, then
`[profile.release]`. `package."*"` and `build-override` do not apply to
workspace members. `.cargo/config.toml` wins over `Cargo.toml` key by key.
The reader returns:

- `On` or `Off` when exactly one spec, the bare crate name, carries a
  boolean (the config's value if both files have it);
- `Unparsed` when a spec could name the crate in another spelling
  (`k@1.2`, `k:1.2`, a package ID URL ending in the name), when two specs
  name it, when the value is not a boolean, or when the config cannot be
  read;
- `Absent` otherwise.

For `workspace_fact` the reader lists every override, including `"*"`: a
dependency compiled without checks is what `TAU-H001` is about.

**What `TAU-H002` covers.** Code of the kernel crate compiled by a release
build of this workspace, including its generic and `#[inline]` functions
when another crate instantiates them: the checks are expected to be fixed
when rustc builds the defining crate's MIR. That is a claim about the
compiler, so step 1 of the rollout tests it on a fixture before anything
else is built.

**What it does not cover** (the rule's `dominion`): dependencies and the
workspace's other crates; a downstream workspace that builds the kernel
crate as a library, whose own profile decides; custom profiles that inherit
from `release`; settings from the environment
(`CARGO_PROFILE_RELEASE_…`) or from a Cargo config outside the workspace.
The last three are the limits `TAU-H001` already states.

**Trust statement** (`proofs/TRUST.md`): a claim with a bound hypothesis
says nothing outside the bound. `TAU-H002` is what makes the shipped
function panic there, as the model fails, instead of wrapping.

## Compatibility and reversibility

Additive: one rule row and two kernel functions. `TAU-H001`'s verdict is
unchanged for every manifest; the differential test below shows it.
Reverting removes the rule; the kernel functions can stay.

## Alternatives

- **A weaker outcome of `TAU-H001`** in place of a second rule. One ID
  cannot be both baselined (the workspace decision) and required (the
  kernel fact), which is the use the issue asks for.
- **Document the override and check nothing** (the issue's no-fit exit).
  It is what a project can do today. The setting then rots silently, which
  is the failure the rule exists to prevent.
- **Require the workspace setting for any project with claims.** Three
  adopters declined or delayed it for a reason unrelated to their proofs.
- **Have `init --write` choose the narrower setting.** See question 2.

## Evidence and tests

- Reader unit tests: each row of the table above, both files, both
  orders, and each `Unparsed` spelling.
- A differential test: for generated manifests, `workspace_fact` over the
  reader's facts equals today's `overflow_checks` result.
- Fixtures: `rej-kernel-overflow` (neither set: both rules), an accept
  fixture with the package override only (`TAU-H001` expected,
  `TAU-H002` absent), and the existing `rej-overflow`.
- The step 1 fixture (below), kept in the gate.
- Quality, unit and the full proofs gate.

## Rollout

All in 0.4.0.

1. **Confirm the premise, no CLI change.** A two-crate fixture: a kernel
   crate with an overflowing function, one of them generic, called from a
   crate without checks, built in release with `lto = "fat"` and the
   package override. The test asserts a panic, not a wrapped value. The
   result is recorded on #88. **No-fit exit:** if the override does not
   trap in that build, stop; document the override in the `TAU-H001`
   explanation as an adopter-side option tauten does not check.
2. Kernel `crate_fact` and `workspace_fact`, theorems and mutants through
   the proofs gate; `TAU-H001` switched to `workspace_fact` under the
   differential test.
3. The reader, `TAU-H002`, fixtures, RULES.md, TRUST.md and the guide's
   "one kernel crate" route.

## Unresolved questions

1. **Owner:** `TAU-H002` at `deny` for kernel crates from its first
   release, or `warn` for one release? Default: `deny`. A kernel crate is
   one a project chose to prove; a project trying tauten on an untiered
   workspace has no kernel crate and sees nothing, and a baseline absorbs
   it like any other finding.
2. **Owner:** should `cargo tauten init --write` offer the narrower
   setting? Default: no. `init` keeps writing the workspace setting, which
   satisfies both rules; the package override is a documented choice for a
   project that has declined the workspace one.
3. **Owner:** when both rules fail for one cause, report both? Default:
   yes. They are separate facts with separate fixes available, and
   suppressing one by the other would be a second decision in the shell.

## Decision log

- 2026-11-30: drafted from #88 and the adoption reviews of Gripsack, Writfold and Strop.
- 2026-11-30: accepted by the owner, who delegated the open questions to the defaults stated below: (1) `deny` for kernel crates from the first release; (2) `init --write` unchanged; (3) both rules are reported.
- 2026-11-30: step 1 run (rustc 1.98.0, two-crate workspace, `k` kernel crate, `app` binary with no overflow checks, `[profile.release.package.k] overflow-checks = true`, u8 values 255 + 255). Results with `lto = "fat"` and with no LTO were the same. Non-generic, `#[inline(never)]` function of `k`: panics. Generic function of `k` instantiated in `app`: wraps (254). Non-generic `#[inline]` function of `k`: wraps (254). Control without the override: all three wrap. With the override on `app` instead, the generic function panics and the `#[inline]` one still wraps. So the override covers only code codegen'd in `k` itself; generic and inlinable code takes the instantiating crate's setting. The premise fails, and a rule that reported `TAU-H002` clean would say a proved kernel function traps when its generic or `#[inline]` functions wrap. Taking the no-fit exit: no `crate_fact`, `workspace_fact` or `TAU-H002`; the `TAU-H001` explanation now documents the override as an adopter-side option, with this limit, that tauten does not check. Re-open if rustc fixes the check in the defining crate, or if the rule could be scoped to non-generic, non-inline functions in a way the compiler (not a source scan) decides.
- 2026-11-30: rejected at step 1 (the RFC's no-fit exit), under the owner's delegation of decisions. A package override cannot make generic or `#[inline]` kernel code trap, so a clean TAU-H002 would claim something unsound. What remains is documentation in the TAU-H001 explanation. Reopen if rustc gains a way to fix overflow checks in the defining crate for generic and inlined code, or if tauten proves kernel functions free of overflow by construction (checked arithmetic everywhere) instead of relying on a profile.
