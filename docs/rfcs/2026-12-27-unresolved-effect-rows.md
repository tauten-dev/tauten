---
rfc: "2026-12-27-unresolved-effect-rows"
title: "An effect row over an unclassified type is never silent, and TAU-A002 is decided by Clippy alone"
status: superseded
implementation: not-started
authors:
  - fable
  - carbon
  - opus
created: 2026-12-27
updated: 2026-12-28
issue: "https://github.com/tauten-dev/tauten/issues/184"
milestone: "0.11.1"
supersedes: []
superseded_by:
  - "2026-12-28-v2-clean-slate-architecture"
blocked_on: []
---

# RFC: An effect row over an unclassified type is never silent, and TAU-A002 is decided by Clippy alone

## Summary

Two rules do not do what `docs/RULES.md` says. `TAU-F001` promises that a parameter type it cannot classify is "reported as unresolved, never clean", and reports nothing when the declared row happens to match what it could classify. `TAU-A002` is documented as decided by Clippy over resolved paths, and a second scan by name blocks correct code.

This RFC makes the kernel return a warning, never silence, for a declared row over an unclassified signature, and removes the second scan. Severity never rises above a warning for an unclassified type, as today. Closures stay outside the rule, and the text says so.

## Motivation

Reproduced on 2026-12-27 with a build of `main` at 30a4d9e, in a `core` crate from `cargo tauten new` with `effects = "required"`:

| Code | Expected from RULES.md | Result |
|---|---|---|
| `#[effects()] pub fn f(_a: &tauten::cap::Authority) {}` | A warning: the type is unresolved | Nothing, also with `--warnings` |
| `#[effects()] pub fn f(g: impl FnOnce()) { g(); }` | Not stated | Nothing |
| A project's own `struct Authority` with `fn acquire()`, called in the same crate | Nothing: it is not tauten's type | Error `TAU-A002` |
| The same with `#[expect(clippy::disallowed_methods, reason = "..")]` | Excused | Two errors: `TAU-A002`, and `TAU-X001` for the unfulfilled expectation |

The first comes from the order of two tests in `effects::verdict`: `agrees` is asked before `resolved`. An unclassified type adds no label, so the derived row is empty and `#[effects()]` agrees with it. A unit test pins the behaviour (`unknown_types_only_warn` in `crates/tauten-check/src/effects.rs`).

The third comes from `scan::authority_mints`, called in `crates/tauten-check/src/structure.rs`. It matches any path that ends in `Authority::acquire`. Clippy's `disallowed_methods` already catches the real one by resolved path, including aliases and function pointers (fixture `rej-authority-alias`).

An issue alone is not enough because the first is a change to proved decision logic.

## Behaviour

```text
warning[TAU-F001]: effects of `leak_root`: cannot classify `&tauten::cap::Authority`; the row `{}` is not checked
```

What an existing project can notice (CHANGELOG):

- a function with `#[effects(..)]` and a parameter type tauten cannot classify now has a warning where it had none. Warnings are counted by rule and listed with `--warnings`; the exit code does not change;
- a type of the project's own named `Authority` is no longer blocked.

## Proof obligations

- **Kernel:** `crates/tauten-check-kernel/src/effects.rs`, same signature:

  ```rust
  pub const fn verdict(declared: Option<Row>, derived: Row, required: bool, resolved: bool) -> Verdict
  ```

  With no declaration: as today. With `Some(d)`: not `resolved` gives `Warning`; otherwise `agrees` gives `Silent`; otherwise `Error` when `required`, else `Warning`.
- **Theorems** (`proofs/Tauten/Effects.lean`):
  - `verdict_spec`: restated for the new order.
  - `f001_silent_iff`: `Silent` exactly when there is no declaration and none is required, or the signature is resolved and the declared row equals the derived one.
  - `f001_error_iff`: unchanged as a statement. An unclassified signature with a declaration is never an error.
  - `unresolved_declared_warns` (new): with a declaration and `resolved = false` the verdict is `Warning`, for every row and for `required` true or false.
- **Mutants:** `unresolved-matching-is-silent` (today's order) must break `verdict_spec`, `f001_silent_iff` and `unresolved_declared_warns`. The existing `unresolved-blocks` must also break the new theorem. The expected sets of the other effects mutants are recomputed.
- **Tested and unproved:** classifying types by name; resolving names by module path.

`TAU-A002` changes no decision logic: a tested scan is removed.

## Design

1. The kernel change above.
2. `scan::authority_mints` and its call are removed. `rej-forged-capability` and `rej-authority-alias` must still be rejected, by Clippy. A new accept fixture has a project type named `Authority`.
3. Text, in `RULES.md`, `MAPPING.md` and the agent profile:
   - a closure or trait object can carry a capability that the row does not show;
   - an unbounded type parameter is plain. In safe Rust a function can do nothing with a `T` that its bounds do not allow. `MAPPING.md` and the doc comment of `verdict` say today that an unbounded generic is unclassified; the code treats it as plain, and the code is right. A parameter with an unknown bound stays unclassified.

The rest of [#184](https://github.com/tauten-dev/tauten/issues/184) (types joined by their last name, time that doubles per level) is a bug fix in the scanner. It needs no RFC and can land first. It should: fewer wrong classifications mean fewer new warnings.

## Compatibility and reversibility

No file format changes. Reverting is one commit. No adopter used `#[effects]` on 2026-12-27: none of Strop, Writfold, Gripsack and Cadence names the `tauten` crate in a manifest.

## Alternatives

- **A verdict of its own, `Undecided`, printed only as a count** (Fable). It keeps such sites out of the warnings. The default output already prints only a count per rule, so the reader gets the same with no new variant.
- **Warn on closures and on every generic parameter.** Rejected. No edit can clear such a warning. A rough count on 2026-12-27 (first lines only) puts it at 355 of 1,072 public functions in Gripsack's `core` crates.
- **Let the compiler compute the row** (`Cap::ROW` with a const assertion). Tried on stable 1.98.0: it works for concrete signatures and, with a hand-written impl, for `&dyn Clock`. In a generic function the assertion has to sit in an inline `const` block, which `cargo check` does not evaluate, and which nothing evaluates if the function is never instantiated. `cargo tauten check` is one `cargo check`, so the gate would not see it.
- **Make an unclassified type an error.** A heuristic never blocks.

## Evidence and tests

The four rows under Motivation as fixtures. The unit test that pins the silence is changed. The scanner mutation gate covers `effects.rs`. Gates: quality, unit, proofs.

## Rollout

0.11.1, in this order: the scanner fix of #184; the kernel change with its proofs; the removal of the scan with the text.

## Unresolved questions

None blocks acceptance.

## Decision log

- 2026-12-27: drafted after a two-round critique of tauten by Fable and Carbon (`gemini-4-carbon`). Carbon found both faults; each was reproduced by a run. Refused, with the evidence above: `Cap::ROW`, and warnings on closures and generics. Carbon withdrew both in round 2.
- 2026-12-27: **accepted** by the owner, as drafted.
