---
name: rust-architecture
description: >-
  Lay out or change the crates of a Rust workspace: pure kernel, ports, adapters, and which evidence
  each part can have. Use when creating a workspace, adding a crate, moving decision logic, writing
  kernel code that must translate to Lean, or configuring tauten.v2.toml.
---

# Rust architecture

Every decision is a pure function over data, and is proved where the kernel is extracted. Every
effect is a small command interpreted over narrow ports. Dependencies point inward. This skill
serves step 5 of [the flow](../project-flow/references/step-5-build.md).

## 1. Lay out the rings

The rings are a convention, not something tauten checks by name: write them as `allowed_deps`
([example](references/ring-layout.toml)).

| Ring | Role | Effects | Rules |
|---|---|---|---|
| 0 `*-kernel` | pure decisions | none | `no_std`, no `unsafe`, no dependencies, floats, panics or indexing; proved in Lean where extracted |
| 1 `*-model`, `*-manifest` | typed data, codecs, lowering | none | private fields, valid by construction; no port parameters; `#[tauten::persisted]` on what goes to disk or wire |
| 2 `*-engine` | drivers, port traits, in-memory fakes | none | never names `std::fs`, `net`, `process`, `env` or a clock; takes only the ports a function needs |
| 3 `*-host` | narrow adapters to the system | a narrow explicit set | holds no decisions; pure value logic goes in a component with no effects |
| 4 `*-cli`, `*-view` | arguments, rendering | none | writes to an injected output; never names `*-host` |
| `main` | wiring | the startup set | mints capabilities once, in `#[tauten::startup]` |

In a pipeline, stage crates depend on the model and the kernel, never on each other; only the
engine wires them. House rules of one project, such as Gripsack's static `musl` target with
`rustls` only, are not part of the convention.

## 2. Configure tauten

1. Run `cargo tauten init --write`, then edit `allowed_deps` to the order you intend.
2. Run `cargo tauten init --agent-guide` and put its output in the project's `AGENTS.md`. It is the
   table of capabilities and rules for the version the project pins. Do not copy one from elsewhere.
3. **Ratchets.** A new project starts with none. An existing one uses the shrink-only ratchet of
   [ADOPTING-2.0.md](https://github.com/tauten-dev/tauten/blob/main/docs/ADOPTING-2.0.md). Nobody
   widens a budget or a ratchet without the owner.
4. Use `#[expect(lint, reason = "...")]`, not `#[allow]`, and never mark a helper
   `#[tauten::startup]` to silence a rule.
5. **Show that the gate is live:** a fixture outside the workspace (`tests/tauten-planted/`) with one
   planted violation per rule you rely on, which the check must report.

## 3. Evidence, by ring

Which tool fits which claim is in
[objectives.md, section 8](../project-flow/references/objectives.md#8-which-tool-for-which-claim).
What each ring can have:

| Ring | Evidence |
|---|---|
| 0 | Lean proof, by extraction or by Collet's route; calibration by generated mutations |
| 1, 2 | property tests and fuzzing of parsers; Kani for a small bit-precise function, where the project uses it |
| 3 | one conformance suite run against both the fake and the real system; fault injection in the fake |
| 4 and the whole | `cargo tauten check`; tests on the binary |
| processes and crashes in any order | an executable world under [the world rules](../objective-check/references/world-rules.md); a model checker for temporal logic (TLA+ or a similar tool) remains an option that nobody here has used |
| real threads | loom, only for lock-free code, several locks with a condition variable, or custom `unsafe` sharing |

Lean rules, the choice of route and the table of Rust that does not translate:
[lean-and-aeneas.md](references/lean-and-aeneas.md). Read it before writing kernel code. Only the
axioms `propext`, `Classical.choice` and `Quot.sound`. Prove the checker, test the table. A proof
about the kernel says nothing about the code that calls it.

## 4. What stays in the repository

- **Survival rule.** An artifact stays if it is a machine-checked proof about shipped code, a test
  of behaviour a user sees, or a counterexample finder that caught a real bug.
- **Internal code** that is replaced is deleted in the same pull request: no shims, no second
  version beside the first.
- **What a user can see** is different: removing it is the owner's decision, through the RFC's
  Removal section ([step 4](../project-flow/references/step-4-rfcs.md)).
- Before a milestone closes, search for names and claims the work made stale.
