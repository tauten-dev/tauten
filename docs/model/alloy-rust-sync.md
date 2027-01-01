# Mechanical Alloy 6 $\leftrightarrow$ Rust Synchronization Architecture

> **Not evidence.** This is an earlier, unbuilt design that rests on an earlier model, kept for reference until the model is rebuilt under the [method](../method/world-model-objectives.md). Its calibration design (`TAU-A104`, `TAU-A105`) is superseded: measure a model with the [referee](../../tools/alloy-referee/README.md) instead. Where the text says something is proven necessary by a mutant model, read it as a claim not yet shown; no gate runs those models.

> **Status:** Design blueprint for `v3.0-M3` (draft RFC: [`docs/rfcs/2026-12-31-mechanical-alloy-rust-synchronization.md`](../rfcs/2026-12-31-mechanical-alloy-rust-synchronization.md)).
> **Parent Model:** [`docs/model/the-model.md`](the-model.md) (Axioms `TA5`, `TA7`, `TA8`; Adversaries `TAdv3`, `TAdv5`).

---

## 1. Why Alloy 6 $\neq$ Lean 4 (And Why Extracting Alloy From Rust Is Wrong)

Lean 4 and Alloy 6 solve orthogonal mathematical problems:

- **Lean 4 (`Charon/Aeneas` or `emit-lean`)** proves **closed-world universal data correctness** of a pure Ring-0 Rust function $\llbracket f_{\text{R0}} \rrbracket : I \to \text{Result}\ O$:
  $$\forall x \in I \text{ (unbounded)},\quad P\big(x,\ \llbracket f_{\text{R0}} \rrbracket(x)\big)$$
  Because $f_{\text{R0}}$ is self-contained Rust, extracting $\llbracket f_{\text{R0}} \rrbracket$ from MIR is exact.
- **Alloy 6 (Kodkod SAT + Electrum LTL)** proves **open-world relational and temporal game resistance** over a composite system $\mathcal{W} = (\Sigma_A, I_A, T_{\text{honest}} \cup T_{\text{adv}} \cup T_{\text{OS}}, \Phi_{\text{safe}})$ up to bounded scope $k$:
  $$\forall \pi = (s_0 \xrightarrow{e_1} s_1 \dots \xrightarrow{e_m} s_m) \in \text{Traces}_k(T_{\text{honest}} \cup T_{\text{adv}} \cup T_{\text{OS}}),\quad \pi \models \square \Phi_{\text{safe}}$$

Extracting Alloy from Rust MIR is a category error for two reasons:
1. **The adversary and OS physics do not exist in Rust MIR** (multi-PR key attackers, PID-recycling schedulers, Wayland title spoofers, display presentation lag $\delta_{\text{disp}}$, symlink-planting attackers).
2. **Extracting the specification from the implementation destroys falsifiability:** if Ring-2 Rust drops a security guard (`Line::draw_free`), an auto-extracted Alloy model drops the exact same guard and reports `UNSAT`!

Instead, $\mathcal{A}$ (Alloy 6 model) and $\mathcal{R}$ (Ring-0 + Ring-2 Rust over deterministic port fakes `MemFs` / `MemJournal` / `ScriptedPidfd`) stay mechanically synchronized via **three formal conditions**:

1. **Compile-Time Vocabulary & Action Bijection ($\iota_{\text{sig}}, \iota_{\text{act}}$):** Bound Rust enum variants and Alloy subsigs/enum atoms are in exact 1-to-1 correspondence, every honest Alloy action binds to $\ge 1$ live Ring-0/Ring-2 Rust function, and every safety-critical Ring-2 driver routes through a Lean-proved Ring-0 kernel item.
2. **Two-Law Non-Vacuity Calibration (`TAU-A104`, `TAU-A105`):** Every `check <Inv>` in the base model is `expect 0` (`UNSAT`), $\ge 1$ `run HappyPath*` is `expect 1` (`SAT`) covering 100% of honest actions (`TAU-A104`), **and `TAU-A105` enforces two strict anti-tautology & perturbation laws**:
   - **Automated Non-Tautology Probe (`TAU-A105a`):** `cargo tauten alloy` strips `fact` blocks / operational transition axioms into a temporary probe and requires **100% of `check <Inv>` commands to flip from `UNSAT` to `SAT`** — mechanically catching premise-restating tautologies (`(P && Q) => Q`) and invariants baked into static `sig`/`fun` definitions!
   - **True Single-Line Perturbation Mutants (`models/relational/mutants/*.als`, `TAU-A105b`):** Inline `assert Mutant_*` checks with custom weakened predicates are **forbidden** (an 8-repo adversarial audit proved inline `Mutant_*` predicates routinely stay `SAT` even when the bug is removed while failing to calibrate the real `assert <Inv>`). Instead, every `check <Inv>` must be calibrated by $\ge 1$ single-guard/single-rule perturbation mutant (`models/relational/mutants/*.als` with `//* calibrates: <Inv>`) whose `assert <Inv> { ... }` block is **byte-for-byte identical** to the base model and flips from `UNSAT` to `SAT` (`expect 1`).
3. **Live Bidirectional Trace Refinement ($\alpha, \beta$):**
   - **Forward (`Alloy -> Rust`, primary CI gate):** Every SAT `HappyPath*` trace commutes with real Rust ($\alpha(\delta_R(\sigma_{i-1}, \gamma(e_i))) = s_i$), and every SAT perturbation mutant (`models/relational/mutants/*.als`) attack trace is **refused** or invariant-neutralized by unmutated shipped Rust!
   - **Reverse (`Rust -> Model`, complementary async/IPC E2E oracle):** Recorded JSONL execution/wire logs from multi-process runs satisfy $\beta(\ell) \in \text{Traces}(\mathcal{M})$ (e.g., Strop `BridgeTrace.tla`).

---

## 2. Key Toolchain Discovery: Alloy 6.2.0 Native `receipt.json`

`alloy exec -f -t json -o <dir> <model.als>` (shipped in Alloy `v6.2.0`) natively emits a complete, compiler-resolved JSON schema and multi-step trace bundle in `<dir>/receipt.json`:

- `receipt.json["sigs"]` enumerates **every resolved `sig` and `enum` atom** across all `open` modules, including `"cardinality"`, `"fields"`, `"arity"`, `"type"`, and `"var": true` for Electrum temporal relations.
- `receipt.json["commands"][cmd]` records `"type"` (`"run"` / `"check"`), `"expects"` (`0` / `1`), `"scopes"`, and `"solution"[k]["instances"][0..T]` — exact step-by-step atom and relation valuations across Electrum time steps `0..T`.

To run it on a shared machine, use [`tools/alloy-referee/alloy-capped`](../../tools/alloy-referee/README.md#running-alloy-on-a-shared-machine) in place of `alloy`.

Consequently, Tauten needs **zero custom Java forks and zero full-Alloy grammar parsers**:
- During fast `cargo tauten check` (`< 2 s`, no JVM), Tauten validates `.als` SHA-256 digests against committed `tauten-alloy.lock` and checks structural bijection in Lean-proved `tauten-analyzer-kernel`.
- During `cargo tauten alloy`, Tauten invokes the pinned `alloy-6.2.0.jar` with `-t json` and deserializes `receipt.json` directly via `serde_json`.

---

## 3. The 3-Layer Synchronization Pipeline

```text
┌──────────────────────────────────────────────────────────────────────────────┐
│               TAUTEN ALLOY 6 <-> RUST SYNCHRONIZATION PIPELINE               │
├──────────────────────────────────────────────────────────────────────────────┤
│  Rust Source (`#[tauten::alloy(...)]`)      Alloy 6 (`models/relational/*.als`)
│         │                                                 │                  │
│         ▼ (`tauten-driver` MIR/HIR)                       ▼ (`alloy exec -t json`)
│   `.facts.json` (ADTs, Variants,           `receipt.json` (Resolved `sigs`,  │
│    Items, Critical-Driver Call Graph)       `var` fields, `commands`, traces)│
│         │                                                 │                  │
│         └────────────────────────┬────────────────────────┘                  │
│                                  ▼                                           │
│  [LAYER 1] `cargo tauten check` + `tauten-alloy.lock` (Lean bijection_check) │
│    • TAU-A101: Unmapped Rust variant missing from `.als`                     │
│    • TAU-A102: Phantom Alloy subsig/atom unimplemented in Rust               │
│    • TAU-A103: Unbound Alloy honest action                                   │
│    • TAU-K001 / TAU-K002: Critical Ring-2 bypass / dead proved Ring-0 fn     │
│                                  │                                           │
│                                  ▼                                           │
│  [LAYER 3] `cargo tauten alloy` (Calibration & Solver Gate, Lean verdict)    │
│    • TAU-A104: Every `check` UNSAT (`expect 0`); >=1 `HappyPath*` SAT        │
│                covering 100% of bound honest `AlloyAction`s                  │
│    • TAU-A105: (a) Automated `fact`-stripped Non-Tautology Probe flips       │
│                100% of `check <Inv>` UNSAT -> SAT; (b) zero inline           │
│                `Mutant_*` asserts — every `check <Inv>` calibrated by >=1    │
│                single-line perturbation (`mutants/*.als`, byte-identical     │
│                `assert <Inv>`, `expect 1` SAT)                               │
│                                  │                                           │
│                                  ▼                                           │
│  [LAYER 2] `cargo tauten alloy --traces` (`RefinementDriver`, TAU-A106)      │
│    • HappyPath replay (`-r N` diverse instances): `alpha(rust_i) == alloy_i` │
│    • `mutants/*.als` replay: unmutated Rust REFUSES exploit trace!           │
└──────────────────────────────────────────────────────────────────────────────┘
```

---

### Layer 1: Static Structural Lock (`#[tauten::alloy]`, `tauten-alloy.lock`, `TAU-A101..A103`)

Source bindings use the zero-unstable `#[cfg_attr(not(doc), doc(alias = "tauten::alloy::..."))]` mechanism already shipped in `tauten-macros`, plus declarative `[alloy.bindings]` tables in `tauten.v2.toml` for zero-dependency `no_std` Ring-0 kernels:

```rust
#[tauten::alloy(model = "models/relational/GripsackModel.als", sig = "Mode")]
pub enum DeployMode {
    #[alloy(sig = "LinkMode")]     Link,
    #[alloy(sig = "WholeDirMode")] WholeDir,
    #[alloy(sig = "CopyMode")]     Copy,
    #[alloy(sig = "AbsentMode")]   Absent,
    #[alloy(sig = "SeedMode")]     Seed,
}

#[tauten::alloy(model = "models/relational/GripsackModel.als", action = "StepApplyStrict")]
pub fn plan_strict_switch(/* ... */) -> Result<SwitchPlan, Refusal> { /* ... */ }
```

`cargo tauten alloy --record` writes canonical `(model_sha256, sig_hierarchy, var_fields, actions, commands, calibrations)` into `tauten-alloy.lock`. On every fast `cargo tauten check`:
1. Verifies `.als` SHA-256 matches `tauten-alloy.lock` (refusing stale locks if `.als` changed without re-running `cargo tauten alloy`).
2. Calls Lean-proved `tauten_analyzer_kernel::bijection_check` to emit:
   - **`TAU-A101`** (error, `proved-under-assumptions`): bound Rust variant missing from Alloy sig/enum.
   - **`TAU-A102`** (error, `proved-under-assumptions`): Alloy concrete subsig/atom unmapped in Rust.
   - **`TAU-A103`** (error, `proved-under-assumptions`): declared honest `AlloyAction` has no live Ring-0/Ring-2 Rust binding.

---

### Layer 2: Executable Witness & Adversary Trace Conformance (`tauten::alloy_trace::RefinementDriver`, `TAU-A106`)

Models adopt a lightweight **reified-action convention** (`var takenAction: one Action` inside `one sig World`, or 1-step `(pre, op, post)` for static relational models) so every `receipt.json` step `instances[i]` deterministically names the exact transition and concrete atom arguments with zero Skolem guesswork.

`crates/tauten/src/alloy_trace.rs` (under `#[cfg(any(test, feature = "test-support"))]`) provides:

```rust
pub trait RefinementDriver {
    type World;
    type AbstractState: PartialEq + Eq + core::fmt::Debug;
    type Error: core::fmt::Debug;

    fn init_world(&mut self, step0: &AlloyStepView<'_>) -> Result<Self::World, String>;
    fn execute_step(
        &mut self,
        world: &mut Self::World,
        prev: &AlloyStepView<'_>,
        next: &AlloyStepView<'_>,
    ) -> Result<(), Self::Error>;
    fn project_rust(&self, world: &Self::World, step: &AlloyStepView<'_>) -> Self::AbstractState;
    fn decode_alloy(&self, step: &AlloyStepView<'_>) -> Self::AbstractState;
    fn check_invariant(&self, _state: &Self::AbstractState, _mutant_name: &str) -> bool { false }
}
```

- **`verify_happy_traces(&mut driver, &receipt)`:** Replays every `HappyPath*` witness (including `-r N` symmetry-broken diverse instances), asserting `execute_step == Ok(())` and `project_rust(&world) == decode_alloy(&inst[i])` at every step $i$.
- **`verify_mutant_attacks(&mut driver, &mutant_receipts)`:** Replays every SAT counterexample trace produced by `models/relational/mutants/*.als` against **unmutated shipped Rust**, asserting Rust either returns `Err(_)` (refusing the exploit step) or maintains `check_invariant(project_rust(&world), mutant_name) == true`. Every single-line perturbation mutant becomes an automatic adversarial regression test against real Ring-2 Rust.

---

### Layer 3: Unified Solver & Calibration Gate (`cargo-tauten alloy`, `TAU-A104..A105`)

- **Container Packaging:** Pin `org.alloytools.alloy.dist-6.2.0.jar` (~52 MB, SHA-256 verified) + headless JRE + `minisat` JNI in `ghcr.io/tauten-dev/tauten-lean`.
- **Configuration (`tauten.v2.toml`):**
  ```toml
  [alloy]
  models = ["models/relational/GripsackModel.als"]
  lock_file = "tauten-alloy.lock"
  solver = "sat4j"
  happy_repeats = 4
  conformance_test = "alloy_conformance"
  ```
- **Lean-Proved Verdict (`tauten_analyzer_kernel::alloy_calibration_verdict`):**
  - **`TAU-A104`:** Every `check <Inv>` in the base model has `expects == 0` and `found == 0` (`UNSAT`); $\ge 1$ `run HappyPath*` has `expects == 1` and `found >= 1` (`SAT`); and the union of `HappyPath*` traces covers 100% of declared honest actions.
  - **`TAU-A105` (Two-Law Anti-Tautology & Single-Line Perturbation Gate):**
    1. **Automated Non-Tautology Probe (`TAU-A105a`):** `cargo tauten alloy` strips `fact` blocks / transition axioms from `<Base>.als` into a temp probe and verifies that **every** `check <Inv>` flips from `UNSAT` to `SAT` (`found >= 1`). Premise-restating tautologies (`(P && Q) => Q`) or assertions baked into static `fun` definitions fail immediately.
    2. **True Single-Line Perturbation Mutants (`TAU-A105b`):** Forbids inline `assert Mutant_*` / `check Mutant_*` definitions inside `<Base>.als`. Every `check <Inv>` must be calibrated by $\ge 1$ external perturbation mutant in `models/relational/mutants/*.als` (`//* calibrates: <Inv>`) whose `assert <Inv> { ... }` block is **byte-for-byte identical** to `<Base>.als`, differs from `<Base>.als` by a single dropped/weakened guard or rule, and evaluates to `SAT` (`expects == 1`, `found >= 1`). (Proven necessary by `M10_allow_inline_mutant_and_skip_nontautology_probe.als` and `M11_confounded_multi_guard_perturbation_mutant.als` in `models/relational/mutants/`!)
  - **`TAU-A106`:** Runs `cargo test --test <conformance_test>` with `TAUTEN_ALLOY_RECEIPT=<path>/receipt.json`.
  - **Epistemic Label (`TA8`):** Verdicts from `cargo tauten alloy` are always labelled **`bounded-model`** (and trace conformance **`tested`**), never `proved`.
