# First-Principles Mathematical Model of Tauten ($\mathcal{M}_{\text{tauten}}$)

> **Not evidence.** This is an earlier model, kept for reference until it is rebuilt under the [method](../method/world-model-objectives.md). No gate runs the Alloy model or its mutants, and the counts below (`13/13`, `5/5`, `7/20`, `20/20`) come from hand-written tables. Where the text says a property is verified, proved or calibrated, read it as a claim not yet shown.

> **Status:** Draft, superseded (`v2.11.1` audited baseline vs. proposed `v2.12 / v3.0` evolution).
> **Executable Meta-Model:** [`models/relational/TautenVerifier.als`](../../models/relational/TautenVerifier.als) + [`models/relational/mutants/`](../../models/relational/mutants/) (Alloy 6.2.0, `5` UNSAT meta-theorems + `1` SAT 6-ring witness, `5/5` SAT `fact`-stripped Non-Tautology Probes, and 13 hand-written single-line perturbation mutants).
> **Completeness Basis:** [`docs/basis/tasks.toml`](../basis/tasks.toml) (`TB01–TB20`: `v2.11.1` passes **7/20**, partial **4/20**, fails **9/20** $\to$ proposed `v2.12 / v3.0` targets **20/20**).
> **Companion Doc:** [`docs/model/alloy-rust-sync.md`](alloy-rust-sync.md) (mechanical Alloy 6 $\leftrightarrow$ Rust synchronization).

---

## 1. Physical Substrates Governed by Tauten ($\mathcal{S}_1..\mathcal{S}_6$)

Before naming CLI subcommands, lint codes, or configuration schemas, Tauten governs **six irreducible physical substrates** across a Rust workspace and its verification toolchain:

| Substrate | Symbol | Physical Reality | Primary Shipped Representation (`v2.11.1`) |
| :--- | :---: | :--- | :--- |
| **MIR/HIR Program & Dependency Hypergraph** | $\mathcal{S}_1$ ($\mathcal{G}_{\text{MIR}}$) | Compiler-resolved nodes $V = V_{\text{item}} \sqcup V_{\text{adt}} \sqcup V_{\text{dyn}}$ post-typecheck/borrowck and directed edges $E = E_{\text{call}} \sqcup E_{\text{capture}} \sqcup E_{\text{dyn}} \sqcup E_{\text{field}} \sqcup E_{\text{serde}} \sqcup E_{\text{drop}} \sqcup E_{\text{await}}$, paired with Cargo's resolved package DAG $\mathcal{D}_{\text{cargo}}$ (normal, `build.rs`, proc-macro). | `crates/tauten-driver/src/extract.rs`, `crates/tauten-facts/src/lib.rs` (`.facts.json` v3) |
| **OS Kernel Ambient Authority & Effect Channels** | $\mathcal{S}_2$ ($\Sigma_{\text{OS}}$) | Physical privilege/effect channels (`fs.read`, `fs.write`, `net`, `clock`, `env`, `process`, `unsafe`, `ffi`; proposed `v2.12` splits `tty` from `process`). Partitioned physically between ambient global namespace calls (`AT_FDCWD`, `/abs`, `SystemTime::now`, `Command::new`, `getrandom`) and held capability descriptors (`OwnedFd`, `ReadStream`, `Pidfd`). | `crates/tauten-analyzer/src/effects.rs`, `crates/tauten/src/{cap,dir_fd}.rs` |
| **Wire & Disk Serialization Boundary** | $\mathcal{S}_3$ ($\mathcal{B}_{\text{serde}}$) | Persistent bytes outliving a single process execution (lockfiles, journals, `--jsonl` streams, IPC protocols) tracked via `TyCtxt` `Serialize`/`Deserialize` predicates and locked transitively by SHA-256 structural fingerprints. | `crates/tauten-analyzer/src/persisted.rs`, `tauten-persisted.lock` |
| **Linear Resource, Async Yield & Generational Lifecycles** | $\mathcal{S}_4$ ($\mathcal{L}_{\text{lin}}$) | Values whose silent drop (`TerminatorKind::Drop` on non-unwind paths), suspension across `.await`, or slot/revision reuse violates physical invariants. | `crates/tauten-analyzer/src/protocol.rs`, `crates/tauten-pool-kernel`, `crates/tauten/src/stamped.rs` |
| **Extracted Ring-0 Functional Semantics & Proof Kernel** | $\mathcal{S}_5$ ($\mathcal{P}_{\text{Lean}}$) | Total/monadic semantics $\llbracket f_{\text{R0}} \rrbracket$ extracted from shipped Rust via Charon/Aeneas (`proofs/Extracted/`) or `emit-lean` (`pure_lean.rs`), checked by Lean 4 under `{propext, Classical.choice, Quot.sound}` and calibrated against AST perturbations via `TautenMachine.Calibrate`. | `proofs/`, `lean/tauten-machine/TautenMachine/Calibrate.lean`, `crates/tauten-driver/src/pure_lean.rs` |
| **Open-World Relational & Temporal Adversary Arena** | $\mathcal{S}_6$ ($\mathcal{W}_{\text{adv}}$) | External actors absent from Rust MIR: multi-PR key attackers, concurrent `$HOME` editors, PID-recycling OS schedulers, Wayland spoofers & `kill -9` locker crashes, display glass lag $\delta_{\text{disp}}$, symlink-planting directory attackers, and claim-erased human decoders. | `models/relational/*.als` (proposed `cargo-tauten alloy` in `v3.0`) |

---

## 2. Concrete Adversaries Against Tauten (`TAdv1..TAdv8`)

Across eight real adopter workspaces (`gripsack`, `tally`, `strop`, `haft`, `collet`, `alder`, `kerf`, `tympan`), Tauten must defeat **eight concrete verifier-evasion failure modes**:

| ID | Adversary / Evasion Vector | Real-World Failure Mode | Status (`v2.11.1` $\to$ `v2.12/v3.0`) |
| :--- | :--- | :--- | :--- |
| **`TAdv1`** | **Transitive & Indirect Authority Smuggling** | Hiding I/O or `unsafe` inside a captured closure upvar, an unsized `Box<dyn Port>` coercion, an indirect `CallKind::FnPtr`, a `build.rs`/proc-macro dep, or an unmodeled third-party crate called from an `effects = []` component. | **Partial** (`captures` + scoped `dyn` shipped; `unmodeled_external_in_pure` info-only and `FnPtr` unpropagated $\to$ closed by `TAU-E003` + `FnPtr` taint in `v2.12-M1`) |
| **`TAdv2`** | **Ratchet Creep, Stale Slack & Boundary Erosion** | Bumping a ratchet ceiling upward, retaining dead `recorded <= limit` slack where regressions hide, sprinkling `#[tauten::startup]` on Ring-3 helpers, or dumping local wire types into `[persisted].exempt_types`. | **Defeated** (Lean-proved `ratchet_check`, shrink-only `--write-ratchet`, `TAU-S050`, `TAU-P002`) |
| **`TAdv3`** | **Vacuous Proofs & Shadow-Model Drift** | Lean theorem ignoring its output, over-constrained Alloy `fact`s passing every `check` vacuously with zero valid worlds, or adding a Rust enum variant / transition while `models/relational/*.als` stays frozen on an older design. | **Partial** (Lean `Tauten.Calibrate` shipped; Alloy bijection/calibration/trace replay absent $\to$ closed by `TAU-A101..A106` in `v3.0-M3`) |
| **`TAdv4`** | **Ring-3 Confused-Deputy & OS TOCTOU Behind Legitimate `cap`s** | Code passes `TAU-E001`/`TAU-S050` yet fails OS physics: leaf-only `O_NOFOLLOW` over symlinked parent dir, signaling recycled PIDs without 3-step `pidfd`+`start_ticks`+`fdinfo`, trusting Wayland `title` instead of `SO_PEERCRED`, unsanitized `git` env, or **real `v2.11.1` bug in `crates/tauten/src/stamped.rs:118-135`** where `StateCell::commit` checks `rev` without `cell_id`! | **Partial** (`ReadDirFd`/`WriteDirFd` shipped; `stamped.rs` bug + `Pidfd`/`UnixSocket`/`FlockDir`/`stage_atomic` gaps $\to$ closed in `v2.12-M1`/`M2`) |
| **`TAdv5`** | **Dead-Kernel & Unrouted-Decision Bypass** | Proving a pure Ring-0 kernel checker in Lean 4 while a pure Ring-2 driver (`effects = []`) emits output directly without calling Ring 0 (e.g., Tympan `#502` `Line::draw_free` emitting unchecked ops past `CheckedScene`). | **Open** (`v2.11.1` blind $\to$ closed by `TAU-K001`/`TAU-K002` in `v2.12-M1`) |
| **`TAdv6`** | **Partial-Projection (`..`) Drift & Authority-Lattice Downgrade** | Adding a position/state-bearing field or enum variant silently swallowed by `..` or `_` wildcard arms during coordinate remapping or dispatch (Strop `POS-1`, Gripsack enum exhaustiveness rule). | **Open** (`v2.11.1` blind $\to$ closed by `TAU-S060` `#[tauten::exhaustive]` in `v2.12-M1`) |
| **`TAdv7`** | **Hot-Path Latency Starvation & SLOC-Wall Code Golfing** | Rigid per-file/total-crate SLOC CI failure walls (`TAU-C003`) incentivize agents to golf variable names, inline helpers, or widen exemptions instead of lowering true cognitive complexity (`TAU-C001`/`TAU-C002`). | **Open** (`TAU-C003` hard error today $\to$ demoted to advisory scale-band default in `v3.0-M4`) |
| **`TAdv8`** | **Toolchain, Pin & Version-Skew Drift** | Running `tauten` runtime `2.y` against older `cargo-tauten` `2.x < 2.y` whose effect catalog misses a new capability minter, or drifting between local `alloy`/`lean`/`charon` binaries and pinned container digests. | **Partial** (Lean/Charon/Aeneas pinned in `tauten-lean`; Alloy 6.2.0 pin added in `v3.0-M3`) |

---

## 3. Named Host Assumptions (`TH1..TH5`)

Every sound guarantee rests on an explicit, auditable Trusted Computing Base (TCB). Assumptions are **never** silent Lean axioms; claims depending on them are labelled `proved-under-assumptions` or `bounded-model`:

- **`TH1` (`rustc` Typed MIR/HIR Fidelity):** Pinned `rustc` (`nightly-2026-09-17`) `TyCtxt` and `mir_drops_elaborated_and_const_checked` faithfully represent reachable calls, closure/coroutine upvars, `PointerCoercion::Unsize` coercions, `ProjectionElem::Index` bounds checks, `Drop` terminators, and coroutine yield-live locals.
- **`TH2` (Linux x86_64 Kernel Syscall Contracts):** Open `O_DIRECTORY | O_CLOEXEC` FDs remain pinned across directory renames; `openat2(RESOLVE_BENEATH)` / `O_NOFOLLOW` reject symlink traversal; `pidfd_open` pins `struct pid` across numeric PID wrap; `/proc/<pid>/stat` `start_ticks` is strictly monotonic per boot; `renameat2` + `fsync(dir_fd)` is atomic across power-loss cuts.
- **`TH3` (Deductive Prover Soundness):** Pinned Charon (`8cae8fd`), Aeneas (`c5eb4a2`), and the Lean 4.35.0 kernel (`addDeclCore`) preserve Ring-0 Rust semantics under `{propext, Classical.choice, Quot.sound}`.
- **`TH4` (Bounded Relational SAT Soundness):** Pinned Alloy 6.2.0 (`Kodkod` + `SAT4J`/`MiniSat`) is sound and complete up to the declared finite atom and temporal step bounds.
- **`TH5` (Modeled External Catalog Completeness):** Every built-in `std`/`rustix`/`nix`/`tokio` rule and `[effects.extern]` declaration over-approximates the true OS syscall footprint of that external symbol.

---

## 4. Minimal Orthogonal Axioms (`TA1..TA8`) & Degenerate-Tool Stress Tests

A tool that purports to enforce Rust architecture is a valid instance of $\mathcal{M}_{\text{tauten}}$ iff it satisfies all eight axioms. Each axiom carries a **degenerate-tool stress test** that a naive linter fails:

1. **`TA1` — Least-Fixed-Point Authority Closure:**
   For every item $u \in V_{\text{item}}$, its inferred effect mask $\widehat{\varepsilon}(u)$ is the least fixed point over $(V, E_{\text{call}} \cup E_{\text{capture}} \cup E_{\text{dyn}}^{\text{scoped}})$:
   $$\widehat{\varepsilon}(u) = \varepsilon_{\text{direct}}(u) \cup \varepsilon_{\text{upvar}}(u) \cup \varepsilon_{\text{ext}}(u) \cup \bigcup_{(u, v) \in E^+} \widehat{\varepsilon}(v) \subseteq \text{Budget}(\text{comp}(u))$$
   In pure components ($\text{Budget} = \emptyset$), every external callee must be explicitly modeled (`TAU-E003`) and every indirect `FnPtr` call must carry zero capability ADTs.
   - *Degenerate-Tool Stress Test:* A direct-call-only MIR pass or AST scanner ignores closure upvars and `dyn Trait` coercions, allowing `fn pure(f: impl Fn()) { f() }` capturing `WriteDir` to pass. Caught by single-line perturbation mutants `M01_direct_calls_only_no_closures_dyn.als` and `M02_allow_unmodeled_ext_in_pure.als` in `models/relational/mutants/`.

2. **`TA2` — Strict Inward Ring Poset & Surface/Adapter Orthogonality:**
   Components form a strict partial order $(\mathcal{C}, \preceq_{\text{ring}})$ where $(u \to v) \implies \text{comp}(v) \in \{\text{comp}(u)\} \cup \text{Allowed}(\text{comp}(u))$ with $\text{ring}(\text{comp}(v)) \le \text{ring}(\text{comp}(u))$, **and** $\text{Ring4}_{\text{CLI/View}} \perp \text{Ring3}_{\text{Host}}$ (only $\text{Ring5}_{\text{Edge}}$ joins them).
   - *Degenerate-Tool Stress Test:* A naive linear layer ordering (`layer(host) = 3 < layer(cli) = 4`) permits `*-cli` / `*-view` to import `*-host` directly. `TA2`'s orthogonality constraint rejects it (`SoundInwardRingDagAndHostIsolation`).

3. **`TA3` — Single-Point Startup Minting & Subject-Bound Attenuated Capabilities:**
   Ambient authority constructors execute exclusively inside $\text{Ring5}_{\text{Edge}}$ items marked `#[tauten::startup]` (`TAU-S050`); production code invokes zero test/mock constructors (`TAU-S051`); and every stateful capability or stamp token binds **both** an unforgeable subject identity (`OwnedFd`, `(pid, start_ticks)`, `CellId`) **and** monotonic state/permissions.
   - *Degenerate-Tool Stress Test:* Tauten `v2.11.1`'s `StateCell::commit` (`crates/tauten/src/stamped.rs:118-135`) checks `stamped.rev == actual` without `cell_id`, permitting cross-cell commits at equal `Rev`. Caught by single-line perturbation mutant `M13_v211_rev_only_stamp_cross_cell_commit.als`.

4. **`TA4` — Zero-Slack Shrink-Only Ratchet Semilattice:**
   For any ratcheted metric with target ceiling $L$ and optional baseline $B \in \text{Option}\ \mathbb{N}$:
   $$\text{Admit}(a, L, B) \iff (B = \text{None} \land a \le L) \lor (B = \text{Some}(b) \land b > L \land a = b)$$
   Any $a > \max(L, b)$ fails (`Regressed`/`ExceededLimit`); any $b \le L$ or $a < b$ fails (`StaleBaseline`), preventing hidden headroom.
   - *Degenerate-Tool Stress Test:* A permissive `a <= b` threshold check lets debt drop $15 \to 10$ on Monday and silently regress $10 \to 15$ on Friday.

5. **`TA5` — Mandatory Kernel Routing & Live Proof Liveness (Zero Verification Theater):**
   Every safety-critical Ring-2 driver/sink $d \in V_{\text{crit}}$ must transitively invoke at least one Lean-proved Ring-0 decision $k \in V_{\text{R0}}$ (`TAU-K001`), **and** every proved Ring-0 decision must be transitively reachable from at least one production $\text{Ring4}/\text{Ring5}$ entrypoint (`TAU-K002`).
   - *Degenerate-Tool Stress Test:* Tympan `#502` (`Line::draw_free`) passes `TAU-E001`, `TAU-M002`, and `cargo tauten proofs` 100% while bypassing `CheckedScene`. Caught by single-line perturbation mutant `M07_draw_free_unconfined_critical_sink.als`.

6. **`TA6` — Transitive Schema Lock & Decidable Boundary Refinement:**
   Every production ADT crossing $\mathcal{B}_{\text{serde}}$ is either transitively covered by a `#[tauten::persisted]` SHA-256 structural lock (`TAU-P001`/`TAU-P002`) or an audited read-only foreign DTO (`exempt_types`), and scalar/length invariants at $\mathcal{B}_{\text{serde}}$ use decidable `#[tauten::refined(expr, serde)]`.
   - *Degenerate-Tool Stress Test:* Root-only locking without transitive field-type traversal misses breaking mutations in nested persisted structs.

7. **`TA7` — Bilateral Model–Code Homomorphism & Dual-Polarity Calibration:**
   Every formal claim (Lean 4 over Ring 0; Alloy 6 / TLC over $\mathcal{W}_{\text{adv}}$) must satisfy:
   1. **Structural Lock:** Bijection $\iota_{\text{sig}}$ between bound Rust variants/actions and model sigs/transitions (`TAU-A101..A103`).
   2. **Two-Law Non-Vacuity & Anti-Tautology Calibration:** Positive reachability (`HappyPath*` SAT / total witness), **automated `fact`-stripped Non-Tautology Probe** (`TAU-A105a`: stripping `fact`s flips 100% of `check <Inv>` from `UNSAT` to `SAT`), **and** 100% true single-mechanism perturbation kill (`Tauten.Calibrate` `0` failures in Lean; $\ge 1$ byte-identical `assert <Inv>` perturbation mutant in `models/relational/mutants/*.als` per Alloy invariant with inline `Mutant_*` asserts banned, `TAU-A105b`).
   3. **Behavioral Refinement ($\alpha$):** Concrete `HappyPath*` traces commute with real Ring-0/Ring-2 Rust (`alpha(step_Rust) == step_Model(alpha)`), and `mutants/*.als` attack traces are refused by unmutated Rust (`TAU-A106`).
   - *Degenerate-Tool Stress Test:* An over-constrained Alloy model (`factsConsistent = False`), a premise-restating tautological `assert` paired with a fake inline `Mutant_*` predicate, a multi-guard confounded mutant, or a frozen shadow model passing `alloy exec` while Ring-2 Rust drops a guard. Caught by `M09_unmapped_rust_variant_drift.als`, `M10_allow_inline_mutant_and_skip_nontautology_probe.als`, `M11_confounded_multi_guard_perturbation_mutant.als`, and `M12_shadow_model_without_rust_trace_rejection.als`.

8. **`TA8` — Honest Epistemic Verdict Stratification:**
   Verdicts form a strict lattice:
   $$\text{Proved} \sqsupset \text{ProvedUnderAssumptions} \sqsupset \text{BoundedModel} \sqsupset \text{CompilerMir} \sqsupset \text{Tested} \sqsupset \text{Heuristic}$$
   No bounded check (Alloy, TLC, Kani, proptest) or unmodeled-FFI MIR check may print `proved` or subsume a deductive proof obligation.
   - *Degenerate-Tool Stress Test:* Reporting `"Verified!"` after Kani `--unwind 4` or Alloy `for 5 but 6 steps` violates `TA8`.

---

## 5. Non-Overlapping Verification Boundary Theorem (Alloy 6 vs. TLA+/TLC vs. Lean 4)

Alloy 6 + Electrum + `RefinementDriver` retires ~80% of historical single-writer / permission-lattice / multi-PR TLA+ models, **but does not retire TLA+/TLC for deep-diameter multi-process OS concurrency, numeric queue/budget protocols, or fairness-based liveness (`WF`/`SF`)**:

- **SAT/Kodkod Complexity (Alloy 6):** Unrolls $k$-step relational traces over $N$ atoms into propositional CNF of size $O(|R| \cdot N^{\text{arity}} \cdot k)$. Unbeatable ($< 2\text{ s}$) for rich relational closures (`^`, `*`, `~`), tree/prefix escapes, and adversary games at $k \le 10$ steps and small bitwidths ($4..5$ bits).
- **Explicit-State BFS (TLA+/TLC):** Native `Nat`/`Seq` arithmetic and state-hash deduplication reach depths $d = 20..60+$ across asymmetric multi-process interleavings and check `WF_vars`/`SF_vars` liveness directly.
- **Deductive Kernel (Lean 4):** True unbounded $\forall x$ quantification over extracted Ring-0 Rust (`no_std`, `0` external deps) and `TautenMachine` crash-restart induction.

| Verification Boundary | Authoritative Owner | Non-Overlapping Responsibility |
| :--- | :--- | :--- |
| **1. Whole-Workspace Purity, Ring DAG, Linear Drops & Structural Ceilings** | **Tauten MIR/HIR (`cargo tauten check`)** | Universal across all crates/modules in $< 3\text{ s}$ (`TAU-E001..E003`, `M001..M005`, `S050..S060`, `P001..P002`, `R006`, `A008`, `A020`, `U003..U004`, `C001..C004`, `K001..K002`). |
| **2. Open-World Relational & Multi-Step Adversary Games + Ring-2 Conformance** | **Alloy 6.2 + `RefinementDriver` (`cargo tauten alloy`)** | Relational closures, trust takeovers, symlink/prefix escapes, provenance spoofing, calibrated by `Mutant_*` and replayed live against Ring-0/Ring-2 Rust (`k <= 10`). |
| **3. Deep-Diameter Multi-Process OS Concurrency, Locks, Queues & Fair Liveness** | **TLA+ / TLC (`models/*.tla`)** | Inherited `flock` across `exec`, concurrent worktree/SQLite/crash interleavings, bounded wire flow-control (`ByteBudget`), `WF`/`SF` liveness. |
| **4. Unbounded Ring-0 Functional, Algebraic & Single-Writer Crash Laws** | **Lean 4 (`Charon/Aeneas` or `emit-lean` + `Tauten.Calibrate`)** | Unbounded $\forall x$ proof over shipped Ring-0 Rust, `TautenMachine` `RSysCrashReachable`, `0` surviving perturbations. |
| **5. Bit-Precise Ring 1–3 Parsers, UTF-8/Chunk Boundaries & `unsafe` FFI** | **Surgical `#[cfg(kani)]` + `libFuzzer`** | Bitvector overflow, UTF-8 boundary slicing, archive/ELF/wire framing, `unsafe` pointer layout invariants. |
| **6. Real Linux Kernel Syscall Parity & Power-Loss Cut Recovery** | **Shared Port Conformance (`MemFs::explore_cuts` == `RealFs`)** | Discharge of `TH2` against a real Linux kernel (`openat2`, `renameat2`, `pidfd_open`, `flock`). |

---

## 6. Executable Meta-Model Index (`models/relational/TautenVerifier.als` + `mutants/*.als`)

[`models/relational/TautenVerifier.als`](../../models/relational/TautenVerifier.als) encodes $\mathcal{M}_{\text{tauten}}$ directly in Alloy 6.2.0 under `TAU-A105` hygiene (zero inline `Mutant_*` predicates; `5/5` assertions flip `UNSAT -> SAT` under both `fact AcceptedWorkspace`-stripped and all-`fact`s-stripped Non-Tautology Probes; 13 byte-identical `assert` single-line perturbation mutants in [`models/relational/mutants/`](../../models/relational/mutants/) evaluate to `SAT`):

| Base Command / Perturbation Mutant | Polarity | Expected | Meta-Guarantee / Adversary Calibrated |
| :--- | :---: | :---: | :--- |
| `check SoundTransitiveEffectAndStartupConfinement` | `UNSAT` | `expect 0` | `TA1`, `TA3`: zero true runtime OS ambient effects in pure components/`#[pure]`; startup minting confined to non-mock Ring 5 |
| `check SoundInwardRingDagAndHostIsolation` | `UNSAT` | `expect 0` | `TA2`: multi-hop inward Ring DAG, `Ring4_Cli ⊥ Ring3_Host`, Ring 0 zero ext deps, transitive global deny |
| `check ZeroDeadKernelAndNoUncheckedCriticalBypass` | `UNSAT` | `expect 0` | `TA5`: every critical-sink writer confined to Ring-2 critical driver routed through calibrated Ring-0 `AlloyAction`; Ring 0 live |
| `check SoundAlloyRustBijectionAndNonVacuousTraceRefinement` | `UNSAT` | `expect 0` | `TA7`: `#RustVariant = #AlloyAtomSig`, consistent base facts, every assertion non-tautological & backed by an active Rust guard |
| `check SoundStampRejectsCrossCellConfusedDeputy` | `UNSAT` | `expect 0` | `TA3`, `TB08`: `(CellId, RevNum)` binding rejects cross-`StateCell` commits |
| `run HappyPath_FullSixRingWorkspaceWithAlloySync` | `SAT` | `expect 1` | Unified 6-ring witness with `dyn Trait`, closure capture, pure ext crate, synced Alloy bridge, and 2-cell `StampCommitOp` |
| `mutants/M01..M04_*.als` | `SAT` | `expect 1` | Calibrate `SoundTransitiveEffectAndStartupConfinement` (`TAU-E001` closures/dyn, `TAU-E003` unmodeled ext, `TAU-S050`, `TAU-S051`) |
| `mutants/M05..M06_*.als` | `SAT` | `expect 1` | Calibrate `SoundInwardRingDagAndHostIsolation` (`Ring4 ⊥ Ring3` orthogonality, transitive `TAU-M005` global deny) |
| `mutants/M07..M08_*.als` | `SAT` | `expect 1` | Calibrate `ZeroDeadKernelAndNoUncheckedCriticalBypass` (Tympan `#502` `Line::draw_free` bypass `TAU-K001a`, dead Ring 0 `TAU-K002`) |
| `mutants/M09..M12_*.als` | `SAT` | `expect 1` | Calibrate `SoundAlloyRustBijectionAndNonVacuousTraceRefinement` (`TAU-A101`, `TAU-A105a/b` tautology+inline+multi-guard mutants, `TAU-A106`) |
| `mutants/M13_v211_rev_only_stamp_cross_cell_commit.als` | `SAT` | `expect 1` | Calibrates `SoundStampRejectsCrossCellConfusedDeputy` (reproduces real `v2.11.1` `crates/tauten/src/stamped.rs:118-135` bug) |

Headless execution:

```console
tools/alloy-referee/alloy-capped exec -f -o target/alloy-tauten models/relational/TautenVerifier.als
for m in models/relational/mutants/M*.als; do tools/alloy-referee/alloy-capped exec -f -o target/alloy-mut "$m"; done
```
