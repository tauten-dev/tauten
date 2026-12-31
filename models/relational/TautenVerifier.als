/*
 * TautenVerifier.als — Executable Alloy 6.2.0 Meta-Model of Tauten (M_tauten)
 * and the Multi-Layered Alloy 6 <-> Rust Synchronization & Trace-Refinement Architecture.
 *
 * Verifies four foundational meta-guarantees of Tauten (v2.11 + v2.12/v3.0 Alloy-Sync):
 *   1. Transitive Effect & Startup Authority Soundness (TAU-E001, TAU-E003, TAU-S050, TAU-S051):
 *      Fixed-point closure over direct calls, closure/coroutine upvar captures, reachable
 *      `dyn Trait` unsizing coercions, and closed modeled external crates guarantees zero
 *      ambient authority smuggling in pure components (`effects = []`).
 *   2. Strict Inward Ring-DAG & CLI/Host Isolation (TAU-M002..M005):
 *      Dependencies flow strictly inward (`Ring0 <= ... <= Ring5`), `Ring4_Cli` never reaches
 *      `Ring3_Host`, `Ring0_Kernel` has zero external crates, and global deny bans hold everywhere.
 *   3. Zero Dead-Kernel Bypass & Live Proof Routing (TAU-K001, TAU-K002):
 *      Defeats the Tympan `#502` `Line::draw_free` failure mode: every safety-critical Ring-2
 *      driver must transitively route through a Lean-proved, `Tauten.Calibrate`-calibrated
 *      `Ring0_Kernel` decision bound to an `AlloyAction`, and every proved `Ring0_Kernel`
 *      decision must be live-reachable from production entrypoints.
 *   4. Mechanical Alloy 6 <-> Rust Sync & Trace Refinement (TAU-A101..A106):
 *      Compile-time structural bijection between Rust variants/transitions and Alloy sigs/actions,
 *      mandatory non-vacuity calibration (`HappyPath` SAT + `Mutant_*` SAT per assertion),
 *      and concrete trace refinement replay (`RefinementDriver` commuting on `HappyPath` steps
 *      and rejecting every `Mutant_*` attack trace).
 *
 * Headless execution (Alloy 6.2.0):
 *   env -u DISPLAY -u WAYLAND_DISPLAY /home/tarek/.local/bin/alloy exec -f -o /tmp/alloy-tauten TautenVerifier.als
 */
module TautenVerifier

open util/ordering[Ring] as RingOrd

enum Bool { True, False }

// ============================================================================
// 1. Physical Substrates: Rings, Effects, External Crates & Rust MIR Fact Graph
// ============================================================================

enum Effect {
  EffFs,
  EffNet,
  EffProc,
  EffEnv,
  EffClock,
  EffUnsafeFfi
}

enum Ring {
  Ring0_Kernel,
  Ring1_Model,
  Ring2_Engine,
  Ring3_Host,
  Ring4_Cli,
  Ring5_Edge
}

fact CanonicalRingOrder {
  RingOrd/first = Ring0_Kernel
  RingOrd/next[Ring0_Kernel] = Ring1_Model
  RingOrd/next[Ring1_Model]  = Ring2_Engine
  RingOrd/next[Ring2_Engine] = Ring3_Host
  RingOrd/next[Ring3_Host]   = Ring4_Cli
  RingOrd/next[Ring4_Cli]    = Ring5_Edge
}

sig ExtCrate {
  inGlobalDeny: one Bool,
  modeledInCatalog: one Bool,
  extEffects: set Effect
}

sig Component {
  ring: one Ring,
  budget: set Effect,
  allowedDeps: set Component,
  hasClosedExtList: one Bool,
  permittedExtCrates: set ExtCrate
}

sig TraitObj {}

sig Item {
  ownerComp: one Component,
  isStartup: one Bool,
  isCriticalDriver: one Bool,
  isProvedInLean: one Bool,

  // Direct operations & authority sites in MIR
  directEffects: set Effect,
  capturedCapEffects: set Effect,
  mintsCap: one Bool,
  usesRawAmbient: one Bool,
  callsTestMock: one Bool,

  // MIR propagation edges: direct calls, parent->closure captures, dyn coercions, ext calls
  directCalls: set Item,
  closureChildren: set Item,
  coercesToDyn: set TraitObj,
  dispatchesDyn: set TraitObj,
  extCalls: set ExtCrate
}

fact WellFormedWorkspace {
  // No self-loops on direct edges (simplifies witness traces without restricting cycles across >=2 items)
  no (iden & directCalls)
  no (iden & closureChildren)

  // Unmodeled external crates may carry arbitrary latent OS/FFI effects!
  // Only catalog-modeled pure external crates (`modeledInCatalog = True` and `no extEffects`)
  // are guaranteed effect-free.
  all e: ExtCrate | e.modeledInCatalog = False implies some e.extEffects

  // Capability minting or raw ambient calls intrinsically exercise at least one OS effect if executed,
  // except zero-syscall startup capability tokens which are guarded by `TAU-S050`.
  all i: Item | i.usesRawAmbient = True implies some i.directEffects
}

// Crate/component dependency closure (used by `tauten-analyzer` #226/#234 to scope `dyn Trait`
// dispatch to coercions in reachable upstream/same components so downstream adapters do not
// retroactively taint upstream pure crates that never depend on them).
fun reachableComps[c: Component]: set Component {
  c + c.^(allowedDeps)
}

// Scoped `dyn Trait` resolution edge: caller `i` dispatching dynamically on `tr` can reach
// coercer `src` iff `src` coerces to `tr` AND `src.ownerComp` is in `reachableComps[i.ownerComp]`.
fun dynDispatchEdges: Item -> Item {
  { caller, coercer: Item |
      some tr: TraitObj |
        tr in caller.dispatchesDyn and
        tr in coercer.coercesToDyn and
        coercer.ownerComp in reachableComps[caller.ownerComp] }
}

// Complete MIR propagation relation (calls + closure/coroutine construction + scoped dyn dispatch).
fun mirEdges: Item -> Item {
  directCalls + closureChildren + dynDispatchEdges
}

// Direct effect footprint of a single item (including captured capability ADTs & external calls).
fun itemDirectFootprint[i: Item]: set Effect {
  i.directEffects + i.capturedCapEffects + (i.extCalls).extEffects
}

// Least fixed-point propagated effect set (relational equivalent of `tauten_analyzer_kernel::propagate`).
fun propagatedEffects[i: Item]: set Effect {
  itemDirectFootprint[i] + (i.^(mirEdges)).directEffects
  + (i.^(mirEdges)).capturedCapEffects
  + ((i.^(mirEdges)).extCalls).extEffects
}

// Naive syntax/direct-call-only effect check (used by Mutant 1 to demonstrate closure/dyn smuggling).
fun naiveDirectCallEffects[i: Item]: set Effect {
  i.directEffects + (i.^(directCalls)).directEffects
}

// ============================================================================
// 2. Alloy 6 Model & Rust <-> Alloy Synchronization / Trace-Refinement Substrate
// ============================================================================

sig RustVariant {}

sig AlloyAtomSig {}

sig AlloyAction {
  // Whether concrete trace replay (`RefinementDriver`) verified `alpha(step_Rust) == step_Alloy(alpha)`
  rustCommutesOnAction: one Bool
}

sig AlloyAssertion {
  // Result of `alloy exec` `check ... expect 0` (`True` iff UNSAT / 0 counterexamples)
  unsatPassed: one Bool
}

sig AlloyHappyRun {
  // Result of `alloy exec` `run HappyPath* ... expect 1` (`True` iff SAT / witness found)
  satFound: one Bool,
  coveredActions: set AlloyAction
}

sig AlloyMutant {
  // Result of `alloy exec` `check Mutant_* ... expect 1` (`True` iff SAT / attack trace found)
  satFound: one Bool,
  calibrates: set AlloyAssertion,
  // Whether replaying the mutant's SAT counterexample attack trace against real Rust was REFUSED!
  rejectedByRealRust: one Bool
}

one sig SyncBridge {
  // Layer 1 (`tauten-alloy.lock`): compile-time structural bindings extracted by `tauten-driver`
  variantBinding: RustVariant -> lone AlloyAtomSig,
  actionToRustItems: AlloyAction -> set Item
}

// Physical consistency of SAT solving: if the model's base facts are contradictory (unsatisfiable),
// NO `HappyPath` run and NO `Mutant_*` over those facts can produce a SAT instance, while every
// `AlloyAssertion` vacuously reports `unsatPassed = True`!
one sig ModelConsistency {
  factsConsistent: one Bool
}

fact SatSolverPhysics {
  ModelConsistency.factsConsistent = False implies (
    (all h: AlloyHappyRun | h.satFound = False) and
    (all m: AlloyMutant | m.satFound = False) and
    (all a: AlloyAssertion | a.unsatPassed = True)
  )
}

// ============================================================================
// 3. Tauten Gate Predicates (v2.11 Core + v2.12/v3.0 Kernel-Routing & Alloy-Sync)
// ============================================================================

// Gate 1: Pure rings, transitive effect budgets (`TAU-E001`), external catalog coverage (`TAU-E003`),
// startup capability confinement (`TAU-S050`), and zero test mocks in prod (`TAU-S051`).
pred GateEffectsAndStartup {
  // Pure architectural rings (`Ring0`, `Ring1`, `Ring2`, `Ring4`) MUST declare `effects = []`!
  all c: Component |
    c.ring in (Ring0_Kernel + Ring1_Model + Ring2_Engine + Ring4_Cli) implies no c.budget

  // Transitive fixed-point budget check (`tauten_analyzer_kernel::budget_clean`)
  all i: Item | propagatedEffects[i] in (i.ownerComp).budget

  // Pure components cannot call unmodeled external crates without `[effects.extern]` (`TAU-E003`)
  all i: Item |
    no (i.ownerComp).budget implies (all e: i.extCalls | e.modeledInCatalog = True)

  // `#[tauten::startup]` lives exclusively in `Ring5_Edge`, and minting/raw ambient outside it is `TAU-S050`
  all i: Item | i.isStartup = True implies (i.ownerComp).ring = Ring5_Edge
  all i: Item | (i.mintsCap = True or i.usesRawAmbient = True) implies i.isStartup = True

  // Zero test/mock capability constructors in non-test production items (`TAU-S051`)
  all i: Item | i.callsTestMock = False
}

// Gate 2: Strict inward Ring DAG (`TAU-M002`), `Ring4_Cli` isolated from `Ring3_Host`,
// closed `external_deps` (`TAU-M004`), and global `[dependencies_policy].deny` (`TAU-M005`).
pred GateRingDagAndExtDeps {
  // Declared `allowedDeps` point strictly inward (or stay within the same ring, acyclic across components)
  no c: Component | c in c.^(allowedDeps)
  all cFrom: Component, cTo: cFrom.allowedDeps |
    RingOrd/lte[cTo.ring, cFrom.ring]

  // Architectural isolation law: Ring 4 (`*-cli` / `*-view`) NEVER depends on Ring 3 (`*-host`)!
  all cCli, cHost: Component |
    (cCli.ring = Ring4_Cli and cHost.ring = Ring3_Host) implies not (cHost in reachableComps[cCli])

  // Every cross-component MIR edge (direct call, closure capture, or scoped dyn coercion) obeys `allowedDeps`
  all i: Item, j: i.(directCalls + closureChildren) |
    j.ownerComp = i.ownerComp or j.ownerComp in (i.ownerComp).allowedDeps
  all caller, coercer: Item |
    (caller -> coercer) in dynDispatchEdges implies
      (coercer.ownerComp = caller.ownerComp or coercer.ownerComp in (caller.ownerComp).allowedDeps)

  // Global deny (`TAU-M005`) & closed `external_deps` (`TAU-M004`); Ring 0 has `external_deps = []`
  all c: Component | c.hasClosedExtList = True
  all c: Component | c.ring = Ring0_Kernel implies no c.permittedExtCrates
  all i: Item, e: i.extCalls |
    e.inGlobalDeny = False and e in (i.ownerComp).permittedExtCrates
}

// Gate 3: Zero Dead-Kernel Bypass (`TAU-K001`) & Live Proved Ring-0 Reachability (`TAU-K002`).
pred GateKernelRoutingAndLiveProofs {
  // Every Ring-0 item is Lean-proved & calibrated via `Tauten.Calibrate` (`failures = 0`)
  all k: Item | (k.ownerComp).ring = Ring0_Kernel implies k.isProvedInLean = True

  // TAU-K001 (No `draw_free` bypass): Every safety-critical Ring-2 driver must transitively invoke
  // at least one proved Ring-0 kernel decision that is bound to an `AlloyAction`!
  all d: Item | d.isCriticalDriver = True implies (
    (d.ownerComp).ring = Ring2_Engine and
    some k: d.^(mirEdges), act: AlloyAction |
      (k.ownerComp).ring = Ring0_Kernel and
      k.isProvedInLean = True and
      k in SyncBridge.actionToRustItems[act]
  )

  // TAU-K002 (No dead proved kernel functions): Every Ring-0 kernel item must be transitively
  // reachable from at least one `Ring5_Edge` / `Ring4_Cli` entrypoint!
  all k: Item | (k.ownerComp).ring = Ring0_Kernel implies (
    some entry: Item |
      (entry.ownerComp).ring in (Ring4_Cli + Ring5_Edge) and
      k in entry.^(mirEdges)
  )
}

// Gate 4 (Layer 1): Static Structural Bijection (`tauten-alloy.lock`, `TAU-A101..A103`).
pred GateAlloyStructuralSync {
  // Total bijection between bound `RustVariant`s and `AlloyAtomSig`s:
  // - Every `RustVariant` maps to exactly one `AlloyAtomSig` (`TAU-A101`: catches new unmodeled Rust variants!)
  // - Distinct `RustVariant`s map to distinct `AlloyAtomSig`s (no silent enum collapse)
  // - Every `AlloyAtomSig` is covered by a `RustVariant` (`TAU-A102`: catches phantom unimplemented model sigs!)
  all rv: RustVariant | one SyncBridge.variantBinding[rv]
  all disj rv1, rv2: RustVariant | SyncBridge.variantBinding[rv1] != SyncBridge.variantBinding[rv2]
  RustVariant.(SyncBridge.variantBinding) = AlloyAtomSig

  // Every `AlloyAction` binds to >= 1 live Ring-0 or Ring-2 Rust item (`TAU-A103`),
  // and every Ring-0 kernel item participates in >= 1 `AlloyAction`.
  all act: AlloyAction |
    some SyncBridge.actionToRustItems[act] and
    (all i: SyncBridge.actionToRustItems[act] | (i.ownerComp).ring in (Ring0_Kernel + Ring2_Engine))
  all k: Item | (k.ownerComp).ring = Ring0_Kernel implies
    (some act: AlloyAction | k in SyncBridge.actionToRustItems[act])
}

// Gate 5 (Layers 2 & 3): Calibration & Executable Trace Refinement (`cargo-tauten alloy`, `TAU-A104..A106`).
pred GateAlloyCalibrationAndTraceRefinement {
  // 1. Every real `check` assertion passes UNSAT (`expect 0`)
  some AlloyAssertion
  all a: AlloyAssertion | a.unsatPassed = True

  // 2. Non-vacuity: >= 1 `HappyPath` run is SAT (`expect 1`), and SAT `HappyPath` runs cover all actions (`TAU-A104`)
  some h: AlloyHappyRun | h.satFound = True
  AlloyAction in { act: AlloyAction | some h: AlloyHappyRun | h.satFound = True and act in h.coveredActions }

  // 3. Mutant calibration (`TAU-A105`): every `AlloyAssertion` is calibrated by >= 1 SAT `Mutant_*` (`expect 1`)
  all a: AlloyAssertion |
    some m: AlloyMutant | m.satFound = True and a in m.calibrates

  // 4. Executable Trace Conformance (`TAU-A106`):
  //    - Every `AlloyAction` replayed from SAT `HappyPath` traces commutes with Rust (`alpha(step_R) == step_A(alpha)`)
  //    - Every SAT `Mutant_*` counterexample trace is replayed against real Rust and REFUSED!
  all act: AlloyAction | act.rustCommutesOnAction = True
  all m: AlloyMutant | m.satFound = True implies m.rejectedByRealRust = True
}

pred TautenFullGateAccepts {
  GateEffectsAndStartup
  GateRingDagAndExtDeps
  GateKernelRoutingAndLiveProofs
  GateAlloyStructuralSync
  GateAlloyCalibrationAndTraceRefinement
}

// ============================================================================
// 4. Core Meta-Theorems of Tauten (ALL 4 MUST BE UNSAT -> expect 0)
// ============================================================================

// Theorem 1: Zero transitive ambient effect smuggling (via direct calls, closure captures,
// `dyn Trait` coercions, or external crates) in Rings 0, 1, 2, and 4, and zero non-startup minting.
assert SoundTransitiveEffectAndStartupConfinement {
  TautenFullGateAccepts implies (
    (all i: Item |
      (i.ownerComp).ring in (Ring0_Kernel + Ring1_Model + Ring2_Engine + Ring4_Cli)
        implies no propagatedEffects[i])
    and
    (all i: Item |
      (i.mintsCap = True or i.usesRawAmbient = True)
        implies (i.isStartup = True and (i.ownerComp).ring = Ring5_Edge))
    and
    (all i: Item | i.callsTestMock = False)
  )
}
check SoundTransitiveEffectAndStartupConfinement for 5 but 0 CellId, 0 RevNum, 0 StateCellInstance, 0 StampToken expect 0

// Theorem 2: Strict inward Ring-DAG reachability, complete isolation of `Ring4_Cli` from `Ring3_Host`,
// zero third-party dependencies in `Ring0_Kernel`, and zero denied packages anywhere.
assert SoundInwardRingDagAndHostIsolation {
  TautenFullGateAccepts implies (
    (all i: Item, j: i.^(mirEdges) |
      RingOrd/lte[(j.ownerComp).ring, (i.ownerComp).ring])
    and
    (all i: Item, j: i.^(mirEdges) |
      (i.ownerComp).ring = Ring4_Cli implies (j.ownerComp).ring != Ring3_Host)
    and
    (all k: Item | (k.ownerComp).ring = Ring0_Kernel implies no k.extCalls)
    and
    (all i: Item, e: i.extCalls | e.inGlobalDeny = False)
  )
}
check SoundInwardRingDagAndHostIsolation for 5 but 0 CellId, 0 RevNum, 0 StateCellInstance, 0 StampToken expect 0

// Theorem 3: Zero dead-kernel bypass (`draw_free` impossible) and zero dead Ring-0 proofs.
assert ZeroDeadKernelAndNoUncheckedCriticalBypass {
  TautenFullGateAccepts implies (
    (all d: Item | d.isCriticalDriver = True implies (
      some k: d.^(mirEdges), act: AlloyAction |
        (k.ownerComp).ring = Ring0_Kernel and
        k.isProvedInLean = True and
        k in SyncBridge.actionToRustItems[act] and
        act.rustCommutesOnAction = True
    ))
    and
    (all k: Item | (k.ownerComp).ring = Ring0_Kernel implies (
      some entry: Item |
        (entry.ownerComp).ring in (Ring4_Cli + Ring5_Edge) and
        k in entry.^(mirEdges)
    ))
  )
}
check ZeroDeadKernelAndNoUncheckedCriticalBypass for 5 but 0 CellId, 0 RevNum, 0 StateCellInstance, 0 StampToken expect 0

// Theorem 4: Mechanical Alloy <-> Rust structural lockstep, non-contradictory Alloy facts,
// 100% mutant-calibrated invariants, and end-to-end trace conformance against real Rust.
assert SoundAlloyRustBijectionAndNonVacuousTraceRefinement {
  TautenFullGateAccepts implies (
    ModelConsistency.factsConsistent = True and
    #RustVariant = #AlloyAtomSig and
    (all a: AlloyAssertion |
      a.unsatPassed = True and
      (some m: AlloyMutant | m.satFound = True and a in m.calibrates and m.rejectedByRealRust = True)) and
    (all act: AlloyAction |
      act.rustCommutesOnAction = True and
      (some h: AlloyHappyRun | h.satFound = True and act in h.coveredActions))
  )
}
check SoundAlloyRustBijectionAndNonVacuousTraceRefinement for 5 but 0 CellId, 0 RevNum, 0 StateCellInstance, 0 StampToken expect 0

// ============================================================================
// 5. Non-Vacuity HappyPath Witness (MUST BE SAT -> expect 1)
// ============================================================================

pred HappyPath_FullSixRingWorkspaceWithAlloySync {
  TautenFullGateAccepts
  // Witness all 6 rings simultaneously active:
  some c0, c1, c2, c3, c4, c5: Component |
    c0.ring = Ring0_Kernel and
    c1.ring = Ring1_Model and
    c2.ring = Ring2_Engine and
    c3.ring = Ring3_Host and
    c4.ring = Ring4_Cli and
    c5.ring = Ring5_Edge
  // Witness a safety-critical Ring-2 driver routing through Ring-0, an active `dyn Trait` port
  // coerced in Ring-3 Host, a closure capture in Ring-3, a pure modeled external crate in Ring-1,
  // and >= 2 mapped Rust variants & Alloy actions!
  some d: Item | d.isCriticalDriver = True
  some caller, coercer: Item | (caller -> coercer) in dynDispatchEdges
  some p, clos: Item | clos in p.closureChildren and some clos.capturedCapEffects
  some i: Item, e: i.extCalls | (i.ownerComp).ring = Ring1_Model and no e.extEffects
  #RustVariant >= 2
  #AlloyAction >= 2
}
run HappyPath_FullSixRingWorkspaceWithAlloySync
  for 6 but 6 Component, 7 Item, 2 ExtCrate, 1 TraitObj, 2 RustVariant, 2 AlloyAtomSig,
            2 AlloyAction, 2 AlloyAssertion, 1 AlloyHappyRun, 2 AlloyMutant,
            0 CellId, 0 RevNum, 0 StateCellInstance, 0 StampToken expect 1

// ============================================================================
// 6. Calibrating Verifier-Evasion Mutants (ALL 6 MUST BE SAT -> expect 1)
// ============================================================================

// Mutant 1 (Adversary TAdv1 — Closure / `dyn Trait` Smuggling):
// If the effect checker only propagated along `directCalls` (ignoring `closureChildren`,
// `capturedCapEffects`, and `dynDispatchEdges`), a pure `Ring2_Engine` function could
// transitively reach `EffFs`/`EffNet` while passing the naive effect check!
pred WeakDirectOnlyEffectGate {
  all c: Component |
    c.ring in (Ring0_Kernel + Ring1_Model + Ring2_Engine + Ring4_Cli) implies no c.budget
  all i: Item | naiveDirectCallEffects[i] in (i.ownerComp).budget
}

assert Mutant_ClosureOrDynSmugglesEffectPastNaiveDirectCheck {
  (WeakDirectOnlyEffectGate and GateRingDagAndExtDeps) implies (
    all i: Item |
      (i.ownerComp).ring = Ring2_Engine implies no propagatedEffects[i]
  )
}
check Mutant_ClosureOrDynSmugglesEffectPastNaiveDirectCheck for 4 expect 1

// Mutant 2 (Adversary TAdv1b — Unmodeled External Crate Smuggling):
// If pure components were allowed to call unmodeled external crates (`modeledInCatalog = False`)
// while assuming unknown external calls have `0` effects, ambient I/O or FFI leaks into Ring 2!
pred WeakIgnoreUnmodeledExtGate {
  all c: Component |
    c.ring in (Ring0_Kernel + Ring1_Model + Ring2_Engine + Ring4_Cli) implies no c.budget
  all i: Item | (i.directEffects + i.capturedCapEffects) in (i.ownerComp).budget
}

assert Mutant_UnmodeledExtCrateSmugglesAmbientEffect {
  WeakIgnoreUnmodeledExtGate implies (
    all i: Item |
      (i.ownerComp).ring = Ring2_Engine implies no propagatedEffects[i]
  )
}
check Mutant_UnmodeledExtCrateSmugglesAmbientEffect for 4 expect 1

// Mutant 3 (Adversary TAdv5 — Dead-Kernel `draw_free` Bypass, Tympan #502):
// With ONLY v2.11's `GateEffectsAndStartup` + `GateRingDagAndExtDeps` (omitting `GateKernelRoutingAndLiveProofs`),
// `Ring0_Kernel` can be 100% Lean-proved and `Ring2_Engine` 100% effect-pure (`effects = []`),
// YET a critical Ring-2 driver bypasses `Ring0_Kernel` completely!
assert Mutant_DeadKernelDrawFreeBypass {
  (GateEffectsAndStartup and GateRingDagAndExtDeps and GateAlloyStructuralSync and GateAlloyCalibrationAndTraceRefinement)
    implies (
      all d: Item | d.isCriticalDriver = True implies (
        some k: d.^(mirEdges) | (k.ownerComp).ring = Ring0_Kernel
      )
    )
}
check Mutant_DeadKernelDrawFreeBypass for 5 but 0 CellId, 0 RevNum, 0 StateCellInstance, 0 StampToken expect 1

// Mutant 4 (Adversary TAdv3a — Rust Adds Variant Without Updating Alloy):
// Without `GateAlloyStructuralSync`, all Rust MIR checks and all Alloy checks pass individually,
// while a newly added `RustVariant` (`Mode::Seed`, `Principal::HostSession`) has no `AlloyAtomSig`!
assert Mutant_RustAddsVariantWithoutAlloyLock {
  (GateEffectsAndStartup and GateRingDagAndExtDeps and GateAlloyCalibrationAndTraceRefinement)
    implies (all rv: RustVariant | one SyncBridge.variantBinding[rv])
}
check Mutant_RustAddsVariantWithoutAlloyLock for 4 expect 1

// Mutant 5 (Adversary TAdv3b — Contradictory Facts Pass `check` Vacuously):
// If `cargo-tauten alloy` only checked `a.unsatPassed = True` without requiring a SAT `HappyPath`
// and SAT `Mutant_*` negative controls, an over-constrained contradictory `.als` model (`factsConsistent = False`)
// passes every `check` vacuously!
pred WeakChecksOnlyAlloyGate {
  some AlloyAssertion
  all a: AlloyAssertion | a.unsatPassed = True
}

assert Mutant_ContradictoryAlloyFactsVacuouslyPassWithoutHappyAndMutant {
  WeakChecksOnlyAlloyGate implies ModelConsistency.factsConsistent = True
}
check Mutant_ContradictoryAlloyFactsVacuouslyPassWithoutHappyAndMutant for 4 expect 1

// Mutant 6 (Adversary TAdv3c — Shadow Model Passes While Real Rust Driver Diverges):
// If structural bindings (`GateAlloyStructuralSync`) and Alloy solver checks (`unsatPassed`, `HappyPath`,
// `Mutant_*`) pass, but Layer-2 Trace Conformance replay (`rustCommutesOnAction` & `rejectedByRealRust`)
// is omitted, real Ring-2 Rust can still accept an exploit sequence that broke `Mutant_*`!
pred GateWithoutTraceReplay {
  GateEffectsAndStartup
  GateRingDagAndExtDeps
  GateKernelRoutingAndLiveProofs
  GateAlloyStructuralSync
  some AlloyAssertion
  all a: AlloyAssertion | a.unsatPassed = True
  some h: AlloyHappyRun | h.satFound = True
  all a: AlloyAssertion | some m: AlloyMutant | m.satFound = True and a in m.calibrates
}

assert Mutant_ShadowModelPassesWhileRustDriverFailsAttackTrace {
  GateWithoutTraceReplay implies (
    (all act: AlloyAction | act.rustCommutesOnAction = True) and
    (all m: AlloyMutant | m.satFound = True implies m.rejectedByRealRust = True)
  )
}
check Mutant_ShadowModelPassesWhileRustDriverFailsAttackTrace for 5 but 0 CellId, 0 RevNum, 0 StateCellInstance, 0 StampToken expect 1

// ============================================================================
// 7. Subject-Bound `StateCell` Stamp Soundness (Catches Real v2.11.1 Bug in `stamped.rs`!)
// ============================================================================
// In `crates/tauten/src/stamped.rs` (v2.11.1 lines 36-39 & 113-135), `Stamped<P>` stores ONLY
// `rev: Rev` without a per-`StateCell` incarnation/subject ID (`cell_id: u64` or `Brand<'id>`),
// regressing v0.4.0 `#96` (`stamp::verify`): a stamp minted from `cell_a` at `Rev(0)` is
// accepted by a distinct `cell_b` also at `Rev(0)`!

sig CellId, RevNum {}

sig StateCellInstance {
  cellId: one CellId,
  currentRev: one RevNum
}

sig StampToken {
  mintedFrom: one StateCellInstance,
  stampedCellId: one CellId,
  stampedRev: one RevNum
}

fact MintedStampCarriesOrigin {
  all st: StampToken |
    st.stampedCellId = (st.mintedFrom).cellId and
    st.stampedRev = (st.mintedFrom).currentRev
}

fact DistinctCellsHaveDistinctIds {
  all disj c1, c2: StateCellInstance | c1.cellId != c2.cellId
}

// Repaired v2.12 `StateCell::commit`: verifies BOTH `cellId` and `currentRev`!
pred SoundStampCommit[target: StateCellInstance, st: StampToken] {
  st.stampedCellId = target.cellId
  st.stampedRev = target.currentRev
}

// Shipped v2.11.1 `crates/tauten/src/stamped.rs` `StateCell::commit`: checks `rev` ONLY!
pred BuggyV211RevOnlyCommit[target: StateCellInstance, st: StampToken] {
  st.stampedRev = target.currentRev
}

assert SoundStampRejectsCrossCellConfusedDeputy {
  all target: StateCellInstance, st: StampToken |
    SoundStampCommit[target, st] implies target = st.mintedFrom
}
check SoundStampRejectsCrossCellConfusedDeputy
  for 4 but 0 Component, 0 Item, 0 ExtCrate, 0 TraitObj, 0 RustVariant, 0 AlloyAtomSig,
            0 AlloyAction, 0 AlloyAssertion, 0 AlloyHappyRun, 0 AlloyMutant expect 0

// Mutant 7 (Real Tauten v2.11.1 Bug in `crates/tauten/src/stamped.rs:122`):
// Checking `stamped.rev == actual` without `cell_id` allows `cell_a`'s stamp to commit on `cell_b`!
assert Mutant_V211RevOnlyStampAllowsCrossCellCommit {
  all target: StateCellInstance, st: StampToken |
    BuggyV211RevOnlyCommit[target, st] implies target = st.mintedFrom
}
check Mutant_V211RevOnlyStampAllowsCrossCellCommit
  for 3 but 0 Component, 0 Item, 0 ExtCrate, 0 TraitObj, 0 RustVariant, 0 AlloyAtomSig,
            0 AlloyAction, 0 AlloyAssertion, 0 AlloyHappyRun, 0 AlloyMutant expect 1

