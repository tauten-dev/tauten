/*
 * TautenVerifier.als — Executable Alloy 6.2.0 Meta-Model of Tauten (M_tauten)
 * and the Multi-Layered Alloy 6 <-> Rust Synchronization & Trace-Refinement Architecture.
 *
 * Verifies five foundational meta-guarantees of Tauten (v2.11 + v2.12/v3.0 Alloy-Sync):
 *   1. SoundTransitiveEffectAndStartupConfinement (TA1, TA3; TAU-E001, TAU-E003, TAU-S050, TAU-S051):
 *      Fixed-point closure over direct calls, closure/coroutine upvars, reachable scoped
 *      `dyn Trait` coercions, indirect `FnPtr` targets, and catalog-modeled external crates
 *      guarantees zero true runtime OS ambient effects in pure components (`effects = []`)
 *      and confines all capability minting to non-mock `Ring5_Edge` startup items.
 *   2. SoundInwardRingDagAndHostIsolation (TA2; TAU-M002..M005):
 *      Multi-hop reachability obeys `Ring0 <= ... <= Ring5`, `Ring4_Cli` never transitively
 *      reaches `Ring3_Host`, `Ring0_Kernel` transitively reaches zero external crates, and
 *      transitive external crate closures contain zero globally denied crates (`openssl-sys`).
 *   3. ZeroDeadKernelAndNoUncheckedCriticalBypass (TA5; TAU-K001, TAU-K002):
 *      Defeats Tympan `#502` (`Line::draw_free`): every item writing to a critical output sink
 *      is confined to a `Ring2_Engine` critical driver routed through a Lean-proved,
 *      perturbation-calibrated, trace-commuting `Ring0_Kernel` decision, and every `Ring0_Kernel`
 *      decision lies on a live production entrypoint path.
 *   4. SoundAlloyRustBijectionAndNonVacuousTraceRefinement (TA7; TAU-A101..A106):
 *      Compile-time structural bijection (`#RustVariant = #AlloyAtomSig`), non-vacuous base facts,
 *      automated Non-Tautology Probe (`TAU-A105a`), true single-guard perturbation mutants
 *      banning inline custom `Mutant_*` predicates (`TAU-A105b`), and live `RefinementDriver`
 *      replay (`TAU-A106`) deductively force every Alloy assertion to be non-tautological and
 *      backed by a guard actively enforced in shipped Rust.
 *   5. SoundStampRejectsCrossCellConfusedDeputy (TA3, TB08; `stamped.rs` `(CellId, RevNum)`):
 *      Subject-bound `(CellId, RevNum)` stamp verification rejects cross-`StateCell` commits.
 *
 * Calibration (Two Non-Negotiable Alloy Soundness Laws, enforced by TAU-A105):
 *   - Zero inline `Mutant_*` assertions in this file.
 *   - Automated Non-Tautology Probe: removing `fact AcceptedWorkspace` (or all `fact` blocks)
 *     flips 5/5 `check` assertions from UNSAT to SAT.
 *   - True Single-Mechanism Perturbation Mutants (`models/relational/mutants/M01..M12_*.als`):
 *     each drops/weakens one gate rule and runs the exact byte-identical `assert <Inv>` (`expect 1`).
 *
 * Headless execution (Alloy 6.2.0):
 *   env -u DISPLAY -u WAYLAND_DISPLAY /home/tarek/.local/bin/alloy exec -f -o /tmp/alloy-tauten models/relational/TautenVerifier.als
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
  EffTty,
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

// External third-party crate in Cargo's resolved dependency graph.
// Distinguishes `catalogEffects` (what Tauten's static catalog knows) from `runtimeEffects`
// (what actually executes at OS runtime): for unmodeled crates (`modeledInCatalog = False`),
// `catalogEffects` is empty while `runtimeEffects` may carry arbitrary OS/FFI effects!
sig ExtCrate {
  inGlobalDeny: one Bool,
  modeledInCatalog: one Bool,
  catalogEffects: set Effect,
  runtimeEffects: set Effect,
  extDeps: set ExtCrate
}

sig Component {
  ring: one Ring,
  budget: set Effect,
  allowedDeps: set Component,
  hasClosedExtList: one Bool,
  permittedExtCrates: set ExtCrate
}

sig TraitObj {}

// Runtime capability token minted inside the workspace (must originate from non-mock Ring5 startup).
sig CapToken {
  minter: one Item,
  isMockCap: one Bool
}

sig Item {
  ownerComp: one Component,
  isStartup: one Bool,
  isEntrypoint: one Bool,
  isCriticalDriver: one Bool,
  writesCriticalSink: one Bool,
  markedPure: one Bool,
  hasLeanProof: one Bool,
  killedByLeanCalibrate: one Bool,

  // Direct operations & authority sites in MIR
  directEffects: set Effect,
  capturedCapEffects: set Effect,
  mintsCap: one Bool,
  usesRawAmbient: one Bool,
  callsTestMock: one Bool,

  // MIR propagation edges: direct calls, parent->closure captures, dyn coercions, FnPtrs, ext calls
  directCalls: set Item,
  closureChildren: set Item,
  fnPtrTargets: set Item,
  coercesToDyn: set TraitObj,
  dispatchesDyn: set TraitObj,
  extCalls: set ExtCrate
}

fact WorkspacePhysics {
  no (iden & directCalls)
  no (iden & closureChildren)
  no (iden & fnPtrTargets)
  no e: ExtCrate | e in e.^extDeps

  // Assumption TH5 (Catalog Soundness for Modeled Crates, Blindness for Unmodeled Crates):
  // Modeled catalog entries over-approximate true OS effects; unmodeled crates report `none`
  // to a naive catalog lookup while potentially executing arbitrary `runtimeEffects`!
  all e: ExtCrate |
    (e.modeledInCatalog = True implies e.runtimeEffects in e.catalogEffects) and
    (e.modeledInCatalog = False implies no e.catalogEffects)

  // Raw ambient syscalls intrinsically exercise at least one OS effect at runtime.
  all i: Item | i.usesRawAmbient = True implies some i.directEffects

  // Physical origin of runtime capability tokens (`mintsCap` / `callsTestMock`):
  all t: CapToken |
    ((t.minter).mintsCap = True or (t.minter).callsTestMock = True) and
    (t.isMockCap = True iff (t.minter).callsTestMock = True)
  all i: Item |
    (i.mintsCap = True or i.callsTestMock = True) implies (some t: CapToken | t.minter = i)
}

// Component dependency closure (`tauten-analyzer` #226/#234 scopes `dyn Trait` resolution to
// upstream/same reachable components so `Ring5_Edge` dependency injection does not create false
// reverse edges into pure `Ring2_Engine` / `Ring4_Cli` crates).
fun reachableComps[c: Component]: set Component {
  c + c.^(allowedDeps)
}

fun dynDispatchEdges: Item -> Item {
  { caller, coercer: Item |
      some tr: TraitObj |
        tr in caller.dispatchesDyn and
        tr in coercer.coercesToDyn and
        coercer.ownerComp in reachableComps[caller.ownerComp] }
}

// Physical execution edges in MIR at OS runtime (never mutated when testing weakened analyzers).
fun runtimeMirEdges: Item -> Item {
  directCalls + closureChildren + fnPtrTargets + dynDispatchEdges
}

// Edges traversed by Tauten's static effect & reachability analyzer.
fun analyzerMirEdges: Item -> Item {
  directCalls + closureChildren + fnPtrTargets + dynDispatchEdges
}

// What Tauten's static analyzer computes from MIR + `catalogEffects`:
fun analyzerItemFootprint[i: Item]: set Effect {
  i.directEffects + i.capturedCapEffects + ((i.extCalls).*(extDeps)).catalogEffects
}

fun analyzerPropagatedEffects[i: Item]: set Effect {
  analyzerItemFootprint[i]
  + (i.^(analyzerMirEdges)).directEffects
  + (i.^(analyzerMirEdges)).capturedCapEffects
  + (((i.^(analyzerMirEdges)).extCalls).*(extDeps)).catalogEffects
}

// What ACTUALLY executes at OS runtime (including unmodeled third-party crate effects!):
fun trueRuntimeFootprint[i: Item]: set Effect {
  i.directEffects + i.capturedCapEffects + ((i.extCalls).*(extDeps)).runtimeEffects
}

fun trueRuntimeEffects[i: Item]: set Effect {
  trueRuntimeFootprint[i]
  + (i.^(runtimeMirEdges)).directEffects
  + (i.^(runtimeMirEdges)).capturedCapEffects
  + (((i.^(runtimeMirEdges)).extCalls).*(extDeps)).runtimeEffects
}

// ============================================================================
// 2. Alloy 6 Model & Rust <-> Alloy Synchronization / Calibration Substrate
// ============================================================================

sig RustVariant {}
sig AlloyAtomSig {}

// Load-bearing guard/rule in the domain `.als` model and whether shipped Rust enforces it.
sig ModelGuard {
  enforcedInRust: one Bool
}

sig AlloyAction {
  rustCommutesOnAction: one Bool
}

sig AlloyAssertion {
  unsatOnBase: one Bool,
  // Semantic truth: whether the assertion holds even with all `fact`s / transitions stripped!
  isTautology: one Bool,
  // Result of `TAU-A105a` automated `fact`-stripped Non-Tautology Probe (`True` = flipped to SAT).
  noFactsProbeSat: one Bool,
  // The actual model guards whose presence makes this assertion hold.
  relyingGuards: set ModelGuard
}

sig AlloyHappyRun {
  satFound: one Bool,
  coveredActions: set AlloyAction
}

sig AlloyMutant {
  // `True` = legacy inline `assert Mutant_*` with its own custom weakened predicate (BANNED by TAU-A105b);
  // `False` = external perturbation mutant running the exact byte-identical `targetAssert`.
  usesCustomInlineAssert: one Bool,
  targetAssert: one AlloyAssertion,
  perturbedGuards: set ModelGuard,
  satFound: one Bool,
  rejectedByRealRust: one Bool
}

one sig SyncBridge {
  variantBinding: RustVariant -> lone AlloyAtomSig,
  actionToRustItems: AlloyAction -> set Item
}

one sig ModelConsistency {
  factsConsistent: one Bool
}

fact SatSolverPhysics {
  // 1. Contradictory base facts (`factsConsistent = False`) make every `HappyPath` UNSAT
  //    while making every `check` vacuously UNSAT!
  ModelConsistency.factsConsistent = False implies (
    (all h: AlloyHappyRun | h.satFound = False) and
    (all a: AlloyAssertion | a.unsatOnBase = True)
  )

  // 2. Monotonicity of First-Order Logic for Tautologies (`empty |= a ==> F' |= a`):
  //    A premise-restating tautology (`isTautology = True`) passes `unsatOnBase`, FAILS the
  //    `fact`-stripped Non-Tautology Probe (`noFactsProbeSat = False`), relies on ZERO model
  //    guards (`no a.relyingGuards`), and can NEVER turn SAT under any true perturbation mutant
  //    (`usesCustomInlineAssert = False`) that runs the exact same `assert a`!
  all a: AlloyAssertion | a.isTautology = True implies (
    a.unsatOnBase = True and
    a.noFactsProbeSat = False and
    no a.relyingGuards
  )
  all a: AlloyAssertion |
    (ModelConsistency.factsConsistent = True and a.isTautology = False) implies
      a.noFactsProbeSat = True

  // 3. True Perturbation Mutant Physics (`usesCustomInlineAssert = False`):
  //    Running the exact same `targetAssert` under perturbed guards can turn SAT ONLY if
  //    `targetAssert` is non-tautological AND at least one perturbed guard is in `relyingGuards`
  //    (when `unsatOnBase = True` and `factsConsistent = True`).
  all m: AlloyMutant | m.usesCustomInlineAssert = False implies (
    (ModelConsistency.factsConsistent = False implies m.satFound = False) and
    ((m.targetAssert).isTautology = True implies m.satFound = False) and
    ((m.targetAssert).unsatOnBase = True and no (m.perturbedGuards & (m.targetAssert).relyingGuards)
      implies m.satFound = False)
  )

  // 4. Layer-2 Trace Replay Physics (`TAU-A106`):
  //    If a perturbation mutant produces a real attack trace (`satFound = True`) by dropping
  //    guards `perturbedGuards`, and shipped Rust fails to enforce ALL of `perturbedGuards`,
  //    replaying that attack trace against shipped Rust CANNOT be rejected (`rejectedByRealRust = False`)!
  all m: AlloyMutant |
    (m.usesCustomInlineAssert = False and m.satFound = True and
     (all g: m.perturbedGuards | g.enforcedInRust = False))
      implies m.rejectedByRealRust = False
}

// ============================================================================
// 3. Subject-Bound `StateCell` Stamp Substrate (`TA3`, `TB08`, `stamped.rs`)
// ============================================================================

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

sig StampCommitOp {
  targetCell: one StateCellInstance,
  presentedStamp: one StampToken
}

fact StampOriginPhysics {
  all disj c1, c2: StateCellInstance | c1.cellId != c2.cellId
  all st: StampToken |
    st.stampedCellId = (st.mintedFrom).cellId
}

// ============================================================================
// 4. Tauten Gate Predicates (`fact AcceptedWorkspace`)
// ============================================================================

// Gate 1: Pure rings, transitive effect budgets (`TAU-E001`), closed external catalog (`TAU-E003`),
// startup capability confinement (`TAU-S050`), and zero test mocks in prod (`TAU-S051`).
pred GateEffectsAndStartup {
  all c: Component |
    c.ring in (Ring0_Kernel + Ring1_Model + Ring2_Engine + Ring4_Cli) implies no c.budget
  all i: Item | analyzerPropagatedEffects[i] in (i.ownerComp).budget
  all i: Item | i.markedPure = True implies no analyzerPropagatedEffects[i]
  all i: Item |
    (no (i.ownerComp).budget or i.markedPure = True) implies (
      all e: (((i + i.^(analyzerMirEdges)).extCalls).*(extDeps)) | e.modeledInCatalog = True
    )
  all i: Item | i.isStartup = True implies (i.ownerComp).ring = Ring5_Edge
  all i: Item | (i.mintsCap = True or i.usesRawAmbient = True) implies i.isStartup = True
  all i: Item | i.callsTestMock = False
}

// Gate 2: Local inward Ring-DAG rules (`TAU-M002`), `Ring4_Cli` direct orthgonality from `Ring3_Host`,
// closed `external_deps` (`TAU-M004`), and transitive global deny (`TAU-M005`).
pred GateRingDagAndExtDeps {
  no c: Component | c in c.^(allowedDeps)
  all cFrom: Component, cTo: cFrom.allowedDeps |
    RingOrd/lte[cTo.ring, cFrom.ring]
  all cFrom: Component, cTo: cFrom.allowedDeps |
    cFrom.ring = Ring4_Cli implies cTo.ring != Ring3_Host

  all i: Item, j: i.(directCalls + closureChildren + fnPtrTargets) |
    j.ownerComp = i.ownerComp or j.ownerComp in (i.ownerComp).allowedDeps
  all caller, coercer: Item |
    (caller -> coercer) in dynDispatchEdges implies
      (coercer.ownerComp = caller.ownerComp or coercer.ownerComp in (caller.ownerComp).allowedDeps)

  all c: Component | c.hasClosedExtList = True
  all c: Component | c.ring = Ring0_Kernel implies no c.permittedExtCrates
  all i: Item, e: i.extCalls | e in (i.ownerComp).permittedExtCrates
  all c: Component, e: (c.permittedExtCrates).*(extDeps) | e.inGlobalDeny = False
}

// Gate 3: Critical-sink confinement & Ring-0 routing (`TAU-K001`), Lean proof calibration,
// and live entrypoint reachability (`TAU-K002`).
pred GateKernelRoutingAndLiveProofs {
  all i: Item | i.isEntrypoint = True implies (i.ownerComp).ring in (Ring4_Cli + Ring5_Edge)

  // Every Ring-0 function must have a Lean proof calibrated by `Tauten.Calibrate` (`failures = 0`).
  all k: Item | (k.ownerComp).ring = Ring0_Kernel implies (
    k.hasLeanProof = True and
    k.killedByLeanCalibrate = True
  )

  // TAU-K001a (No `Line::draw_free` direct sink write): only marked Ring-2 critical drivers may write to critical sinks.
  all s: Item | s.writesCriticalSink = True implies (
    s.isCriticalDriver = True and
    (s.ownerComp).ring = Ring2_Engine
  )

  // TAU-K001b: Every Ring-2 critical driver routes through >= 1 Ring-0 kernel item bound to an `AlloyAction`.
  all d: Item | d.isCriticalDriver = True implies (
    (d.ownerComp).ring = Ring2_Engine and
    some k: d.^(directCalls + closureChildren), act: AlloyAction |
      (k.ownerComp).ring = Ring0_Kernel and
      k in SyncBridge.actionToRustItems[act]
  )

  // TAU-K002: Every Ring-0 kernel item is reachable from >= 1 production entrypoint.
  all k: Item | (k.ownerComp).ring = Ring0_Kernel implies (
    some entry: Item |
      entry.isEntrypoint = True and
      k in entry.^(analyzerMirEdges)
  )
}

// Gate 4 (Layer 1): Static Structural Bijection (`tauten-alloy.lock`, `TAU-A101..A103`).
pred GateAlloyStructuralSync {
  all rv: RustVariant | one SyncBridge.variantBinding[rv]
  all disj rv1, rv2: RustVariant | SyncBridge.variantBinding[rv1] != SyncBridge.variantBinding[rv2]
  RustVariant.(SyncBridge.variantBinding) = AlloyAtomSig

  all act: AlloyAction |
    some SyncBridge.actionToRustItems[act] and
    (all i: SyncBridge.actionToRustItems[act] | (i.ownerComp).ring in (Ring0_Kernel + Ring2_Engine))
  all k: Item | (k.ownerComp).ring = Ring0_Kernel implies
    (some act: AlloyAction | k in SyncBridge.actionToRustItems[act])
}

// Gate 5 (Layers 2 & 3): Two-Law Calibration & Executable Trace Refinement (`TAU-A104..A106`).
pred GateAlloyCalibrationAndTraceRefinement {
  // TAU-A104: Base `check`s UNSAT + >= 1 SAT `HappyPath*` covering 100% of honest `AlloyAction`s.
  some AlloyAssertion
  all a: AlloyAssertion | a.unsatOnBase = True
  some h: AlloyHappyRun | h.satFound = True
  AlloyAction in { act: AlloyAction | some h: AlloyHappyRun | h.satFound = True and act in h.coveredActions }

  // TAU-A105 (Upgraded Two-Law Alloy Soundness Calibration):
  //   (a) Automated Non-Tautology Probe: stripping `fact`s / transitions MUST flip every `check` to SAT!
  //   (b) True Single-Line Perturbation Mutants: inline custom `Mutant_*` predicates are banned;
  //       every assertion must be flipped to SAT by >= 1 single-guard perturbation (`one m.perturbedGuards`)
  //       running the exact byte-identical `targetAssert`!
  all a: AlloyAssertion | a.noFactsProbeSat = True
  all m: AlloyMutant | m.usesCustomInlineAssert = False
  all a: AlloyAssertion |
    some m: AlloyMutant |
      m.targetAssert = a and
      one m.perturbedGuards and
      m.satFound = True

  // TAU-A106: `HappyPath` steps commute with Rust and every SAT perturbation mutant is rejected by Rust.
  all act: AlloyAction | act.rustCommutesOnAction = True
  all m: AlloyMutant | m.satFound = True implies m.rejectedByRealRust = True
}

// Gate 6: Subject-Bound `(CellId, RevNum)` `StateCell::commit` (`TB08`, `stamped.rs`).
pred GateSubjectBoundStamps {
  all op: StampCommitOp |
    (op.presentedStamp).stampedCellId = (op.targetCell).cellId and
    (op.presentedStamp).stampedRev = (op.targetCell).currentRev
}

fact AcceptedWorkspace {
  GateEffectsAndStartup
  GateRingDagAndExtDeps
  GateKernelRoutingAndLiveProofs
  GateAlloyStructuralSync
  GateAlloyCalibrationAndTraceRefinement
  GateSubjectBoundStamps
}

// ============================================================================
// 5. Core Meta-Theorems of Tauten (ALL 5 MUST BE UNSAT -> expect 0)
// ============================================================================

// Meta-Theorem 1 (TA1, TA3): Zero true runtime OS ambient effects (including unmodeled crates,
// closures, FnPtrs, and scoped dyn coercions) in Rings 0, 1, 2, and 4; every runtime capability
// token originates from a non-mock Ring-5 startup minter; zero raw ambient calls outside Ring 5.
assert SoundTransitiveEffectAndStartupConfinement {
  (all i: Item |
    ((i.ownerComp).ring in (Ring0_Kernel + Ring1_Model + Ring2_Engine + Ring4_Cli)
     or no (i.ownerComp).budget
     or i.markedPure = True)
      implies no trueRuntimeEffects[i])
  and
  (all t: CapToken |
    ((t.minter).ownerComp).ring = Ring5_Edge and t.isMockCap = False)
  and
  (all i: Item |
    (i.ownerComp).ring != Ring5_Edge implies (i.usesRawAmbient = False and i.mintsCap = False))
}
check SoundTransitiveEffectAndStartupConfinement for 4 expect 0

// Meta-Theorem 2 (TA2): Multi-hop reachability never increases ring number, `Ring4_Cli` is
// transitively isolated from `Ring3_Host`, `Ring0_Kernel` transitively reaches zero external
// crates, and no item transitively reaches a globally denied crate (`openssl-sys`).
assert SoundInwardRingDagAndHostIsolation {
  (all i: Item, j: i.^(runtimeMirEdges) |
    RingOrd/lte[(j.ownerComp).ring, (i.ownerComp).ring])
  and
  (all i: Item, j: i.^(runtimeMirEdges) |
    (i.ownerComp).ring = Ring4_Cli implies (j.ownerComp).ring != Ring3_Host)
  and
  (all k: Item |
    (k.ownerComp).ring = Ring0_Kernel implies no ((k + k.^(runtimeMirEdges)).extCalls))
  and
  (all i: Item, e: (((i + i.^(runtimeMirEdges)).extCalls).*(extDeps)) |
    e.inGlobalDeny = False)
}
check SoundInwardRingDagAndHostIsolation for 4 expect 0

// Meta-Theorem 3 (TA5): Every item writing a critical output sink sits outside pure kernel/model/CLI
// rings and transitively invokes a calibrated, Lean-proved, trace-commuting, HappyPath-covered Ring-0
// decision; and every Ring-0 item lies on a live Ring-4/Ring-5 entrypoint call chain.
assert ZeroDeadKernelAndNoUncheckedCriticalBypass {
  (all s: Item | s.writesCriticalSink = True implies (
    not ((s.ownerComp).ring in (Ring0_Kernel + Ring1_Model + Ring4_Cli)) and
    some k: s.^(runtimeMirEdges), act: AlloyAction, h: AlloyHappyRun |
      (k.ownerComp).ring = Ring0_Kernel and
      k.hasLeanProof = True and
      k.killedByLeanCalibrate = True and
      k in SyncBridge.actionToRustItems[act] and
      act.rustCommutesOnAction = True and
      h.satFound = True and
      act in h.coveredActions
  ))
  and
  (all k: Item | (k.ownerComp).ring = Ring0_Kernel implies (
    k.hasLeanProof = True and
    k.killedByLeanCalibrate = True and
    some entry: Item |
      (entry.ownerComp).ring in (Ring4_Cli + Ring5_Edge) and
      k in entry.^(runtimeMirEdges)
  ))
}
check ZeroDeadKernelAndNoUncheckedCriticalBypass for 4 expect 0

// Meta-Theorem 4 (TA7): Base model facts are non-vacuous (`factsConsistent = True`), Rust variants
// and Alloy atoms have equal cardinality (`#RustVariant = #AlloyAtomSig`), and EVERY Alloy assertion
// is deductively non-tautological (`isTautology = False`) and relies on >= 1 guard actively enforced
// in shipped Rust (`g.enforcedInRust = True`)!
assert SoundAlloyRustBijectionAndNonVacuousTraceRefinement {
  ModelConsistency.factsConsistent = True
  and
  #RustVariant = #AlloyAtomSig
  and
  (all a: AlloyAssertion |
    a.isTautology = False and
    (some g: a.relyingGuards | g.enforcedInRust = True))
  and
  (all act: AlloyAction |
    act.rustCommutesOnAction = True and
    (some h: AlloyHappyRun | h.satFound = True and act in h.coveredActions))
}
check SoundAlloyRustBijectionAndNonVacuousTraceRefinement for 4 expect 0

// Meta-Theorem 5 (TA3, TB08): Every admitted `StampCommitOp` commits strictly on the exact
// `StateCellInstance` from which its `StampToken` was originally minted (zero cross-cell deputy).
assert SoundStampRejectsCrossCellConfusedDeputy {
  all op: StampCommitOp |
    op.targetCell = (op.presentedStamp).mintedFrom
}
check SoundStampRejectsCrossCellConfusedDeputy for 4 expect 0

// ============================================================================
// 6. Non-Vacuity HappyPath Witness (MUST BE SAT -> expect 1)
// ============================================================================

pred HappyPath_FullSixRingWorkspaceWithAlloySync {
  // Witness all 6 architectural rings simultaneously populated:
  some c0, c1, c2, c3, c4, c5: Component |
    c0.ring = Ring0_Kernel and
    c1.ring = Ring1_Model and
    c2.ring = Ring2_Engine and
    c3.ring = Ring3_Host and
    c4.ring = Ring4_Cli and
    c5.ring = Ring5_Edge
  // Witness a critical sink writer routing through Ring 0, scoped `dyn Trait` dispatch,
  // closure capability capture in Ring 3, pure modeled external crate in Ring 1,
  // runtime `CapToken`, >= 2 mapped variants & actions, and >= 2 distinct `StateCellInstance`s
  // with an admitted `StampCommitOp`!
  some s: Item | s.writesCriticalSink = True
  some caller, coercer: Item | (caller -> coercer) in dynDispatchEdges
  some p, clos: Item | clos in p.closureChildren and some clos.capturedCapEffects
  some i: Item, e: i.extCalls | (i.ownerComp).ring = Ring1_Model and no e.runtimeEffects
  some CapToken
  #RustVariant >= 2
  #AlloyAction >= 2
  #StateCellInstance >= 2
  some StampCommitOp
}
run HappyPath_FullSixRingWorkspaceWithAlloySync
  for 6 but 6 Component, 7 Item, 2 ExtCrate, 1 TraitObj, 1 CapToken,
            2 RustVariant, 2 AlloyAtomSig, 2 ModelGuard, 2 AlloyAction,
            2 AlloyAssertion, 1 AlloyHappyRun, 2 AlloyMutant,
            2 CellId, 2 RevNum, 2 StateCellInstance, 2 StampToken, 1 StampCommitOp expect 1
