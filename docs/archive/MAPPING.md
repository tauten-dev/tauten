# Sovel idea → Rust mechanism

> **Archived.** Describes tauten 0.x, which the 2.0 rewrite replaced; many names in it no longer exist. Kept for the record ([index](README.md)).

This is the enforcement table the website will reproduce unedited. "Status"
says what exists in this repository today; "Strength" says what does the
enforcing. A label is earned by what decides the row, never by the presence
of an API, a lint or a lint count. Checked against the source and the
recorded proofs (`proofs/claims.json`, commit f4c40a4) for release 0.2.1.

**Strength:**

- **C** = compiler-enforced: rustc rejects the code (compile-fail tests in
  `crates/tauten/tests/ui` pin the cases).
- **P** = proved: a Lean theorem over the Charon/Aeneas translation of a
  kernel function, recorded `proved` in `proofs/claims.json`. The facts the
  function is given are read by tested code that is not proved
  (`proofs/TRUST.md`).
- **PA** = proved under named assumptions (`assumes` in
  `proofs/claims.toml`); never shown as plain "proved".
- **PI** = proved for listed instances: a theorem about the code a macro
  generates for the instances in `crates/tauten-proof-instances`, not about
  the macro and not about your own types.
- **L** = lint or tauten check, reported by `cargo tauten check` (escapable
  only by a visible, reasoned `#[expect]`, and not at all where marked "no
  exceptions"). The decision a rule ends in may be proved while the scanner
  that supplies its facts is tested.
- **T** = tested only · **H** = heuristic, never blocks · **V** =
  convention/review only · **-** = not enforced · **Planned** = not built.

## Capability and authority

| Sovel idea | Rust mechanism | Strength | Status | Honest gap |
|---|---|---|---|---|
| No ambient authority (`using`) | Banned fs/env/process/clock/rand/net/stdio APIs in `kernel`/`core` (TAU-A001, generated `disallowed-methods`); authority minted only in `edge` (TAU-A002: `Authority::acquire` and cap-std's ambient constructors are banned by resolved path, so aliases and function pointers are caught). `Authority` and `SystemClock` have private constructors and a `#[derive(Cap)]` field must be a capability. | L; C for the private constructors and the `Cap` field bound | **Exercised** on fixtures (incl. `rej-authority-alias`) and writfold dry run | Not confinement: dependencies, `unsafe`, FFI, build scripts and unlisted crates keep ambient access. Claim "discipline", never "sandbox". The ban list is finite. Test fakes (`ManualClock`, `Env::from_pairs`) can be built anywhere; they reach nothing real. |
| Contextual forwarding | Explicit capability parameters; no globals (TAU-G001) | L | Exercised (globals) | More verbose than Sovel's `using`; no implicit forwarding. |
| Captured authority (a closure holding a capability) | None | - | Not enforced | Closures, trait objects and fields of types from other crates can carry capabilities invisibly in their types; the effect-row check below does not see them. |
| Effect rows (`! {…}`) | `#[effects(clock, fs_read, …)]` declares a row on a function; TAU-F001 compares it with the row the signature grants: capability parameter types (expanded through same-crate structs, enums, aliases and `#[derive(Cap)]` bundles), a `Result` return (`fail`), `async` (`suspend`). The comparison is the proved `effects::verdict`. With `effects = "required"` in `[package.metadata.tauten]` every `pub fn` needs a row and a mismatch is an error; otherwise a mismatch warns. | P for the comparison (`derive`, `missing`, `extra`, `agrees`, `verdict`); T/H for classifying types by name; the attribute itself checks only that its labels are known and adds a doc line | **Exercised** (fixture `rej-effects`, unit tests) | A declared row states what the signature grants, not what the body does. Not read: callees' rows (no transitive inference), effect polymorphism (a generic `F` or an unbounded generic is unresolved), capabilities reached through globals, closures or unclassified types, macro-generated items, files outside `src/`, and non-`pub` functions or trait-impl methods that do not declare a row. A type it cannot classify downgrades a mismatch to a warning even under `required`. Capability labels such as `net` and `Dir` are matched by type name; this is a declaration check, not a capability boundary. |

## Evidence, permits, stamps and bindings

Four separate carriers (`tauten::origin`, `crates/tauten/src/origin.rs`).
They differ in what they hold and what assures them; none of them says
anything about the outside world (a file another process changes is not
covered by a Rust borrow or a revision comparison).

| Sovel idea | Rust mechanism | Strength | Status | Honest gap |
|---|---|---|---|---|
| Provenance / freshness, borrowed: a fact checked against a state, used while the state cannot change | `Evidence<'s, P>` (`#[evidence(subject = T)]`) holds `&'s T`; only the declaring module can mint; no `Clone`/`Copy`. Mutating the subject while the evidence lives does not compile. | C | **Exercised** (compile-fail tests `evidence_stale`, `evidence_clone`, `evidence_forged`, `evidence_mint_outside`; doctest) | The borrow ends at `redeem()`: redeem it in argument position, in the call that acts. The module that declares the fact is trusted to check the predicate it mints on. A subject with interior mutability (`Cell`, `RefCell`, atomics, a shared handle) can change under a shared borrow. Not proved; not a claim about files or other processes. |
| Provenance / freshness, exclusive: check and act as one chain | `Permit<'s, P>` (`#[evidence(.., exclusive)]`) holds `&'s mut T`; the action runs inside `Permit::act`, so nothing else can touch the subject between check and action. | C | **Exercised** (compile-fail tests `permit_clone`, `permit_mint_outside`, `permit_mutate_between`; doctest) | The fact describes the subject before the action; the action may itself invalidate it. Same trust in the declaring module and the same interior-mutability and outside-world limits as `Evidence`. |
| Provenance / freshness, recorded and checked later: a stamp that travels | `Stamped<P>` (`#[evidence(.., stamped)]`, subject `: Marked`) holds the fact and a `Mark` (subject, incarnation, revision); `verify(subject)` returns `Evidence`, or `Refused::{OtherSubject, OtherIncarnation, Stale}` naming the first field that differs. | Kernel: `stamp::verify` (proved for any marks: `current_iff`, `other_subject_refused`, `other_incarnation_refused`, `stale_refused`, `verify_refl`) and `stamp::advance` (`advance_strict`, `advance_none_iff`, `advanced_is_stale`). PI for one example: `bump` on a `Counter` refuses another counter, another incarnation and a stale stamp and leaves the counter unchanged, accepts a fresh stamp, and at the last revision returns an error and changes nothing (`stale_refused`, `fresh_accepted`, `other_subject_refused`, `other_incarnation_refused`, `exhausted_unchanged`, recorded `proved`) | **Exercised** (runtime tests `a_stamped_fact_is_refused_once_the_subject_moved`, `a_stamp_is_refused_by_another_subject_at_the_same_revision`, `a_restored_subject_refuses_a_stamp_with_a_reused_revision`; trybuild `stamped_unmarked`; claims `stamp.rs::verify`, `stamp.rs::advance`, `stamped.rs::bump`) | The label stays runtime-checked: the comparison is proved, but the carrier is only as good as the subject's `Marked` impl, whose producer contract (distinct identities for distinct subjects; a new incarnation for a recreated, restored or diverging-clone subject; a revision that changes with every relevant change and never returns, via `advance`) is documentation, not checked. The instance claims are about the example `Counter`'s mark, not any adopter's. A mark compares values the program holds: nothing about concurrent access from outside the process. |
| Provenance / freshness, recorded values compared: a captured set of values against the current ones | `#[derive(Bindings)]` on a struct of named fields generates `diff` (names the changed fields) and `revalidate` (every field `==`, returning `Evidence<'_, Fresh<T>>` or `Refused::Stale`). | T | **Exercised** (`bindings_compare_every_field`) | A generated comparison over `PartialEq`, as good as that impl (a custom or lossy `PartialEq`, `NaN`, interior state). A field added later is compared automatically. It says the values are equal, not that they come from the same subject. Not proved. Unrelated to the kernel's `binding::fresh`, which decides whether a recorded proof or generated-file result is reused (proved, below). |
| Recorded proof/generated results reused only while their inputs are unchanged | `binding::fresh` over recorded input bytes (`cargo tauten proofs`, `cargo tauten generated`) | P | **Exercised** | Claims about the decision over the recorded bytes; that the shell read every input is tested and the gate scripts and image pin are not bound ([#91](https://github.com/tauten-dev/tauten/issues/91)). |
| Retained dependencies (`from`) | Lifetimes, borrow checker | C | Rust | Sovel's graph-ID brands are not covered. |
| Instance identity (which pool/arena a handle came from) | None | - | Not enforced | A handle from one instance used on another compiles. `Evidence` ties a fact to one borrowed subject for its lifetime only; `Stamped` does not tie it to an instance (#96). Generative brands exist in Rust but cannot leave their scope; priority set by benchmark data. |

## Failure, panics, arithmetic and structure

| Sovel idea | Rust mechanism | Strength | Status | Honest gap |
|---|---|---|---|---|
| Typed failure | `Result` + error enums; `Result<_, ()>` and type-erased errors banned outside edge (TAU-E002); silent drops (TAU-E001) and unexplained discards (TAU-E003) rejected | C + L | Exercised | Banned-type list is finite. E002 (clippy `result_unit_err`) sees only public functions. E001's `map_err_ignore` also fires where the discarded `Err` is not an error (`binary_search`, `fetch_update`, `PoisonError`, `join`); excuse those with a reasoned `#[expect]` (writfold pilot). |
| No panic | unwrap/expect (P001), panic/unreachable (P002), indexing/slicing (P003), panics in `Result` fns (P004), exit/abort (P005) | L. In a kernel function, a proved total claim subsumes P003/N001 findings (P) | Exercised | Syntactic only. Panics inside dependencies and allocation failure are not covered. Subsumption holds only for a function with a recorded, current, total proof; no credit through callers. |
| Checked arithmetic | `arithmetic_side_effects`, `integer_division` (N001); lossy casts (N002); kernel floats (N003) | L | Exercised | A runtime overflow check is still a panic unless `checked_*` is used. |
| Exhaustive matching | rustc exhaustiveness + no wildcard over enums (M001) | C + L | Exercised | Foreign `#[non_exhaustive]` enums need a wildcard (excused with a reason). |
| Nominal newtypes | `#[newtype]` (private field in a generated module, no `Deref`/`From`) | C; PI for the listed control | **Exercised** (runtime + compile-fail tests) | - |
| Refinements | `#[refined(pred)]`: validated constructor only; derives that construct values (`Default`, `Deserialize`, ...) rejected; wraps only `Frozen` types | C. PI for four listed instances (`Percent`, `Port`, `Offset`, `Count`: constructor accepts exactly the predicate) | **Exercised** (runtime + compile-fail tests; claims in `refined.rs`) | Runtime check, no static predicate propagation. Predicates are arbitrary closures, not a checked fragment. `unsafe` transmutes in edge crates can still forge one. The macro itself is not verified; your own refined types have no theorem unless you add a claim. |
| `requires`/`ensures`/`old` | Always-on contract attributes on synchronous `Result`-returning functions. A false `requires` returns `ContractViolation` before the body runs. | Runtime (T). PI for four listed contract functions (`deposit`, `withdraw`, `scale`, `share`); Lean for your own kernel functions is by your own claims | **Exercised** (runtime + compile-fail tests; claims in `contracts.rs`); Kani lowering not built | `ensures` checks only the `Ok` value; an `Err` result gets no postcondition and no unchanged-state assurance. A violated `ensures` is detected after the body ran and does not roll back its effects. `old(..)` takes `Copy` snapshots only, not collections, files or other state. No `async fn`, no generic newtypes. Predicate code is arbitrary: not thereby pure, total or non-panicking. A permission to write does not say which fields or files stayed unchanged. |
| Structured concurrency | `thread::spawn`/`tokio::spawn` banned in kernel/core (C001); await-holding-lock etc. (C002) | L | Exercised (C001) | Async cancellation safety not enforceable. |
| No implicit repair (alloc/clone/refcount) | `Rc`/`RefCell`/`Arc`/`Mutex` banned in kernel (K001) | L (kernel), V elsewhere | Exercised | An agent can still add `.clone()` to quiet the borrow checker. |
| Determinism | `HashMap`/`HashSet` banned in kernel (K001); pinned toolchain; `--locked` | L | Exercised | No bit-for-bit reproducibility claim. |
| Termination | `infinite_loop` outside edge (L001); Lean totality for kernel functions with a `total` claim | L; P per claimed function | Exercised (L001) | No general termination checking. A function has totality only where it has a claim. |
| Protocols as machines | `tauten::machine::Machine`: `step(state, event) -> (state, command)`; a driver carries out the commands | C for the signature (no capability parameter); T for `machine::replay`; P for the extracted `publish_step` invariant (claim, recorded `proved`); the induction lemma `Tauten.Machine.inv_of_step` is a shipped library lemma, not a `claims.toml` claim | **Exercised** (`publish_inv`, `publish_discharged`) | Your protocol's invariant is proved only if you add that claim. The step is pure by signature, not by an effect-row proof. Atomic publish is proved only under the named filesystem assumptions (below). |
| Atomic publish | `tauten::publish` step machine over a filesystem `Profile` | PA: old-or-new, absent-or-new, durable on done, `create_new` never replaces; assumptions `FS.rename-atomic`, `FS.sync-file`, `FS.sync-dir`, `FS.exclusive-create`; each has a necessity theorem | **Exercised** (3 claims `proved` under assumptions) | That a real filesystem behaves like the model is assumed, never proved. |
| No stubs | `todo!`/`unimplemented!`/`dbg!` (S001, no exceptions); placeholder comments (S002, warning) | L | Exercised | S002 is a heuristic. |
| Visible exceptions | `#[allow]` banned in favour of `#[expect(.., reason)]` (X001; file-level `#![allow]` included by a tauten check, since clippy skips inner attributes); no crate-wide opt-outs (X002); loosening `[lints]` reported (X003); no exceptions in kernel or for no-exception rules (X004) | L; the exception decision is P | Exercised | An agent with write access can still add a reasoned `#[expect]` (visible in review; ratchet planned). |
| `unsafe` honesty | `unsafe_code` in kernel/core, no exceptions (U001); documented single-op blocks in edge (U002) | L | Exercised (U001) | No containment of C. |
| Tier structure | Every crate declares a tier (T001); dependencies point inward (T002); kernel deps allowlisted (T003); kernel is `no_std` (K003) | L; the decisions are P | Exercised | Dev- and build-dependencies are not read (T002, T003). |
| Contracts/tests on public items | Presence check per `pub fn` | L | Planned | Presence, not quality (mutation testing covers quality). |
| Anti test-tampering | Protected-path manifest, test/`#[expect]` ratchet, `cargo-mutants` | L | Planned (mutants gate exists for tauten itself) | Needs owner/CI to own the manifest. |
| Repair-hint diagnostics | `--format json` stable schema; `explain` | tooling | Exercised | - |

## Toolchain inventory

`cargo tauten tools` compares version strings and reported identities with
its embedded lock (tested shell code, not a kernel verdict). Tool reports,
the image label and the local host are trusted. A matching inventory confers
no badge. The `tools run` lock is advisory, not a host-wide scheduler.

## Proof tier

| Sovel idea | Rust mechanism | Strength | Status | Honest gap |
|---|---|---|---|---|
| Proof tier | Charon/Aeneas → Lean for kernel crates; `cargo tauten proofs` runs the gate, checks the axiom audit and that every listed mutant breaks its theorems, and records the outcome in `proofs/claims.json`. tauten's own record: 62 of 62 claims `proved` (3 under named assumptions), 109 mutants, at commit f4c40a4. A claim with no mutant is never "proved". | P per recorded claim; PA where `assumes` is listed; PI for macro instances | **Exercised** (tauten's own kernel and listed instances; a shipped template for adopters) | Only listed functions are "proved". Trusted and not proved: Charon, Aeneas, the Lean kernel, the extraction and gate scripts (not bound, #91), the facts the scanners read, and the specification itself. Ship-level reuse is all-or-nothing on tauten's own proofs. See `proofs/TRUST.md`. |
| Badges | `badge::badge` and `control::admit` pick `proved`, `proved-under`, `model-proved`, `bounded`, `tested`, `reviewed`, `pending` or `not-established`; a timeout or missing tool is never a pass | P | **Exercised** | The record does not say which gate level produced it ([#85](https://github.com/tauten-dev/tauten/issues/85)). |
| Claims cannot be weakened | TAU-R002 compares `claims.toml` with the committed `claims.json` (`registry::conserves`); TAU-R001 the baseline ratchet | P | **Exercised** | Relative to the committed record; a reviewer is trusted to see a rewritten `claims.json`. |

## Source to row review

Each row is checked against the deciding implementation (paths relative to
the repository root). "Claim" means an entry in `proofs/claims.toml`; the
line is where the claim starts.

| Row | Deciding implementation | Strength | Limitations kept |
|---|---|---|---|
| Evidence (borrowed) | `crates/tauten/src/origin.rs:83` (`Evidence` holds `&'s P::Subject`); mint generated at `crates/tauten-macros/src/lib.rs:529`; rustc borrowck | C | Ends at `redeem`; trusted declaring module; interior mutability; not the outside world |
| Permit (exclusive) | `origin.rs:155`, `Permit::act` at `origin.rs:183`; `mint_exclusive`, `lib.rs:529` | C | Fact is about the pre-action state; same trust as Evidence |
| Stamped (mark) | `origin.rs` `Stamped`, `Stamped::verify`; kernel `crates/tauten-check-kernel/src/stamp.rs` (`verify`, `advance`; claims in `proofs/claims.toml`); instance claim `crates/tauten-proof-instances/src/stamped.rs` `bump` (theorems `stale_refused`, `fresh_accepted`, `other_subject_refused`, `other_incarnation_refused`, `exhausted_unchanged`; mutants `stamp-ignored`, `stale-accepted`, `subject-not-minted`) | Runtime check over a proved comparison; PI for one example action | Only as good as the `Marked` impl (producer contract); `advance` exhaustion is a value the project must handle; proof is about the example `Counter` |
| Bindings (field comparison) | `crates/tauten-macros/src/lib.rs:415` (`expand_bindings`), `Fresh` at `origin.rs:272` | T | `PartialEq`-deep only; not subject identity; not proved |
| Recorded-result reuse | `crates/tauten-check-kernel/src/binding.rs:115` (`fresh`), claim `proofs/claims.toml:288` | P | Decision over recorded bytes; discovery of inputs is tested; gate scripts unbound (#91) |
| Effect rows (TAU-F001) | `crates/tauten-check-kernel/src/effects.rs:95` (`derive`), `:144` (`agrees`), `:173` (`verdict`); claims `proofs/claims.toml:136` onward; facts by `crates/tauten-check/src/effects.rs`, reported at `crates/tauten-check/src/structure.rs:476` | P for the comparison; T/H for facts | Signature-granted row only; no transitive inference, polymorphism, captured authority or a capability boundary; unresolved types warn |
| No ambient authority | `crates/tauten-check/rules.toml` TAU-A001/A002, clippy `disallowed-methods`; `Authority` private constructor in `crates/tauten/src/cap.rs:110` | L; C for constructors | Ban list, not a boundary |
| Contracts | `crates/tauten-macros/src/lib.rs:271` (`expand_contracts`: checks run on the `Ok` value), `crates/tauten/src/contract.rs` (`snapshot` needs `Copy`); claims in `crates/tauten-proof-instances/src/contracts.rs` | T; PI for four functions | `ensures` only on `Ok`; no rollback; `old` is `Copy` only; sync `Result` only |
| Refinements | `crates/tauten-macros/src/lib.rs` (`expand_wrapper`), `crates/tauten/src/refine.rs`; claims in `crates/tauten-proof-instances/src/refined.rs` | C; PI for four types | Runtime predicate; macro unverified |
| Machines, publish | `crates/tauten/src/machine.rs:56`, `crates/tauten/src/publish.rs`; claims `proofs/claims.toml:405` (`publish_step`) and `:461` onward (publish) | C/T/P; PA for filesystem properties | Filesystem assumptions are named, not proved |
| Proof tier | `proofs/claims.toml`, `proofs/claims.json` at f4c40a4, `proofs/TRUST.md`; outcome decided by `crates/tauten-check-kernel/src/outcome.rs` | P, PA | Toolchain, scripts and scanners trusted |

No row above is upgraded from a lint count, a fixture count or the
existence of an API. A label higher than the one shown needs a recorded
claim with its mutants, or a compile-fail test for a compiler-enforced row.

Out of scope for now (a scope decision, not a claim that Rust cannot
express them): regions and arena brands, effect polymorphism, transitive
effect inference, captured authority tracking in closures, subject-bound
stamps (#96), staged macros, cleanup effects and cancellation protocols.
Several have partial Rust encodings (lifetime-branded handles, restricted
effect analysis, explicit capability parameters); tauten does not enforce
them yet. Benchmark results set their priority; a low frequency in one task
suite does not rule a defect class out.
