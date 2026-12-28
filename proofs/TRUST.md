# What the proofs trust

One page. A "Proved" badge (docs/PROOF-PLAN.md, "The Proved badge rule")
means: a Lean theorem, checked by Lean's kernel with only Lean's standard
axioms, about the Charon/Aeneas translation of the Rust function that
production calls. Everything below is trusted, not proved.

## Toolchain (pinned; `ghcr.io/tauten-dev/proofs-toolchain:lean-4.35.0-aeneas-c5eb4a2-charon-8cae8fd`)

| Component | Pin | Trusted for |
|---|---|---|
| rustc / Charon | Charon `8cae8fd` on `nightly-2026-09-17` | Rust → LLBC: that the MIR it reads is what the shipped compiler (stable 1.98) builds from the same source, and that LLBC keeps its meaning |
| Aeneas and its Lean library | `nightly-2026.11.07-c5eb4a2` | LLBC → Lean: that the pure functional translation (and the `Result` monad: `fail` for panics and overflow, `div` for divergence) models the Rust behaviour; that its models of `core`/`alloc` (`checked_*`, `saturating_*`, `Slice.get`, `Vec.push`, ...) are right |
| Lean 4 kernel | v4.35.0 | checking the proofs |
| mathlib | `lake-manifest.json` | lemmas used by the proofs |
| Axioms | `propext`, `Classical.choice`, `Quot.sound` | nothing else; `Audit.lean` reads every theorem's transitive axiom closure (`sorryAx`, an Aeneas `axiom` for an opaque function or a native-evaluation axiom fails the build) |
| Kani | `0.68.0` (CBMC `6.11.0`) | Installed in both variants; not used by any tauten verdict |
| TLC | `1.7.4` | Installed in both variants; not used by any tauten verdict |

## Test-suite tools (not proof evidence)

The full and lite images share `docker/Dockerfile`'s
`CARGO_MUTANTS_VERSION=27.1.0` and `cargo install --locked`, the release
binary, Rust/Clippy and cargo-deny. Only full includes the proof base. `cargo tauten mutants` trusts
cargo-mutants' inventory, completed test outcomes, deadlines, test process
exit status, and Cargo's per-worker build and test-runner isolation. The
shell maps these to per-key counts for the proved ratchet; the key is not a
unique site ID. An accepted timeout is not a kill. None of these results is
a theorem calibration or is written to `claims.json`.

## Shell steps (scripts, not proved)

- `proofs/extract.sh`: copies the crate and its path dependencies into a
  shadow workspace at the same relative paths, with the root's resolver,
  inherited `[workspace.package]` keys and `Cargo.lock`; then Charon and
  Aeneas with `-abort-on-error`. Trusted to translate the committed source.
- The drift check (`diff -ru` in `gate.sh`, file comparison in the
  template's `gate.py`): the theorems are about the current source only
  because the committed `proofs/Extracted/` equals a fresh translation.
- `proofs/Tauten/TautenCalibrate.lean` / `proofs/calibrate.py` (default since
  0.12.0, RFC `2026-12-28-in-lean-proof-calibration`, #208): checks structural
  non-vacuity and replays semantic perturbations (`panic`, `ite` branch swaps,
  `Bool` flips, nullary enum constructor swaps) of each claimed extracted
  function directly inside Lean 4's kernel (`Environment.addDeclCore`) in one
  session. Every theorem of every claim must break under at least one
  well-typed perturbation. **Honest limit:** in-Lean calibration tests Lean
  theorem strength against the extracted Lean definitions; it does not
  re-extract Rust source per mutant. Rust-to-Lean correspondence is guarded
  by the `extract` and `drift` stages plus Rust unit/mutation tests
  (`cargo-mutants`). Legacy per-mutant Rust re-extraction (`proofs/mutants.py`
  / `gate.py --calibrate rust`) remains available as an opt-in fallback
  (`TAUTEN_CALIBRATE=rust`). A miscounted mutant can only make the gate
  stricter or report a survivor; it cannot prove anything.
- `proofs/container.sh` and the Compose service: copy the read-only
  checkout into the image's `/work`.
- `cargo tauten proofs`: runs the gate command, reads its `TAUTEN-PROOFS`
  result lines, decides one outcome per claim
  (`tauten_check::proofs::outcome`, unit-tested) and records them, with a
  fingerprint (FNV-1a 64 over the claim's crate directory, the workspace
  crates it depends on and `proofs/`,
  change detection only) of the sources it saw, in `proofs/claims.json`.
  That file is reviewed and committed like a baseline; editing it by hand
  is as visible as editing a baseline.
- `cargo tauten check`, proof subsumption: finds the function enclosing a
  finding with `syn` (innermost `fn` by line span), decides whether the
  claim's record is fresh, and calls the proved `subsume::standing` (which
  contains `subsume::subsumes`). A finding is subsumed only for
  a claim whose recorded outcome is `proved`, whose `total` theorem the
  audit confirmed has the shape `∀ args, f args ⦃ _ ⦄` with no hypotheses,
  which lists the rule under `subsumes`, and whose record is fresh. A site
  that would be subsumed if the record were fresh is an error labelled
  `owed_to: TAU-R003` (`Standing::Owed`); it is never hidden, and only a
  claim that is listed, proved and in a kernel crate can owe.
- TAU-R003, a stale record, and check-time freshness (RFC
  `2026-11-28-check-time-freshness`). A record of format version 2 carries,
  per claim, `check_inputs`: fingerprints of the claim's own entry in
  `claims.toml`, the gate table, every `.rs` file of the claimed crate and of
  the workspace crates it depends on (except under `tests/`, `benches/` and
  `examples/`; the whole crate directory when a bound file names a path with
  `#[path]`, `include!`, `include_str!` or `include_bytes!`), their
  manifests (versions removed) and the workspace manifest, the claim's ship
  inputs (translation declarations, proof files, mutant definitions,
  toolchain) and the non-Lean, non-Markdown files of `proofs/` other than
  `claims.toml` and `claims.json`. `check` recomputes the map from the
  working tree and calls the proved `binding::fresh`; any difference makes
  the claim stale, and the proved `subsume::any_stale` decides whether to
  report TAU-R003. A record without `check_inputs` (version 1) is decided by
  the crate-level fingerprint. **Scanner condition (tested, not proved):**
  the listed inputs include every file the translation and proofs of the
  claim are produced from. A file the translation reads that the scanner
  does not list (a Rust file reached by a mechanism other than a module
  path, `#[path]`, `include!`, `include_str!` or `include_bytes!`; a non-Rust
  file a build script reads; a Markdown file under `proofs/` that a gate
  step reads) is an unbound input: its edit does not stale the claim until
  the next recording run. The proof gate itself still checks the translation
  against the committed `proofs/Extracted/` (the drift stage), which is what
  ties the committed translation to the source at recording time. One
  fixture per input class (`cargo-tauten` unit tests, `freshness`) shows an
  edit that must stale and one that must not.
- TAU-R002, claim conservation: `cargo tauten check` and `cargo tauten
  proofs` compare `proofs/claims.toml` with the committed
  `proofs/claims.json`, intern each (file, function, kind, name) entry and
  call the proved `registry::conserves`: theorems and mutants may not
  shrink, assumptions may not grow, except where an `[[amend]]` entry with a
  reason names the change. Conservation is relative to the committed
  record: whoever reviews a commit that rewrites `claims.json` (or deletes
  it) is trusted to see a weakening in its diff, as for a baseline.
- Named assumptions (A8): `Audit.lean` (tauten's own, and the template's)
  derives each theorem's tagged premises and a witness's established
  assumptions (audit code, not proved); `cargo tauten proofs` decides with
  the proved `assumption::assumptions_ok`. tauten's publish claims (A7)
  rest on the filesystem assumptions in `proofs/assumptions.toml`
  (`FS.rename-atomic`, `FS.sync-file`, `FS.sync-dir`,
  `FS.exclusive-create`): that a real filesystem behaves like a `Profile`
  with those flags set is exactly what is assumed, and the model of
  `proofs/Tauten/Durable.lean` (two names, durable and pending entries,
  crashes keeping either) is trusted to describe one.

- Subsumption under the allocation bound (RFC 2026-11-30): `ALLOC.object-size`
  ("no allocated object, and so no slice or `Vec` of a type whose size is at
  least 1, occupies more than `isize::MAX` bytes") is a statement about
  Rust and its allocator. It is trusted, listed in
  `proofs/assumptions.toml`, and never a Lean axiom. The proved kernel
  decides what it may credit (`outcome::total_ok`, `subsume::ground`,
  `subsume::credit`; the list of admitted assumptions, `registry::conserves`;
  the vendored module, `binding::same_bytes`). Trusted, not proved: the
  audit that derives the shape of the `total` theorem (`TOTAL-UNDER`: each
  hypothesis is `Tauten.Alloc.SliceFits` or `VecFits`, declared in a module
  named `TautenAlloc`, with a numeral element size and a collection that is
  a bound variable or a chain of projections of one; Lean meta code in
  `TautenTotal.lean`, tested by one theorem per shape in
  `fixtures/proofs-subsume`); the shell that reads the audit lines, finds
  the one vendored `TautenAlloc.lean` under `proofs/` and compares it; that
  the element-size literal is at most `size_of::<T>()` on every target the
  project builds for (reviewed text; keep a `const _: () = assert!(...)`
  next to the function); and that the model and the real execution agree
  until a `push` the real allocator refuses. A `push` may still panic with a
  capacity overflow or abort on allocation failure: the Aeneas model does
  not include either, for this claim or any other, and neither is a TAU-N001
  or TAU-P003 finding.

## What each scanner does not see (A2)

Every rule in `crates/tauten-check/rules.toml` states what it reads
(`sees`) and what it does not see (`dominion`); `docs/RULES.md` lists them
per rule. In short:

| Reads | Rules | Does not see |
|---|---|---|
| `resolved` (rustc and clippy) | the lint rules (P, N, E, M, S001, X001, U, C002, O001, L001, K002, D001) and the ban-list rules (A000, A001, A002, G001, C001, K001, P005) | code expanded from macros defined in other crates (clippy skips it); `cfg`-disabled code; build scripts; for ban lists, APIs not on the list and dependency functions that wrap a banned one |
| `source` (`syn`) | X001 (inner and `cfg_attr` allows), X002, X004, K003, F001, S002 | attributes and items produced by macros. Exceptions are read in `src/`, `tests/`, `benches/`, `examples/` and the build script, including inside `cfg_attr`; a lint group counts as every profile rule it may contain. F001, A002 and S002 read `src/` only. A file `syn` cannot parse is reported under each rule that reads it, never treated as clean |
| `manifest` | T001, T002, T003, X003, H001 | dev- and build-dependencies (T002, T003); settings from the environment or Cargo configs outside the workspace (H001) |
| `record` | R001, R002 | the committed record itself; its diff is reviewed |
| `translation` | K004 | kernel crates not listed in `[gate] crates` |

The two laws over these labels are proved (`tauten_check_kernel::rule`): a
rule marked incomplete (today only S002, a text heuristic) never blocks, and
an input a rule could not read is never clean. The labels themselves are
reviewed text, not derived.

## Record provenance and ship bindings (#85, #91)

- **Proved:** whether a record meets a level (`provenance::meets`): full
  needs a full-level record and every mutant result observed; ship needs a
  known level and no result of unknown origin; an unknown level never meets;
  a carried result never meets full. The record check composes five
  controls (record present, conserved, fresh, proved, level met) with the
  proved `control::admit`; the version is admitted by `version::admit`
  (versions 1 to 3 are read, a newer one is refused).
- **Tested, not proved:** the provenance writer (which results the run
  observed, which it carried, and the commit it records); the reading of
  `level` and `source` strings into the kernel's terms (an unrecognised
  value is unknown); gate-code listing (`proofs:` and `[gate] code` files).
  A record's provenance says what the writer said: a hand-edited record is
  as trusted as any committed file, like a baseline.
- **Trusted:** the gate's reports. The tool identities a gate prints (the
  image ID, the versions of Lean, Charon and Aeneas) are what the gate says
  it ran; tauten compares them with the recorded ones (the proved
  `binding::fresh`) and cannot observe a tool a gate does not report. A gate
  that reports none is not reused across at ship level.
- **What the stock identity covers (#153).** The runner reads
  `dev.tauten.proofs-toolchain` from the image it selected and reports it as
  `proofs-toolchain`. An unlabeled image reports its own Docker ID. The full
  image's label is the locked proof base digest (including its OS, Lean,
  mathlib, Charon, its nightly and Aeneas), not the ID of the release layers.
  The build test checks the label and the ordered base-layer prefix. Higher
  layers can shadow files below them; we trust the build not to change proof
  behaviour. `scripts/rehearse-images --record-proofs` checks a full run
  against the prior full record per claim and per mutant, not just counts.
  A different Docker ID convention (index vs config) can force a conservative
  recalibration. A custom gate is still trusted for whatever it reports.
  `TAUTEN_PROOFS_TOOLCHAIN_ID`, set in the full image, lets a ship plan bind
  a known base without starting Docker. Outside the image an unset variable
  leaves the plan conditional on the gate reporting the recorded tools. A
  supplied value cannot bypass the recording run's actual tool comparison.
- **Check-time freshness does not see tool identities.** `check` runs no
  gate, so it cannot observe them: it sees a changed image pin in a script
  (a bound file) and never a re-pushed tag. Only a ship-level run, whose
  gate reports the identities, stops on a moved tool. Neither is a
  substitute for a full run before a release.
- **An interrupted run's results** are reused only under the tools the run
  reported, and count as `carried`.

## Narrower mention binding and the import cone (#94, #92)

- **Proved (already):** every reuse decision is `binding::fresh`; "every
  declaration a theorem's proof uses is among the claim's `lean:` inputs" and
  "every file a mutant's build rebuilt is in its cone" are decided by
  `registry::conserves` (`conserves_iff`). No new decision logic.
- **Tested, not proved, and trusted to be complete only as far as stated:**
  the mention scanner (`tauten_check::proofs::mention`: comments, strings,
  `open`/`namespace` scope, field notation, and the files it declines to read
  and leaves on the broad rule), the import-graph reader and the cone
  (`inputs.rs`: modules a Lean file imports, files that hold only imports,
  what the mutant stage builds from `[gate] mutant_roots`, what falls back to
  every Lean file). Fixture tests cover each rule and each fallback; the
  ship-versus-full trial (`playground/scenarios`) generates the shapes and
  plants a mention rule without field notation and a cone without downward
  imports, and finds both. A local variable named like a namespace of the
  translation (`helpers.val` where `helpers` is a variable) is read as the
  namespace: the narrowed rule can under-bind it, and the `uses` control is
  what catches it.
- **Checked on every recording run, when the gate prints it:** the audit's
  `USES` lines (the extracted declarations in the closure of a theorem's
  checked proof term) against the claim's bound declarations. It covers the
  proofs as they are, not as they would elaborate under a mutant (the bar the
  0.2.1 design set). A gate that prints none has no such control.
- **Named conditions the cone rests on** (never Lean axioms; a claim that
  uses them is proved under them, not "proved"): `LEAN.module-isolation`, a
  Lean module is elaborated from its own text and the modules it imports,
  transitively, and from nothing else in the project; `EXTRACT.item-local`, a
  source mutation inside one Rust item changes only the extracted
  declarations of that item (so every file that differs under the mutant is
  in the `changed` the gate reports, and a mutant cannot change a translation
  file outside it while every file of it is byte-identical).
- **Trusted:** what the gate reports as `changed`, `rebuilt` and `uses`, as
  every gate result. The `rebuilt` report is the check on `changed` and
  `mutant_roots`; the stock template gate does not report it (its mutant
  stage builds every module of its scratch copy, so every file is rebuilt).

## Which decisions are proved

The decision every rule ends in is a proved kernel function; the facts it
is given are not. Proved (`proofs/claims.toml`): tier order and dependency
direction (T002), severity and finding severity, lint exceptions with
groups and conditions (X002, X004, `exception::decide`), manifest lint
tables (X003, `exception::loosens`), declared tier (T001), kernel
dependency allowlist (T003), `no_std` (K003), overflow checks (H001),
which compiler messages are findings, rule applicability to test targets
and the exit verdict (`compiler::kept`, `applies`, `passes`), the baseline
ratchet (R001), claim conservation (R002), proof subsumption, outcomes,
badges, admission of a set of checks, whether a record meets a level
(`provenance::meets`) and (experimental, #103) what a
campaign of generated cases showed (`campaign::seen`, `keep`,
`calibrated`). Compiler-enforced: the
capability, evidence, permit and refinement types (compile-fail tests in
`crates/tauten/tests/ui`). The stamp comparison is proved
(`stamp::verify`: a stamp is accepted only by a subject whose subject,
incarnation and revision are all equal; `stamp::advance`: a revision never
wraps), but a stamped fact's label stays runtime-checked, as good as the
subject's `Marked` implementation: that distinct subjects have distinct
identities, that a recreated or restored subject takes a new incarnation and
that the revision changes with every relevant change is the producer
contract, trusted and documented on `Marked`, not checked. Tested, not
proved: every scanner that turns
source or manifests into those facts, and the rendering.

## Persisted shapes (TAU-R005)

The lock on persisted types (`tauten-persisted.lock`, #113) adds no kernel
function. "The lock is current" is `binding::fresh` over the declared inputs,
"its last step is the shape it holds" is `binding::same_bytes`, "it may be
rewritten" is `registry::conserves` with the disposition as the amendment
(`registry::kept` refuses a disposition for an unchanged entry), an entry
that could not be read is never clean (`rule::clean`) and the file's format
version is `version::admit`. Named condition, `SHAPE.source-determines-bytes`:
the bytes a declared type is written as are a function of the declared items
as written (their attributes except doc comments, generics, and fields or
variants in order with attributes, names and types) and of the listed codec
packages at their `Cargo.lock` versions. It breaks for: a field whose type is
defined elsewhere and not declared, items or fields a macro generates, a
hand-written `Serialize`/`Deserialize` whose file is not declared whole,
`cfg` branches (all are read, none is selected), and anything not declared.
The scanner (`syn`, `tauten_check::persisted`), the reader of `Cargo.lock`
and the writer of the lock are tested, not proved. A disposition is a
statement by whoever recorded it, reviewed in the lock's diff; tauten does
not check that it is true. Conservation is relative to the committed lock.

## The executable property playground (#103, experimental)

`crates/tauten-check-kernel/src/campaign.rs` is proved (`seen`: a campaign
passes exactly when some case passed and every case passed or was rejected,
so no cases and only rejections never pass, and a timeout, a missing tool or
a broken case decides neither a pass nor a named failure; `keep`: a shrink
candidate replaces the reproducer exactly when it fails the same property,
and infrastructure aborts; `calibrated`: exactly when some required control
expects a failure). The runner in `playground/scenarios` only gathers facts
and calls those functions plus `control`, `binding` and `badge`; its result
is `Tested`, never `Proved`. Tested, not proved (the control matrix in
`playground/scenarios/tests/scenarios.rs` exercises each):

- Proptest's generation and shrink trees, and the traversal that offers each
  candidate to `campaign::keep`.
- The project's generators, setup and oracle: whether the oracle states the
  right law.
- Turning a process result into a `Case` (deadline hit, spawn error, output
  limit, exit status as an observation), and two runner adjustments that only
  move toward caution: an exhausted rejection budget is never read as a pass
  or an empty result, and a failure that does not reproduce in a fresh
  environment is read as a failure for another reason, never a named one.
- The record's serialization, and the 64-bit FNV digests of the target and
  the adapter (they identify, they do not authenticate).
- Every OS interaction: the per-case directories with empty HOME, XDG and
  TMP, cleanup, argv arrays, the deadline and output limit, and the
  process-group kill (a descendant that leaves the group is outside the
  guarantee; the named process-group assumption of #26). The default run is
  inside the gate container; a run on the host is an explicit opt-in for
  trusted tools. A temporary directory is not isolation, and the output
  limit is not a filesystem quota.

The ship planner's shell steps (gathering a claim's inputs from the
translation, the proof files and the mutant definitions; choosing which
mutants run and carrying the others' recorded results) are tested, not
proved, and this trial is how: `playground/scenarios/tests/ship_trial.rs`
runs the shipped `cargo tauten proofs --level ship` against `--level full` on
generated projects and edit sequences in the gate (#112). It decides nothing
by itself (the verdicts are the kernel's) and adds no claim and no badge. Its
limits: the generators reach only what they generate (extracted files of
plain declarations calling each other, a handful of edit kinds, a kill table
that stands in for Lean); the oracle's truth table is the adapter's model of
what a real gate's answer depends on; and a defect outside what the two
planted historical controls resemble is found only if the generators reach
it. The planted defects (#79, #80) exist only in a patched copy of the
sources built for the trial.

## What tauten's own proofs additionally trust

- Interning in the shell (`baseline::Interned`, `profile::validate`):
  equal strings get equal indices. Covered by differential tests against
  the pre-kernel implementations.
- The one-to-one conversions between `tauten_check` and kernel enums.
- For the macros (P3): that the listed instances represent the generator
  ("proved for listed instances", never "macros verified"); the privacy of
  the generated module (rustc); the completeness of the derive/attribute
  allowlist (compile-fail tests); that predicates and bodies outside the
  instances do not panic or diverge.

## Not covered at all

Scanning (`syn` visitors), the conversion of cargo's JSON messages
(checked against the pinned toolchain's recorded output in
`crates/cargo-tauten/tests/golden/`), rendering, workspace loading, async
contracts, and A002 (authority) are tested, not proved. The scanners'
tests are themselves calibrated by mutation: the CI gate runs
`cargo-mutants` over `scan.rs`, `effects.rs` and `manifest.rs` of
`tauten-check` and requires every viable mutant to be killed by a test
(147 mutants, 125 caught, 22 unviable, 0 surviving on 2026-11-20; one
equivalent mutant is excluded with its reason in `.cargo/mutants.toml`).
A killed mutant shows a test notices the change, not that the scanner
reads every Rust construct: the per-rule `dominion` text above is the
statement of what each one does not see. No theorem is about a threat model: a proof of a
decision against its own specification does not show the specification is
the right one.
