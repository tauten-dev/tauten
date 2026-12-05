---
rfc: "2026-11-30-record-provenance-and-ship-bindings"
title: "The proof record says how it was made, and ship reuse binds what made it"
status: accepted
implementation: complete
authors:
  - fable
created: 2026-11-30
updated: 2026-11-30
issue: https://github.com/tauten-dev/tauten/issues/85
milestone: "0.6.0"
supersedes: []
superseded_by: []
blocked_on: []
---

# RFC: The proof record says how it was made, and ship reuse binds what made it

Covers [#85](https://github.com/tauten-dev/tauten/issues/85),
[#91](https://github.com/tauten-dev/tauten/issues/91),
[#94](https://github.com/tauten-dev/tauten/issues/94) and
[#92](https://github.com/tauten-dev/tauten/issues/92): one record format
change (version 3) and one recalibration for every adopter, taken once.
[#76](https://github.com/tauten-dev/tauten/issues/76) is the measurement
that follows it.

## Summary

Four parts. The first two only add; the last two narrow what a ship-level
run binds, and each carries a completeness control.

1. **Provenance (#85).** `claims.json` records which `cargo-tauten` wrote
   it, at which level, and for every mutant result whether this run
   observed it or carried it, and from which commit. A read-only command
   answers "is the committed record fresh, proved, and observed at full
   level?" without running the gate. The answer is a new proved kernel
   function.
2. **Gate code and tool identity (#91).** A ship run binds the gate's own
   files and the identity of the tools the gate reports it ran. A changed
   gate script or a re-pushed image is no longer reused across.
3. **Narrower mention binding (#94).** A bare name in a proof file binds
   only declarations in a namespace that is in scope there. On every
   recording run the audit reports what each theorem's checked proof really
   uses, and a claim the scanner under-bound is never reused.
4. **Finer reuse for exact-set mutants (#92).** A mutant whose kill
   requires that nothing else fails is bound to the import cone of the
   files it changes, in place of every Lean file. Completeness rests on
   Lean's module system, not on a scanner's reading of proofs.

Every reuse decision stays `binding::fresh`. Nothing changes for a project
without a proof record, or for a full-level run's verdicts.

## Motivation

- **#85.** Writfold's accepted release rule is "a full-level run is
  required for a stable tag"
  ([release-speed RFC](https://github.com/writfold-dev/writfold/blob/010420beb1174a610754a555429fa1da8adc143b/docs/rfcs/2026-11-22-release-speed.md)).
  Its release script can state that only in a docstring: two committed
  records, one from each level, are indistinguishable. A carried kill reads
  as if it had been observed on the record's commit.
- **#91.** docs/STATUS.md lists it as a known gap: after changing a gate
  script or the image pin, "run full". A documented manual step is a step
  that gets skipped.
- **#94.** Measured on 2026-11-22: a claim binds a mean of 201 `lean:`
  declarations on Writfold and 158 on tauten, because a token such as
  `val` binds every declaration whose name ends with it.
- **#92.** Since 0.2.1 every exact-set mutant is bound to every Lean file.
  That is all 301 of Writfold's mutants and all 109 of tauten's: any
  proof-file edit is a full run.

## Proof obligations

- **Kernel, new:** `crates/tauten-check-kernel/src/provenance.rs`.

  ```rust
  /// The level a release step requires.
  pub enum Level { Full, Ship }
  /// The level a record says it was produced at.
  pub enum Recorded { Full, Ship, Unknown }
  /// Where one mutant result in the record came from.
  pub enum Source { Observed, Carried, Unknown }

  /// Whether a record meets a required level.
  pub fn meets(required: Level, recorded: Recorded, sources: &[Source]) -> bool;
  ```

  `meets(Full, r, s)` holds when `r` is `Full` and every source is
  `Observed`. `meets(Ship, r, s)` holds when `r` is `Full` or `Ship` and no
  source is `Unknown`.
- **Theorems** (`proofs/Tauten/Provenance.lean`):
  - `meets_full_iff`: `meets Full r s ↔ r = Full ∧ ∀ x ∈ s, x = Observed`.
  - `meets_ship_iff`: `meets Ship r s ↔ r ≠ Unknown ∧ ∀ x ∈ s, x ≠ Unknown`.
  - `unknown_level_never_meets`: `meets q Unknown s = false`. A record
    written before this RFC is never read as full.
  - `carried_never_full`: if some source is `Carried`,
    `meets Full r s = false`, whatever the record says its level is.
  - `full_implies_ship`: `meets Full r s → meets Ship r s`.
  - `meets_examples` (non-vacuity): a full record with observed results
    meets both; a ship record with one carried result meets `Ship` only.
- **Mutants** (`proofs/mutants.py`), with the theorems each must break. The
  sets are predictions; the measured sets are recorded in the decision log.
  - `carried-meets-full`: `meets_full_iff`, `carried_never_full`.
  - `ship-record-meets-full`: `meets_full_iff`.
  - `unknown-level-meets-ship`: `meets_ship_iff`,
    `unknown_level_never_meets`.
  - `unknown-result-meets-ship`: `meets_ship_iff`.
  - `full-needs-any` (some source observed is enough): `meets_full_iff`,
    `carried_never_full`, `full_implies_ship`.
- **Reused, already proved (no new proof surface):**

  | Decision | Kernel function | Existing theorems |
  |---|---|---|
  | A kill may be carried: every bound input is unchanged, including the new `proofs:`, `gate:`, `tool:` and cone inputs | `binding::fresh` | `fresh_iff`, `changed_never_fresh`, `missing_key_never_fresh`, `extra_key_never_fresh` |
  | The tools the gate reports are the recorded ones | `binding::fresh` over `tool:` bindings | the same |
  | Every declaration a theorem's proof uses is among the claim's `lean:` inputs; every file a mutant rebuilt is in its cone | `registry::conserves(reported, bound, &[])` | `conserves_iff` |
  | The record check passed: record present, conserved, fresh, proved, level met, each exactly once | `control::admit` over five `Expect::Pass` controls | `admit_ok_iff`, `admit_infrastructure_refused` |
  | A version 3 record is read; a newer one is refused | `version::admit(found, 1, 3)` | `version_admit_spec`, `never_admits_newer` |

- **Tested and unproved**, each named in `proofs/TRUST.md`:
  - The scanners: gate-code listing, the import-cone scanner, the narrowed
    mention rule. Tested by fixtures (one edit that must stale and one that
    must not, per input class) and added to the scanner mutation gate.
  - The provenance writer.
  - The gate's reports (tool identities, changed files, used declarations,
    rebuilt files). They are trusted as every gate result already is.
  - Two named conditions that the cone rests on:
    **`LEAN.module-isolation`**, a Lean module is elaborated from its own
    text and the modules it imports, transitively, and from nothing else in
    the project; and **`EXTRACT.item-local`**, a source mutation inside one
    Rust item changes only the extracted declarations of that item.

## Behaviour

### The record (version 3)

```json
{
  "version": 3,
  "generated_by": "cargo tauten proofs",
  "tool": { "name": "cargo-tauten", "version": "0.6.0", "revision": "1a2b3c4" },
  "level": "ship",
  "commit": "9f8e7d6",
  "claims": [ {
    "...": "...",
    "mutant_results": [ {
      "mutant": "splice-off-by-one", "status": "killed",
      "source": "carried", "observed_at": "4e39aaa",
      "changed": ["Extracted/Core/Plan.lean"]
    } ]
  } ]
}
```

- `tool.revision` is present when the binary was built from a checkout.
- `source` is `observed` or `carried`. `observed_at` is the commit of the
  run that observed the result; it is `null` when that is not known (a
  result carried out of a version 2 record, or a run on an uncommitted
  tree).
- A result reused from an interrupted run's side file (#98) is `carried`.
- Provenance is not an input and enters no fingerprint: adding it stales
  nothing.

### `proofs --check-record`

```console
$ cargo tauten proofs --check-record --require-level full
record: proofs/claims.json at 9f8e7d6, cargo-tauten 0.6.0, level ship
  conserved: ok    fresh: ok (170 of 170 claims)    proved: ok
  level: NOT MET: 23 mutant result(s) carried (first: splice-off-by-one, observed at 4e39aaa)
$ echo $?
1
```

Read-only, no gate, no Docker, the record byte-identical afterwards. Exit 0
when every control passes, 1 when one does not, 2 when tauten could not
run. Without `--require-level` the level control is not required. A
version 1 or 2 record has level unknown and fails `--require-level`.

### `[gate]` keys and gate protocol

```toml
[gate]
command = ["sh", "proofs/run.sh"]
try     = ["sh", "proofs/run.sh", "--only"]
code    = ["scripts/claims", "compose.proofs.yaml"]   # gate files outside proofs/
mutants = ["proofs/mutants"]                          # custom mutant definitions
mutant_roots = ["Proofs.lean"]                        # what the mutant stage builds
```

New optional result lines and keys; a gate that prints none of them behaves
as described under "Compatibility":

| Line | Meaning |
|---|---|
| `{"tool": "proofs-image", "identity": "sha256:…"}` | A tool the gate ran and what identifies it. Printed before the `tools` stage line |
| `"changed": ["Extracted/…"]` on a mutant result | The translation files that differ under the mutant |
| `"rebuilt": ["Proofs/…"]` on a mutant result | The Lean files the build rebuilt under the mutant (optional control) |
| `{"theorem": "…", "uses": ["…"]}` | The extracted declarations in the transitive closure of the theorem's checked proof term |

### Ship output

```console
$ cargo tauten proofs --level ship
tauten: ship level: tools: proofs-image sha256:… (as recorded)
tauten: ship level: 3 of 170 claim(s) re-calibrated (5 mutant(s) run), 167 reused
tauten: ship level: splice-off-by-one: bound to 4 Lean file(s) (import cone of Extracted/Core/Plan.lean)
```

When the reported tools are not the recorded ones:

```console
tauten: the gate's tools moved since the record (proofs-image: sha256:aaa… → sha256:bbb…); nothing can be reused. Stopped the gate; run `cargo tauten proofs` (full). proofs/claims.json is unchanged
```

What an existing project can notice (the changelog entry): the record has
new keys and version 3; the first ship run after upgrading re-calibrates
every claim; a gate that reports no tool identity is no longer reused
across (one line says what to print); `proofs --check-record` exists.

## Design

### 1. Provenance

The CLI writes it, not the gate. On a ship run the carried results keep the
`observed_at` they had; observed ones take the run's commit. `Recorded` is
read from `level`; `Source` from `source`; an absent key is `Unknown`.
`--check-record` builds five observations (the record parses and is not a
pending merge record; `registry::conserves` as `TAU-R002`; no claim stale as
`TAU-R003` decides it; every claim proved; `meets`) and asks
`control::admit`. `proofs export` keeps writing version 1 without
provenance.

### 2. Gate code and tool identity

- **Gate code** is a property of the tree. A ship run binds
  `proofs:<path>` for every file under `proofs/` that check-time freshness
  already lists (not Lean, not Markdown, not `claims.toml` or
  `claims.json`), except mutant definition files, which are bound per
  mutant. It binds `gate:<path>` for every file under a `[gate] code`
  entry. Bumping an image pin edits a bound file, so every claim is
  re-calibrated.
- **Tool identity** is not a property of the tree: a tag can be re-pushed.
  The gate reports what it ran. The stock scripts resolve the image ID
  before starting the container and print it with the versions of Lean,
  Charon and Aeneas. Each becomes a `tool:<name>` input of every claim.
- **Order.** The plan is computed from the tree. When the gate's `tools`
  stage reports, the CLI compares the reported identities with the recorded
  ones through `binding::fresh`. If they differ and the plan carries any
  result, the CLI stops the gate and exits 1 without touching the record.
- A previous record with no `tool:` inputs (version 2, or a gate that
  reports none) grants no reuse: the claim has the unbound input
  `unbound:tools`, and the run says which line the gate must print.
- `tool:` inputs are not part of `check_inputs`: `check` runs no gate and
  cannot observe them. Check-time freshness therefore sees a changed pin
  and never a re-pushed tag; TRUST.md says so.

### 3. Narrower mention binding

A token of a bound proof file binds extracted declarations as follows.

1. Comments and plain string literals are skipped.
2. A dotted token binds the declaration it names and those named by its
   dotted suffixes, as today.
3. A token binds a longer name it is a suffix of (`f` for `ns.f`) only
   when the dropped prefix is in scope in that file: opened by any `open`
   in the file, or the name of any `namespace` block in it, or a prefix of
   one of those.
4. A token after a `.` whose left side is not a namespace path (`x.f`,
   `(e).f`, `|>.f`) binds every declaration it is a suffix of. Field
   notation resolves through a type the scanner does not know.
5. The whole file keeps today's broad rule when it, or a proof file it
   imports, contains `export`, `open … renaming`, a `notation`, `macro`,
   `syntax` or `elab` declaration, or an interpolated string.

Rule 4 also binds something today's scanner misses: `x.method` for an
extracted `mod.Type.method`.

**The completeness control.** The audit prints, for every audited theorem,
the extracted declarations in the transitive constant closure of its
checked proof term. For each claim the CLI asks
`registry::conserves(used, bound, &[])`. A used declaration that is not
bound gives the claim the input `unbound:uses:<declaration>`: it is
re-calibrated on every ship run, and a warning names the declaration, which
is a scanner defect to report. The stock template and tauten's own audit
print the line; a custom gate may. Without it the binding rests on the
scanner alone, as today.

The control covers the proofs as they are, not as they would elaborate
under a mutant. That is the same bar the 0.2.1 design set.

### 4. Exact-set mutants

A mutant with an exact `direct` set, or a custom gate's "no other theorem
may fail", has a verdict that depends on every theorem that could fail
under it. Under `LEAN.module-isolation`, a theorem can behave differently
under the mutant only if its module imports, directly or transitively, a
translation file the mutant changes.

- `changed(M)`: the translation files the gate reported as different under
  `M`, recorded with the result.
- `built`: the project Lean files reachable through imports from the files
  named in `[gate] mutant_roots`, which is what the gate's mutant stage
  builds. Without the key it is every Lean file of the project.
- `affected(M)`: the files of `built` that hold at least one declaration
  and import a file of `changed(M)`, directly or transitively, together
  with `changed(M)` itself. A file that holds only `import` lines cannot
  fail on its own and is left out.
- `cone(M)`: `affected(M)` and every project Lean file that a file of
  `affected(M)` imports, transitively.
- `exact:<M>` is the fingerprint of the paths and bytes of `cone(M)`,
  computed from the recorded `changed(M)` and the current import lines.

`mutant_roots` matters because an audit file imports every proof module.
It is built once, on the unmutated tree, and not by the mutant stage; if it
counted as affected, its imports would put every file back in every cone.
The key is gate configuration, trusted as `command` is, and the optional
`rebuilt` report checks it.

A proof file that newly imports a changed translation file enters the cone,
so its bytes change the fingerprint. A declaration that moves to another
translation file changes a file in the cone. Under `EXTRACT.item-local`,
the mutant cannot change a translation file outside `changed(M)` while
every file of `changed(M)` is byte-identical.

The binding stays "every Lean file", as today, when: the gate reported no
`changed`; a listed file no longer exists; an import line does not resolve
to a project file or to a package of `lake-manifest.json`; or the optional
`rebuilt` report names a file outside the cone (that mutant is then
`unbound`, with a warning).

**What this gives, honestly.** With one translation file imported by every
proof file, the cone is every proof file and nothing is gained: that is
tauten's own layout today. With a translation split per module and proofs
that import only what they use, which is Writfold's layout, an edit to one
proof file re-runs the mutants whose changed files that proof imports.

**Custom mutant definitions.** A mutant found neither in `[[mutant]]` nor
by the `proofs/mutants.py` scanner is bound to the bytes of every file
under `[gate] mutants`. Without that key it stays unbound, as today.

## Compatibility and reversibility

- **Reading.** 0.6.0 reads versions 1 to 3. An older binary refuses a
  version 3 record by name. A version 1 or 2 record has level and sources
  unknown.
- **One recalibration.** The first ship run after upgrading finds new input
  keys on every claim and runs the full gate. Parts 2, 3 and 4 land in one
  release for that reason; if a narrowing step is not ready, it waits for
  the next recalibration and is not shipped alone.
- **A gate that reports nothing new** still passes at full level. At ship
  level it is not reused across until it prints `tool` lines; its
  exact-set mutants keep the every-file binding; its mention binding has no
  completeness control.
- **Reverting.** Provenance fields can be ignored. Each binding can return
  to its coarser form, which costs one recalibration and is always sound.

## Alternatives

- **Provenance as additive keys on version 2.** The readers refuse unknown
  keys by design, so an older binary would fail on the file without saying
  why. A version number makes the refusal name the cause.
- **An identity command run before the plan** (`[gate] identity`). It lets
  the plan know the tools before starting the gate. Rejected for now: a
  second gate entry point for every adopter, and `--plan` would start a
  process. Stopping the gate when the first stage reports costs a few
  seconds in a rare case. Recorded in
  [#30](https://github.com/tauten-dev/tauten/issues/30) with its trigger.
- **Bind a claim to exactly what Lean reports its proofs use**, in place of
  the scanner. It is the smallest set, but it describes the proofs at the
  recorded commit; whether a proof still elaborates the same way when an
  unused declaration changes is not something tauten can show. Kept as the
  control, not as the binding. Recorded in #30.
- **A declaration-level cone for exact-set mutants.** Finer than modules,
  with the same unprovable premise as the previous item. The module cone is
  complete by the language's own rule.
- **A verdict cache keyed by the cone** (#76, item 3). A new trust and
  format contract; #76 keeps it behind its measurement.
- **Trust a tool identity the gate does not report** (bind only the pin
  text). It leaves a re-pushed tag unseen at ship level, which is what #91
  asks to close.
- **Do nothing for #92** (the issue's no-fit exit). It applies per mutant
  wherever the conditions above fail, so the fallback is built in.

## Evidence and tests

- **Provenance:** a full run and a ship run recorded for one commit differ
  only in provenance fields; changing provenance re-runs 0 mutants; a
  version 2 record loads, and `--require-level` reports it unknown and
  exits 1; `--check-record` leaves the record byte-identical and starts no
  process (asserted by a gate command that fails if it is run).
- **Bindings**, in `crates/cargo-tauten/tests/ship.rs`, each under the #83
  projection (ship equals full per claim and per mutant): an edited gate
  script; a `[gate] code` file; a changed reported identity (the gate is
  stopped, the record unchanged); a gate that reports no identity; a proof
  file edit outside a mutant's cone (carried) and inside it (re-run); a
  proof file that newly imports a changed translation file; an audit file
  that imports everything, with and without `mutant_roots`; an unresolved
  import; a `rebuilt` file outside the cone.
- **Mention rule:** the existing tests (a mentioned declaration is an
  input; nested namespaces stay unbound); one fixture per rule 1 to 5; the
  completeness control on tauten's own 65 claims and on a pinned copy of
  Writfold's, with zero misses required before the narrowed rule ships;
  the measured mean of `lean:` keys per claim before and after, on both.
  The golden inputs are re-blessed once, deliberately.
- **Generated edits:** the ship-versus-full trial of
  [#112](https://github.com/tauten-dev/tauten/issues/112) run with the
  narrowed planner, with two planted faults added behind its test switch:
  the mention rule without rule 4, and a cone that omits downward imports.
  Both must be found.
- Quality, unit, the scanner mutation gate and the full proofs gate.

## Rollout

One release, 0.6.0. Steps 1 to 3 only add inputs; steps 4 and 5 narrow.

1. Kernel `provenance::meets`, theorems and mutants through the proofs
   gate.
2. Record version 3, the provenance writer, `--check-record` (#85).
3. Gate code and tool identity: `proofs:` and `gate:` at ship level, the
   `tool` line in the template and in tauten's own gate, the stop on moved
   tools (#91).
4. The narrowed mention rule with its `uses` control (#94). Not before the
   trial of #112 is on `main` and passes with it, or #112's no-fit is
   recorded; in that case the examples in `ship.rs` and the control are the
   evidence, and the decision log says so.
5. The import cone for exact-set mutants and `[gate] mutants` (#92), under
   the same condition. **No-fit exit:** if the cone cannot be shown
   complete on a real split translation (the `rebuilt` control reports a
   file outside it on a pinned copy of Writfold's), the binding stays
   "every Lean file" and #92 closes with that measurement.
6. After the release: #76 measures Lake's own selective rebuild on a split
   translation, on the binding this RFC defines. It never holds the tag.

## Unresolved questions

1. **Owner:** does a result resumed from an interrupted run (#98) count as
   observed for `--require-level full`? Default: no, it is `carried`. The
   rule is "observed by this run on this commit"; a release that needs
   full level runs it uninterrupted, which is what tauten's own
   `release.yml` does.
2. **Owner:** a gate that reports no tool identity: no ship reuse, or reuse
   under a named assumption that the tree pins the tools? Default: no
   reuse. It is the sound-first choice the owner made for unbound mutant
   definitions (#80), and the fix is one printed line.
3. **Owner:** when the reported tools moved, stop and ask for a full run,
   or continue by re-running the carried mutants in a second gate
   invocation? Default: stop. It is rare, the message is exact, and a
   second invocation would be new control flow to get wrong.
4. **Owner:** does `proofs export` carry provenance to dependents?
   Default: no. A shipped record stays version 1; `badge::inherit` reads
   the badge only.
5. **Owner:** should `check` fail on a record that does not meet a level?
   Default: no. `check` keeps deciding freshness and conservation;
   the level is a release question a project asks with `--check-record`.
6. **Owner:** should tauten split its own translation per module so that
   part 4 helps its own gate? Default: not in this RFC. #76 measures the
   gain first, on a pinned stock project.

## Decision log

- 2026-11-30: drafted from #85, #91, #94 and #92, the 0.2.1 grooming (gaps A and B) and the adoption review.
- 2026-11-30: accepted by the owner, who delegated the open questions to the defaults stated below: (1) a resumed result is `carried`; (2) no reuse without a reported tool identity; (3) stop the gate when the tools moved; (4) `export` stays version 1; (5) `check` does not judge the level; (6) no split of tauten's own translation in this RFC.
- 2026-11-30: implementation steps 1 to 3 (branch `feat/060-provenance`; #85, #91). Steps 4 and 5 (#94, #92) are not started and still wait for #112's trial on `main`.
  - Step 1, kernel `provenance::meets` with two loop helpers (`all_observed`, `none_unknown`); `Provenance.lean` proves `meets_spec` (the model), `meets_full_iff`, `meets_ship_iff`, `unknown_level_never_meets`, `carried_never_full`, `full_implies_ship` and `meets_examples`. Measured with `cargo tauten proofs try`: each of the five mutants breaks `meets_spec`, `meets_full_iff`, `meets_ship_iff`, `unknown_level_never_meets`, `carried_never_full` and `full_implies_ship` (and nothing else, `meets_examples` is stated over the model and does not break). That differs from the predictions above, which named the theorem each mutant must break at minimum: every theorem is proved through `meets_spec`, and a mutated helper or branch breaks it, so the dependents break with it. Expected = measured in `proofs/mutants.py` (`PROVENANCE_ALL`); the claim lists all five mutants.
  - Step 2, the record writes `tool`, `level`, and per result `source` and `observed_at`. `tool.revision` comes from a `build.rs` that reads `git rev-parse` only when built from the tauten repository's own checkout. `level` is the level the run was requested at; a ship run that fell back to the full gate is still written `ship` (conservative: it cannot meet `--require-level full`, and every result is `observed`). Reading: versions 1 to 3; a version below 3 that carries provenance keys is refused, as version 1 with `check_inputs` is. `--check-record` has four controls without `--require-level` and five with it, all `Expect::Pass`, through `control::admit`; "record present" refuses early (exit 1) when there is no record or it is a pending merge record. Provenance enters no fingerprint.
  - Step 3, ship-level inputs gain `proofs:<path>` (the support files `check` already binds, minus `proofs/mutants.py`, which is bound per mutant) and `gate:<path>` per `[gate] code` entry (an entry that names nothing or leaves the workspace is `unbound:gate:<entry>`). `GateConfig`'s `Debug` text, which is an input of every claim, prints `code` only when set, so a project without it keeps its `toolchain` and `gate` inputs and the first stale reason is the missing tool identity. Tool identity is compared when the gate's `tools` stage reports (a gate with no `tools` stage is compared at the end): the plan's carried results name the recorded tool sets, `binding::fresh` compares each with the reported tools, and a difference stops the gate (SIGTERM, then kill after ten seconds) and exits 1 with the record untouched. A previous claim with no `tool:` input is stale with the reason `unbound input unbound:tools`, which names the line to print. Results of an interrupted run (#98) record the tools the gate reported, are admitted only when there are some, and are discarded (side file removed) when the next run's tools differ, so a full run after a stop starts clean.
  - Stock scripts: `proofs/run.sh` (and the template's) resolves the image ID and passes it through Compose as `TAUTEN_PROOFS_IMAGE_ID`; the gate prints it and the versions of Lean, Charon and Aeneas as `tool` lines before the `tools` stage. The ID is printed by the gate, not by `run.sh`, so that commands which use `run.sh`'s standard output (`refresh.sh`) are not corrupted. tauten's own `claims.toml` has `code = ["compose.proofs.yaml"]`.
  - Not measured here: the gate line against the real image beyond the tool versions (the `tool` lines were printed in the pinned image; the full gate was not run, by instruction). `proofs/claims.json` is stale until the integrator's full gate runs (TAU-R003 on all claims is expected).

- 2026-11-30: implementation steps 4 and 5 (branch `feat/060-narrow`, on `main` at 37b9baa with #112's trial and steps 1 to 3; #94, #92). `implementation` stays `in-progress` until they are gated on `main`; #76 is not in this change.
  - Step 4, the mention rule (#94). `crates/tauten-check/src/proofs/mention.rs` lexes a proof file (comments, plain strings and character literals removed; names with a leading `.` kept as such; the namespaces an `open` or `namespace` brings into scope with their dotted prefixes) and `Index::mentioned_in` applies rules 1 to 4 as written, with these readings: rule 3 asks whether the dropped prefix `P` equals a name in scope or a name in scope ends with `.P` (a declaration's name omits the crate's namespace); rule 4 is taken for a dotted name whose first part is not a first component of a namespace of the translation (the crate's `namespace` lines and the namespaces of declared names; a local variable named like one is read as the namespace, which the `uses` control is for) and for a name after a bare `.`, and binds every declaration that any dotted suffix of the name past its first part is a suffix of. Rule 5 keeps the old rule (`references` over the raw text) for a file that has `export`, `renaming`, `notation`, `notation3`, `macro`, `macro_rules`, `syntax`, `elab`, `elab_rules`, `infix`, `infixl`, `infixr`, `prefix`, `postfix` or `declare_syntax_cat` as a word of its code, an interpolated or raw string, a comment or string left open, an `open` continued on an indented next line, or when a proof file it imports (transitively) has one. **Refinement of rule 5:** a `syntax ... : attr` command does not broaden: it names an attribute, and the vendored `Proofs/TautenAssumption.lean` that every stock project imports declares one, so without the exception no stock file would have been narrowed. The control: the audit prints `USES <theorem>: [...]` (the extracted constants in the closure of the checked proof term, followed through definitions and theorems of `Extracted` and of the proof library); the gate reports `{"theorem", "uses"}`; on each recording run `Index::unbound_uses` maps each used constant to its declaration (the name without the crate namespace, or the declaration a constructor, projection or recursor belongs to; a constant that is no extracted declaration is not reported) and asks the proved `registry::conserves(used, bound, &[])`. A miss is a warning, and the claim's recorded inputs get `unbound:uses:<declaration>`, an input no current set has: `binding::fresh` finds the claim stale (`extra_key_never_fresh`) on every later run until the scanner binds it. Recorded-only keys are not in `check_inputs`, so `check` is not affected. The template's `Audit.lean` was built and run in the pinned proofs image (`ghcr.io/tauten-dev/proofs-toolchain:lean-4.35.0-aeneas-c5eb4a2-charon-8cae8fd`, `lake build Extracted Proofs Audit` on `fixtures/proofs-subsume`, a copy under a private Compose project that was removed afterwards: 16 theorems audited, `USES` printed for each, build completed). Its real report for the fixture's theorems (with auxiliary constants such as `_proof_1` and `match_1`, and `copy_all_total` using `first_or_zero._proof_1`) is a test (`the_real_audit_report_of_the_fixture_is_fully_bound`): the scanner binds all of it. tauten's own `proofs/Audit.lean` carries the same functions (with `Tauten` for `Proofs`) and was **not** built here (it needs the full `Tauten` library); the integrator's full gate is its first build. The control on tauten's 75 claims and on Writfold's is therefore **not yet measured**: it needs those builds. Zero misses is required before the narrowed rule is called complete there; the first full gate with this change prints any miss as a warning and the record carries it.
  - Step 5, the import cone (#92). The gate's `changed` is recorded per mutant result (`MutantResult.changed`, absent when not reported); `[gate] mutant_roots` and `[gate] mutants` are read (and enter the `toolchain` and `gate` inputs only when set, so a project without them keeps its inputs). `Graph::cone` follows the RFC's definitions: `built` is what `mutant_roots` import (every file without the key), `affected` the files of `built` that import a changed file, directly or not, and hold more than imports, plus the changed files; the cone adds what they import; `exact:<M>` fingerprints the paths and bytes of the cone, with every file's own print computed once. A file holds only imports when, after comments, every line is `import`, `public/private/meta import`, `module` or `prelude`. Imports are read from the comment-stripped code (a doc comment showing `import <Library>.X` once made an unrelated file unresolved). Fallbacks to every Lean file, per mutant: no `changed`; a changed or root file that does not exist; an import that is neither a project file, nor Lean's own (`Init`, `Std`, `Lean`, `Lake`), nor a package of `lake-manifest.json` or a `[[require]]` of `lakefile.toml` (compared case-insensitively on the module's first part). **Order and record:** the plan reads `changed` from the previous record; after the gate the inputs are recomputed (`finalize`) from the results recorded (observed or carried), so `exact:` is what the next plan and `check` compute; `check`'s `current_check_inputs` reads the committed record's `changed` too, or its freshness would have disagreed with a record made under a cone. `rebuilt` (optional) is checked by `Index::outside_cone` through `registry::conserves`; **deviation from the text:** a rebuilt file that holds only imports (an aggregator such as `Proofs.lean`, which Lake does rebuild when a file it imports changes) is not counted as outside, since the cone omits such files by definition. A mutant with a file outside is warned about, its `changed` is dropped from the record and the claim records `unbound:exact:<M>`, so it is re-run on every ship run (as the RFC says: unbound). `[gate] mutants`: a mutant defined nowhere else is bound to the bytes of every file under the entries; entries that name nothing leave it unbound. The ship output says, per exact mutant, how many Lean files it is bound to and what it changed. The stock template gate reports `changed` (the files whose bytes differ under the mutant) and sets `mutant_roots = ["Proofs.lean"]`; it does not report `rebuilt`, because its mutant stage builds every module of a scratch copy. tauten's own gate (`mutants.py`) reports neither, so its exact mutants keep the every-file binding (its translation is two files imported by every proof module anyway; owner question 6).
  - The #112 trial (the regression oracle). The generator now has translation files that import each other (derived from the call graph), claim proof files that import a subset of them and an earlier claim's proof file, bare, qualified, field and decoy mentions, an unrelated file imported by the translation or not, built or not by the aggregator `Proofs.lean`, and an audit file that imports everything; edits for each. The stand-in gate's truth for an exact mutant is the text of the cone the model itself computes from its structure (not read from the rendered imports), and for every mutant the closures of the declarations the proof file mentions. `mutant_roots` is set. Planted beside #79 and #80, in the copy only: the mention rule without field notation and a cone without downward imports. Measured: the shipped planner passes 60 cases (21 rejected as no-op edits); the four planted defects are found in 5, 3, 5 and 4 cases and reduced to reproducers of 13, 19, 13 and 16 lines with one edit each; the whole trial takes about 86 seconds on the host (3 build jobs, niced), inside the five-minute budget. The first run did not find the field-notation plant in 60 cases (the generator rarely changed the body of a helper that is only mentioned as `x.h`); a targeted edit (`body-of-mention`) and a bias to field mentions fixed it, and a fixed example (`a_field_mention_is_what_the_planted_narrowing_misses`) replays it regardless of the campaign.
  - Measurement on a real split translation. Writfold (read-only, HEAD df4a4629, `git archive` into scratch): 247 claims, 44 modules under `Extracted/WritfoldCore/`, 72 other Lean files, `Writfold.lean` as the aggregator of its proof modules. Mean `lean:` inputs per claim: 341.6 before, 183.1 after (median 416 to 201, max 531 to 398); tauten's own 75 claims: 185.0 to 112.4. The cone, with `changed` taken to be the module named like each mutated Rust file (Writfold's gate does not report it): 357 of 415 (claim, mutant) pairs map; the cone is a mean of 57.6 of 116 Lean files (median 64, min 2, max 98; 24 distinct cones), and 114 of 116 for every mutant when `mutant_roots` is not set. No import in `built` was unresolved. **The no-fit exit was not exercised and not triggered.** Its test is the `rebuilt` control on a pinned copy of Writfold's: that needs a real Lake build of the copy (Lean with Mathlib and Aeneas's library, in the proofs image), which was not run here, and Writfold's gate prints neither `changed` nor `rebuilt` yet, so nothing in Writfold's own record depends on the cone today. What stands is this: the cone is the import graph's own rule; the binding falls back per mutant when a gate reports nothing; the stock template reports `changed` and the trial exercises the cone. The completeness of the cone on Writfold's layout remains to be shown by `rebuilt` once its gate reports it (a follow-up for #76's measurement); if it reports a file outside the cone, the owner's no-fit exit applies. This is stated so that #92 is not closed on a claim of completeness this change did not measure.
  - The scanner mutation gate (`scripts/gate`) now covers `mention.rs` and the new functions of `inputs.rs` (the import graph and cone, the mention rule, `unbound_uses`, `outside_cone`). Measured locally with `cargo mutants` (lib tests of `proofs::` only, to be quick; the gate runs the whole suite): `mention.rs` 74 mutants, 70 caught, 4 unviable, 0 missed; `inputs.rs` (62 mutants of those functions) all caught. The first runs showed 4 survivors and 4 timeouts in `mention.rs` and 8 survivors and 1 timeout in `inputs.rs`: the timeouts were loops a mutation stops from advancing, which now advance by construction (`end.max(next)`, `len.max(1)`, a fixpoint of bounded passes); the survivors each got a test (single dashes and slashes, primes against character literals, `only_imports` cases, cone size, a qualified name that is not field notation, a narrow import).
  - Gates run on this branch (host, niced): `cargo fmt --all --check`, `cargo clippy --locked --workspace --all-targets` (clean), rustdoc with `-D warnings` (clean), `cargo test --locked --workspace` (all pass), the playground's fmt, tests (trial 100 s on a loaded host) and its `cargo tauten check` (0 errors, 0 warnings), and `cargo tauten check` on tauten (one error: TAU-R003, `proofs/claims.json` stale for 75 of 75, expected since claimed Lean inputs changed; the warnings are those of `main`). Not run: `proofs/mutants.py` and the full proofs gate (the integrator's, which is also the first build of tauten's own `Audit.lean` with `USES`, and the first completeness control on tauten's 75 claims); `docker compose run --rm gate`; the `rebuilt` control on Writfold.
- 2026-11-30: first full gate with the `uses` control (merge d31bef9, 75 of 75 proved). It reported 78 misses on 31 claims, all through Lean auxiliaries that are shared between definitions: `registry.kept._proof_1`, `registry.kept_loop.match_1`, `registry.kept_loop.body._proof_3`, `compiler.applies.match_1`, `control.member_loop.body.match_1`, `ratchet.count_at._proof_3`/`match_1`, `campaign.calibrated_loop.body.match_1` and `badge.rank._proof_6` to `_proof_8`. For example, `contains_bytes_spec` uses `registry.kept_loop.match_1` because Lean reuses a structurally identical matcher instead of making one for `contains_bytes`. The meaning of an auxiliary is fixed by its own type, not by the source of the declaration it is named after, so the miss was a defect of the control, not of the scanner. The audit (tauten's and the template's) now follows auxiliaries (internal names and matchers) but does not report them; what they reach is still reported. The control is measured again by the next full gate. Zero misses there is the completeness evidence on tauten's 75 claims; Writfold's is still unmeasured.
- 2026-11-30: steps 1 to 5 gated on `main` (d812714: full gate at 8f4ae51, 75 of 75, 150 mutants, zero `uses` misses; commit gate passed). `implementation: complete`. Open follow-ups, measured under #76 and not part of this RFC's implementation: the `uses` control and the `rebuilt` control on Writfold's real build, and the #92 no-fit exit if `rebuilt` reports a file outside a cone.
- 2026-12-05: **amended, accepted by the owner** ([#124](https://github.com/tauten-dev/tauten/issues/124), from Writfold): rule 4 is narrowed. Field notation binds a declaration `N.f` only when `N` is itself a declaration of the translation (a type), or when the dotted suffix spells the whole name; a prefix that is only a namespace (a Rust module path such as `gate.input`) cannot be reached by `x.f`, since Lean resolves `x.f` through the head of `x`'s type. The residual assumption is rule 4's own (a proof file that declares, inside the crate's namespace, a type named like a module path), and the `uses` control still catches any miss. Writfold measured the narrowed rule with an exact replica of the 0.6.0 binding: 0 unbound declarations under the `uses` control (dev.66 and dev.70 trees), mean `lean:` inputs per claim 179.5 to 109.9, and `lean:`-driven re-runs from dev.67 to dev.68 476 to 4. The trial's generated translation and `ship.rs` now declare `helpers` as a type for their field mentions, and both test a field mention through a namespace that binds nothing; the planted field-notation defect is still found.
