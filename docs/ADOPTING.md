# Adopting tauten

Five routes. Each stands on its own: an advisory trial is a complete
outcome, not an unfinished migration, and reusing one Lean module does not
require the CLI or any Rust crate. None of them replaces a check a project
already runs.

| Route | What changes in the repository | Exit code used by |
|---|---|---|
| [Advisory trial](#advisory-trial) | nothing | a person reading the result |
| [Opt-in CI check](#opt-in-ci-check) | tiers and a reviewed baseline, committed | CI, as a required check |
| [Lean module only](#lean-module-only) | one vendored `.lean` file, its license and a checksum file | the project's own proof gate |
| [An existing proof gate](#an-existing-proof-gate-from-080) | `proofs/claims.toml` naming the gate, result lines the gate prints, a committed record | `cargo tauten check`, crediting proved kernel functions |
| [One kernel crate](#one-kernel-crate) | a tier for that crate, and a baseline for it if it has findings | a person, or a CI step scoped to that crate |

## Advisory trial

Run the structural checks once on a disposable checkout, with the tiers
given on the command line. Use the exact released CLI and the Rust
toolchain it is built for (`rust-version` in the workspace `Cargo.toml`).

```console
$ rustup toolchain install 1.98.0 --profile minimal --component clippy
$ cargo +1.98.0 install --locked --version 0.9.0 cargo-tauten
$ git clone --quiet . ../tauten-trial && cd ../tauten-trial   # disposable checkout
$ cargo +1.98.0 tauten init                                   # preview the tier plan; writes nothing
$ cargo +1.98.0 tauten check --structure-only --no-baseline \
    --assume-tier '*=core' --assume-tier app=edge --format json > ../tauten-trial.jsonl
$ echo $?
1
$ git status --short                                          # prints nothing
```

- **Trial tiers.** `init` without `--write` prints the tier it would give
  each crate and writes nothing. `--assume-tier` takes that plan without
  editing a manifest: `*=core` for every crate, then `<crate>=edge` for
  binaries and startup crates (`app` above is an example name).
- **Output.** `--format json` prints one finding per line. Keep the file
  outside the checkout.
- **Exit code.** 0: no error-level finding from the checks that ran. 1: at
  least one error-level finding under the assumed tiers; the code still
  builds and nothing is broken. 2: tauten itself could not run (for
  example, no `Cargo.toml`).
- **What did not run.** `--structure-only` skips the Clippy and rustc pass,
  so most rules decided by Clippy or rustc (`docs/RULES.md`, column
  "Decided by"), such as TAU-P001 (`unwrap`), TAU-N001 (arithmetic) and
  TAU-A001 (ambient authority), report nothing. `--no-baseline` ignores any
  baseline, so TAU-R001 does not run. No proof gate runs and nothing is
  translated (TAU-K004). Drop `--structure-only` to include Clippy; it then
  builds the workspace.
- **What stays the same.** No manifest, baseline, agent profile or proof
  record is written; `git status` stays empty.
- **Reading the result.** A finding is a place where the code departs from
  the profile for the assumed tier, not a defect, and the number of
  findings is not a defect count. On tauten's own benchmark, 0 of 120
  sampled findings were reachable defects (`docs/DISCIPLINE-PROPOSAL.md`).
- **TAU-H001.** Most workspaces report that release builds do not check
  integer overflow. Turning `overflow-checks` on makes an overflow in a
  release build panic instead of wrap: a decision about release behaviour
  for the project's owners, not a step of the trial.

## Opt-in CI check

Commit the tiers and a reviewed baseline, then make the full check a
required CI step. The baseline records today's error-level findings; CI
reports only new ones, and the baseline may only shrink.

```console
$ cargo +1.98.0 tauten init --write      # tiers, AGENTS.tauten.md, [profile.release] overflow-checks
$ git diff                               # review every tier; keep overflow-checks only as a decision
$ cargo +1.98.0 tauten baseline          # writes tauten-baseline.json; review it
$ git add -u && git add AGENTS.tauten.md tauten-baseline.json
$ git commit -m "tauten: tiers and reviewed baseline"
$ cargo +1.98.0 tauten check             # in CI: structure and Clippy, against the committed baseline
```

- **Prebuilt binary (from 0.2.2).** For a tools image that pins every tool
  as release bytes plus a SHA-256, each release tag carries a static
  `cargo-tauten` for x86_64 Linux and a `SHA256SUMS` file, built by the
  release workflow from the commit both gates passed on. Pin both digests
  and keep the matching Rust toolchain for Clippy; `cargo tauten --version`
  prints the version, commit and toolchain, and `check` prints a note when
  the active `clippy-driver` is from another Rust release.

  ```console
  $ V=0.9.0; URL=https://github.com/tauten-dev/tauten/releases/download/v$V
  $ curl -fsSLO $URL/SHA256SUMS
  $ curl -fsSLO $URL/cargo-tauten-$V-x86_64-unknown-linux-musl.tar.gz
  $ sha256sum -c --ignore-missing SHA256SUMS
  $ tar -xzf cargo-tauten-$V-x86_64-unknown-linux-musl.tar.gz && ./cargo-tauten tauten --version
  ```

- **Agent profile (from 0.3.0).** `AGENTS.tauten.md` starts with a line
  naming the cargo-tauten version that wrote it. `init --write` never
  overwrites an existing copy; `cargo tauten init --refresh-profile`
  rewrites that one file (and nothing else) after a version move. `check`
  warns with TAU-R004 when the committed copy is not the running CLI's
  profile, and says nothing when the file is absent.
- **Tiers.** `init --write` adds `[package.metadata.tauten] tier = ...` to
  each crate. Review each one; change any by hand.
- **Overflow checks.** `init --write` also adds `overflow-checks = true`
  under `[profile.release]`. If the project has not decided that, remove
  the line before recording the baseline; TAU-H001 is then recorded in the
  baseline like any other finding.
- **In CI.** Install the same CLI version and toolchain as above and run
  `cargo tauten check` (the same as `cargo tauten verify --level fast`).
  It exits 1 for a finding the baseline does not accept, and for a finding
  that was fixed while the baseline still accepts it (TAU-R001; shrink the
  baseline in the same change).
- **Partial runs share the baseline (from 0.8.0).** A run judges only the
  entries it could have matched: `--package` those of the named crates, and
  `--structure-only` those of tauten's structural pass (`"source":
  "tauten"`). The other entries are neither used nor reported stale, and
  `cargo tauten baseline` with the same flags rewrites only the entries it
  judged. So crates checked structurally and crates checked in full can
  share one `tauten-baseline.json`.
- **Never in CI.** Do not run `cargo tauten baseline` in CI, and never
  regenerate the baseline to make a check pass. Growing it needs
  `--allow-increase`, a reviewed local change.
- **A lint check, not a proof gate.** `cargo tauten check` runs no proof.
  A project with a proof gate keeps it as a separate step
  (`cargo tauten proofs`, or its own); passing the check says nothing about
  proofs.
- **What would a ship run do? (from 0.3.0).** `cargo tauten proofs --level
  ship --plan` prints, per claim, fresh or stale with the first input that
  moved; per mutant, run or reuse; the inputs that are never reused; and
  the refusals a real run would hit before the gate (TAU-R002, a pending
  merge record, a mutant site that no longer applies). It starts no gate
  and writes nothing, and reads the working tree (a real run gates a
  snapshot of `HEAD`). Exit 0: a plan was computed; 1: a real run would be
  refused; 2: tauten could not run.
- **Is the committed record good enough to release? (from 0.6.0).**
  `cargo tauten proofs --check-record --require-level full` reads
  `proofs/claims.json` without running the gate: is it present, conserved,
  fresh, proved, and made by a full-level run in which every mutant result
  was observed (none carried from an earlier run)? Exit 0 yes, 1 no (the
  output says which control and why), 2 tauten could not run. A record
  written before 0.6.0 does not say how it was made and fails
  `--require-level`; run `cargo tauten proofs` once to write a version 3
  record. At ship level, a gate that reports no tool identity is not reused
  across: have the gate print `TAUTEN-PROOFS {"tool": "<name>", "identity":
  "<id>"}` lines before its `tools` stage (the stock template does).
- **Finer ship reuse (from 0.6.0, #94, #92).** A bare name in a proof file
  binds a declaration only when its namespace is open there; a mutant whose
  kill needs an exact `direct` set is bound to the import cone of the files
  it changes instead of every Lean file, when the gate reports `changed`
  (the stock gate does) and `[gate] mutant_roots` names what the mutant stage
  builds. A split translation (one Lean module per Rust module, proofs that
  import only what they use) gains from it; a single translation file
  imported by every proof file does not. The ship output
  says how many Lean files each such mutant is bound to. If a proof depends
  on a declaration the scanner did not bind, the audit's `USES` report names
  it and the claim is re-run on every ship run: report it.
- **A stale proof record (TAU-R003).** With a recorded `proofs/claims.json`,
  `check` decides per claim whether the record is still about the current
  source, from named inputs (the claim's entry, the gate, the Rust source of
  its crate and the workspace crates it uses, the proofs it reaches, the
  gate's scripts), and not from one fingerprint of the crate. Editing a
  file under `tests/`, a comment in `claims.toml` or an `[[amend]]` stales
  nothing. When a claim is stale it says so once, as `TAU-R003` (an error),
  and the sites that are errors only for that reason are marked
  `owed_to: TAU-R003` in JSON output; they stay errors and the exit code is
  1. Run `cargo tauten proofs` on a clean commit and commit the record.
  `cargo tauten baseline` refuses to record owed sites. A record written
  before 0.3.0 (format version 1) is decided by one fingerprint per crate,
  as before; the next recording run writes version 2, which an older
  `cargo-tauten` refuses by name.

## Persisted shapes (from 0.4.0)

A release that changes the shape of a record written to a store that
outlives one run, and then cannot read the old stores, passes every test of
the new code. TAU-R005 asks the question at the change. It is opt-in: a
project that declares nothing sees nothing.

```toml
# root Cargo.toml
[[workspace.metadata.tauten.persisted]]
name  = "package-receipt"
items = ["crates/store/src/receipt.rs::PackageReceipt", "crates/store/src/wire.rs"]
codec = ["serde", "serde_json"]       # versions are taken from Cargo.lock
```

`path.rs::Item` (or `path.rs::module::Item`) names one item; a path alone
names every item in the file, which is the way to lock a hand-written codec
together with the types it encodes.

```console
$ cargo tauten persisted --record      # writes tauten-persisted.lock; commit it
$ cargo tauten check                   # TAU-R005 when a declared shape moved
$ cargo tauten persisted               # status; exit 1 unless every shape is current
$ cargo tauten persisted --accept package-receipt --disposition migrated \
      --reason "0.59 reads 0.58 receipts through upgrade_v3" \
      --evidence crates/store/tests/corpus.rs
```

- **A disposition is a decision, not a checkbox.** `identical` (the text
  changed, the bytes did not), `rewritten` (stores are rewritten by the new
  version before they are read), `migrated` (the new version reads old bytes
  through a migration) and, for an entry whose declaration was removed,
  `retired`. A reason is required; evidence is optional. tauten records it
  and shows it in the lock's diff; it does not check that it is true, and a
  test that decodes bytes written by the released version stays necessary.
- **What a change is.** Attributes except doc comments (so every `serde`
  attribute), generics, and each field or variant in order with its
  attributes, name and type. Visibility, comments and formatting are not
  part of it; neither is a function body in the same file, unless the whole
  file is declared. A new version of a listed codec package is a change.
- **What it does not see.** The definition of a type a field mentions (declare
  it too), items a macro generates, a hand-written `Serialize` impl in a file
  that is not declared whole, which `cfg` branch is active, and anything not
  declared. An item it cannot find or a file it cannot parse is a finding.
- **Never edit the lock by hand.** A fingerprint replaced without a recorded
  step is a finding. `--accept` is refused for an entry that did not change
  and `--record` is refused while any locked entry changed or disappeared.
- The rule is workspace scope: `check --package` lists it as not run.

## Closed dependency lists (from 0.7.0)

A crate in any tier may declare which packages outside the workspace it
depends on. `TAU-T003` then reports every other one. A crate that may not
depend on a package cannot call it, which is stronger than banning its
calls one by one.

```toml
[package.metadata.tauten]
tier = "core"
allowed-deps = ["toml", "sha2"]
```

- **What counts.** Normal and build dependencies, target-specific tables
  included, by the package's real name (a renamed dependency is reported by
  the name it was published under). Dev-dependencies, transitive
  dependencies, and a listed package's version, source and features are
  not checked (`cargo deny` decides sources). A workspace member is
  recognised by its path, not its name.
- **No list.** Outside the kernel, no rule (as before 0.7.0). A kernel
  crate with no list may depend on nothing outside the workspace, and a
  kernel crate may still spell its list `kernel-deps`.
- **Never silently clean.** A value that is not a list of strings, both
  keys in one manifest, or `kernel-deps` in a crate that is not `kernel` is
  one `TAU-T003` at the manifest, even for a crate with no dependency.
- **From 0.6.0.** Build-dependencies of a kernel crate are now counted:
  list them, or move them.

## Declared bans (from 0.7.0)

A workspace may ban more APIs in `kernel` and `core` than the profile does,
with its own reason. They are reported as `TAU-A000`.

```toml
# the workspace's root Cargo.toml
[[workspace.metadata.tauten.ban]]
path   = "tar::Archive::unpack"
tiers  = ["core"]
reason = "writes to an ambient path; iterate entries and write through the Fs port"
```

- **Schema.** `path`, `tiers` (`kernel` and/or `core`), `reason`, and
  `kind` (`method`, the default, `type` or `macro`). Add only: no level,
  and no way to remove a built-in ban.
- **Refused, exit 2.** An unknown key, kind or tier; `edge` (`TAU-A000`
  has no level there); an empty `path`, `tiers` or `reason`; the same path
  and kind twice; a path the profile already bans in that tier.
- **Each site** is an error with the workspace's reason as `why`; JSON
  output adds `"ban": "project"`. As for every `TAU-A000` ban, test targets
  are not checked, and in `core` a reasoned
  `#[expect(clippy::disallowed_methods, reason = "…")]` is an exception.
- **A path that does not resolve** in a crate that can see its crate is a
  `TAU-A000` error at the workspace manifest. A ban on a crate no `kernel`
  or `core` crate depends on is inert: nothing there can call it.
- **Prefer a closed dependency list** where it fits: leaving a package out
  of `allowed-deps` is decided by the proved kernel and does not depend on
  a list of calls staying complete as the dependency releases new ones.
- `cargo tauten explain TAU-A000`, run in the workspace, lists its bans.

**Authority inside one crate is not a boundary.** tauten does not confine
filesystem, network or process access to some modules of an edge crate:
an unlisted file can call a wrapper in a listed one, so the checker could
not hold the rule (#116, recorded in #30). Put the code that must not hold
authority, such as a CLI's commands, in a `core` crate that receives its
capabilities as parameters, and keep the binary crate to `main` and the
wiring. `TAU-T002` and `TAU-A001` then decide it, and `cargo tauten new`
scaffolds this layout.

## Lean module only

A Lean project that already builds against Aeneas can reuse
`Tauten.Machine` (reachability, invariants, worlds and discharge for step
machines; from 0.9.0 also crash restarts and quiet runs) without the CLI
or any Rust crate. A pin from an earlier release stays valid; move it to
get the newer lemmas. Vendor one file at a pinned commit, with tauten's
license, and check both against a committed checksum file. Fetching happens once, when the pin changes; the proof build itself
needs no network.

```console
$ TAUTEN=a1791a562da5044fa0eda82c92b7375287176e8c   # tauten 0.9.0
$ RAW=https://raw.githubusercontent.com/tauten-dev/tauten/$TAUTEN
$ curl -fsSLo Proofs/TautenMachine.lean $RAW/crates/cargo-tauten/templates/proofs/Proofs/TautenMachine.lean
$ curl -fsSLo Proofs/TautenMachine.LICENSE $RAW/LICENSE
$ sha256sum -c TAUTEN.sha256
Proofs/TautenMachine.lean: OK
Proofs/TautenMachine.LICENSE: OK
```

`TAUTEN.sha256`, committed with the two files:

```text
abcafb7dfc13e9292b584ae6742ef838823ecc077297916e443aec78ddd0abf1  Proofs/TautenMachine.lean
bb23cea06c1a4f205b5f6e2d4ecc5ff1c1ebf15829706f1fe366424d0919e9be  Proofs/TautenMachine.LICENSE
```

- **Requirements.** The module imports `Aeneas` and nothing else: Lean
  v4.35.0 with the Aeneas Lean library at nightly-2026.11.07-c5eb4a2 (and
  its mathlib), the versions in the public proofs image
  `ghcr.io/tauten-dev/proofs-toolchain:lean-4.35.0-aeneas-c5eb4a2-charon-8cae8fd`.
- **Placement.** `Proofs/` stands for the project's own library directory;
  import the file as `<Library>.TautenMachine`. Its declarations live in
  the namespace `Tauten.Machine`.
- **Keep the existing gate.** The vendored file is source the project's own
  build checks; keep the project's axiom audit and gate unchanged.
  tauten's own gate audits the same file (`proofs/Tauten/Machine.lean`)
  to Lean's three standard axioms.
- **Updating.** Change `TAUTEN` and the checksums together, in one reviewed
  change; run `sha256sum -c TAUTEN.sha256` in the gate if it should refuse
  an edited copy.

### Total-shape audit

The second reusable file is `Tauten.Total`: the check that says, per
extracted function, whether some theorem states it never fails for every
input (`TOTAL`) or the function is covered only under hypotheses (`SPEC`).
It is what the template's `Audit.lean` uses for its `TOTAL` lines, split out
so a project with its own gate can use it. Vendor it like `TautenMachine`
(the `TAUTEN` pin and `TAUTEN.sha256` are the same ones; add the file):

```console
$ curl -fsSLo Proofs/TautenTotal.lean $RAW/crates/cargo-tauten/templates/proofs/Proofs/TautenTotal.lean
$ sha256sum -c TAUTEN.sha256
Proofs/TautenTotal.lean: OK
```

```text
752d7b61f56d1097ae19b245d979fc94cdd78570f071cafc8d065a7a3b1d0c1c  Proofs/TautenTotal.lean
```

- **Pin.** The file exists from tauten 0.2.2; the `TAUTEN` pin above
  (the 0.2.2 release commit) carries both modules.
- **Requirements.** Imports `Lean` and `Aeneas` and nothing else (versions
  as for `Tauten.Machine`). Its declarations live in `Tauten.Total`.
- **The audited namespace is a parameter.** A library name, not an edit to
  the file: in any Lean file the gate builds,

  ```lean
  import <Library>.TautenTotal
  run_cmd Tauten.Total.report `<Library>
  ```

  prints one line per function that is the subject of a theorem of a module
  under `<Library>`: `TOTAL <f> (<theorem>)` when a theorem has the shape
  `forall x1 .. xn, f x1 .. xn ⦃ _ ⦄` with no proposition among the `xi`,
  otherwise `SPEC <f>`. It decides nothing; the gate reads the lines, for
  example to refuse a public function printed as `SPEC`. For a custom walk
  use `Tauten.Total.theoremsIn env <Library>`, `totalOver` and `subjectOf`
  on a theorem's type (what the template's `Audit.lean` does).

### Subsumption under the allocation bound

A function that grows a `Vec` cannot have a `total` theorem with no
hypothesis: the Aeneas model of `Vec::push` fails at `usize::MAX` elements.
`cargo tauten init --proofs` writes a third vendored file,
`Proofs/TautenAlloc.lean` (`Tauten.Alloc.SliceFits` and `VecFits`, tagged
`ALLOC.object-size`), imported by `Proofs.lean`. A `total` theorem whose
**only** hypotheses are instances of it, over the function's own input
collections, is credited as *subsumed under* that assumption:

```lean
theorem copy_all_total (values : Slice U32) (h : SliceFits 4 values) :
    copy_all values ⦃ _ => True ⦄
```

with `h.length_lt : values.length < Usize.max` to discharge the `push`
room (`SliceFits.length_lt`, `VecFits.length_lt`), and in `claims.toml`

```toml
assumes = ["ALLOC.object-size"]
witness = "Tauten.Alloc.satisfiable"
total = "Proofs.copy_all_total"
```

- **What it means.** For inputs that obey the bound, which Rust guarantees
  for every slice and `Vec` it can hand to the function, the translated
  function never fails: no arithmetic or indexing site panics. The findings
  are warnings, reported as `subsumed-under`, listed in JSON with
  `subsumed_under`, counted apart in the summary and in `cargo tauten
  obligations`, and never called proved.
- **What gets no credit.** A theorem with any other hypothesis (sortedness, a
  caller bound, a project's own assumption); a collection that is not one of
  the function's inputs (`SliceFits 4 (f x)`); a claim that declares another
  assumption beside `ALLOC.object-size`; a `TautenAlloc.lean` that is not
  byte-identical to the running CLI's (the library must be named `Proofs`,
  as in the template, since the file imports `Proofs.TautenAssumption`);
  a record that is stale (the sites are owed to TAU-R003).
- **The element size.** The numeral must be at most `size_of::<T>()` for the
  Rust element type on every target the project builds for. tauten does not
  check it; keep the compiler's check next to the function:

  ```rust
  const _: () = assert!(core::mem::size_of::<Interval>() >= 16);
  ```

- **Still possible.** A `push` can panic with a capacity overflow or abort on
  allocation failure; the Aeneas model includes neither, for this claim or
  any other.
- **Vendoring by hand.** The canonical file is
  `crates/tauten-check/lean/TautenAlloc.lean`; the audit shape (`TOTAL-UNDER`)
  is in `Proofs/TautenTotal.lean` (`Tauten.Total.totalUnder`) and the
  template `Audit.lean`. A gate that reads the audit lines passes `TOTAL-UNDER
  <theorem> <f> [IDs]` on as the `total` event with `"under": [IDs]`.

## An existing proof gate (from 0.8.0)

A project whose own gate is the gate of record (extraction, a drift check
against a committed translation, `lake build`, an axiom audit, mutants) can
keep that gate and still have `cargo tauten check` credit its proved kernel
functions: their TAU-N001 and TAU-P003 findings are subsumed, as with the
template's gate. Three changes, none of them to the gate's own checks.

1. **`proofs/claims.toml`** names the gate and one claim per proved
   function:

   ```toml
   version = 2

   [gate]
   command = ["sh", "proofs/gate.sh"]   # the existing gate, run from the workspace root
   crates = ["crates/own-kernel"]

   [[claim]]
   crate = "own-kernel"
   file = "crates/own-kernel/src/lib.rs"
   function = "half_pair"
   lean = "own_kernel.half_pair"
   theorems = ["Own.Kernel.half_pair_total", "Own.Kernel.half_pair_le"]
   total = "Own.Kernel.half_pair_total"
   subsumes = ["TAU-N001", "TAU-P003"]
   mutants = ["first-twice", "guard-off-by-one"]
   ```

   Credit is per function, never per module: a module key would credit
   functions no theorem names, and any function added to the module later.
   One claim covers every arithmetic and indexing site in its function.
   Mutants are `[[mutant]]` entries (tauten checks that each applies
   before the gate starts). If the gate defines them in its own file
   instead, list that file under `[gate] mutants = [...]`, so it is an
   input of the record.

2. **Result lines.** The gate prints them on stdout, one per line, as
   `TAUTEN-PROOFS <json>`. A line that is not printed is never a pass.

   | Line | Needed for |
   |---|---|
   | `{"stage": S, "status": "ok"}` for `tools`, `extract`, `drift`, `build`, `audit` | credit. Without one, every claim is `tool-missing`, `build-failed`, `drift` or `audit-failed`. |
   | `{"theorem": T, "status": "ok"}` for each claim theorem, once the audit passed it | credit |
   | `{"total": T, "function": L}` once the audit confirmed `T` has the total shape over `L` (`"under": [IDs]` for `TOTAL-UNDER`) | credit. [`Tauten.Total`](#total-shape-audit) prints the `TOTAL` lines a gate passes on. |
   | `{"mutant": M, "status": "killed", "broken": [T, ...]}` for each listed mutant | credit. It must break one of the claim's theorems. |
   | `{"tool": N, "identity": I}` before the `tools` stage | ship-level reuse only |
   | `{"theorem": T, "uses": [...]}`; `"changed": [...]` on a mutant line | ship-level reuse only (narrower bindings) |
   | `{"stage": "preflight", "status": "fail"}` first | optional: refuse a run whose mutants no longer apply, before anything else |

3. **The record.** `cargo tauten proofs` runs the gate and writes
   `proofs/claims.json`; commit it. While it is fresh, `cargo tauten check`
   reports the findings in each proved kernel function as `subsumed[...]`.
   After an edit to the crate or to `proofs/`, they are errors owed to
   TAU-R003 until the gate runs again. `cargo tauten proofs --check-record
   --require-level full` reads such a record like any other.

- **What tauten trusts.** The lines. tauten does not rerun Lean. The gate
  is the project's own reviewed code, and every file under `proofs/` (and
  under `[gate] code = [...]`) is an input of the record, so an edit to the
  gate makes the record stale.
- **What is lost without `[gate] try` and `[gate] extract`.** Nothing that
  check-time credit needs. Without `try`, `--level ship` runs the full gate
  (it says so), an interrupted run reruns every mutant, and `cargo tauten
  proofs try` and `draft` are unavailable. Without `extract`, `cargo tauten
  proofs extract` (is the kernel still translatable?) is unavailable. A
  project can stop at the three changes above on purpose.
- **Example.** `fixtures/own-gate`: a hand-written `proofs/gate.sh` that
  prints these lines (the fixture checks no proof; it tests tauten's side
  of the contract), tested by `crates/cargo-tauten/tests/own_gate.rs`.

## One kernel crate

For a workspace with one proved `no_std` kernel crate and a large remainder
that is not ready for tiers: check that crate, with the workspace's own lint
tables and profiles, and nothing else.

```console
$ cargo tauten check --package my-kernel --assume-tier my-kernel=kernel
...
3 error(s), 0 warning(s)
not run (package selection): TAU-H001, TAU-R005, TAU-T001, TAU-T002; 7 other crate(s)
```

- **Only the named crates** are scanned and linted (`-p` is passed to
  Clippy); the flag repeats. A tier is needed only for them (the manifest's
  `[package.metadata.tauten]`, or `--assume-tier`). `obligations` and
  `baseline` take the same flag.
- **What did not run is said so.** Rules that need the whole workspace
  (every crate's tier, the dependency direction, the root manifest's
  overflow setting) are reported as not run, never as clean; the last line
  of `check` names them and the number of crates left out
  (`--format json` ends with `{"not_run":[...],"reason":"package selection","crates_not_run":N}`).
  Which rules these are is decided by the proved kernel
  (`tauten_check_kernel::rule::ran`).
- **Baselines** are matched only for the named crates; other crates'
  entries are neither used nor reported stale, and `baseline --package`
  writes only the named crates' entries and leaves the others untouched.
- **A gate built on it checks that crate, not the workspace.** A passing
  `cargo tauten check --package my-kernel` says nothing about the other
  crates, the tier of any crate it does not name, or the workspace rules
  above; say so wherever the gate is named.
