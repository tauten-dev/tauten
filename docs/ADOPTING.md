# Adopting tauten

Four routes. Each stands on its own: an advisory trial is a complete
outcome, not an unfinished migration, and reusing one Lean module does not
require the CLI or any Rust crate. None of them replaces a check a project
already runs.

| Route | What changes in the repository | Exit code used by |
|---|---|---|
| [Advisory trial](#advisory-trial) | nothing | a person reading the result |
| [Opt-in CI check](#opt-in-ci-check) | tiers and a reviewed baseline, committed | CI, as a required check |
| [Lean module only](#lean-module-only) | one vendored `.lean` file, its license and a checksum file | the project's own proof gate |
| [One kernel crate](#one-kernel-crate) | a tier for that crate, and a baseline for it if it has findings | a person, or a CI step scoped to that crate |

## Advisory trial

Run the structural checks once on a disposable checkout, with the tiers
given on the command line. Use the exact released CLI and the Rust
toolchain it is built for (`rust-version` in the workspace `Cargo.toml`).

```console
$ rustup toolchain install 1.98.0 --profile minimal --component clippy
$ cargo +1.98.0 install --locked --version 0.2.2 cargo-tauten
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
  $ V=0.2.2; URL=https://github.com/tauten-dev/tauten/releases/download/v$V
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

## Lean module only

A Lean project that already builds against Aeneas can reuse
`Tauten.Machine` (reachability, invariants, worlds and discharge for step
machines) without the CLI or any Rust crate. Vendor one file at a pinned
commit, with tauten's license, and check both against a committed checksum
file. Fetching happens once, when the pin changes; the proof build itself
needs no network.

```console
$ TAUTEN=370e7050f2adaba1e0a1c7351ab686d5f1238c47   # tauten 0.2.0
$ RAW=https://raw.githubusercontent.com/tauten-dev/tauten/$TAUTEN
$ curl -fsSLo Proofs/TautenMachine.lean $RAW/crates/cargo-tauten/templates/proofs/Proofs/TautenMachine.lean
$ curl -fsSLo Proofs/TautenMachine.LICENSE $RAW/LICENSE
$ sha256sum -c TAUTEN.sha256
Proofs/TautenMachine.lean: OK
Proofs/TautenMachine.LICENSE: OK
```

`TAUTEN.sha256`, committed with the two files:

```text
73a648f123876f2c3ae43610ddeac683061906d26b8ccc3b6cd297743bbe07f3  Proofs/TautenMachine.lean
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

- **Pin.** The file exists from tauten 0.2.2. Until a release carries it,
  set `TAUTEN` to the commit on `main` that added it (to be filled in when
  #90 lands; the checksum above is of the file as committed).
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

## One kernel crate

For a workspace with one proved `no_std` kernel crate and a large remainder
that is not ready for tiers: check that crate, with the workspace's own lint
tables and profiles, and nothing else.

```console
$ cargo tauten check --package my-kernel --assume-tier my-kernel=kernel
...
3 error(s), 0 warning(s)
not run (package selection): TAU-H001, TAU-T001, TAU-T002; 7 other crate(s)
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
