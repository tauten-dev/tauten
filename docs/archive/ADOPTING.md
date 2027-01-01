# Adopting tauten

> **Archived.** Describes adopting tauten 0.x. For 2.x see [ADOPTING-2.0.md](../ADOPTING-2.0.md). Kept for the record ([index](README.md)).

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
$ cargo +1.98.0 install --locked --version 0.12.0 cargo-tauten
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
  $ V=0.12.0; URL=https://github.com/tauten-dev/tauten/releases/download/v$V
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

## One image

`ghcr.io/tauten-dev/tauten:0.12.0` includes Lean, Aeneas, Charon and the
prebuilt Lean dependencies. `:0.12.0-lite` omits them. Both contain stable
Rust with Clippy and rustfmt, cargo-deny, cargo-mutants, cargo-tauten, Kani
with its nightly compiler and CBMC, and TLC with Java. Keep loom in the
project's `Cargo.lock`. The [lock](https://github.com/tauten-dev/tauten/blob/v0.12.0/docker/tools.lock.toml) is also in
`/etc/tauten/tools.lock.toml`. For an extra project tool:

```dockerfile
FROM ghcr.io/tauten-dev/tauten:0.12.0-lite@sha256:<lite digest>
COPY --chmod=755 my-tool /usr/local/bin/my-tool
```

Pin the resulting project image below. For a proof project, start from full
and set `PROOFS_IMAGE` for the host proof runner too. Keep the proof tools
and their identity label intact. Taking the new template replaces the old
`proofs-image` key with `proofs-toolchain` and requires one recalibration.

Pin the tags **and their own registry digests** (replace each placeholder with
its 64 hex digits from `docker buildx imagetools inspect`). A tag alone is
accepted with a warning because a registry tag can move. Without the keys,
the CLI uses its own version tag. For an additional dependency, use the same
`tag@sha256:…` reference in `FROM` and add a layer in your own Dockerfile.

```toml
[workspace.metadata.tauten]
image = "ghcr.io/tauten-dev/tauten:0.12.0@sha256:<full digest>"
image-lite = "ghcr.io/tauten-dev/tauten:0.12.0-lite@sha256:<lite digest>"
```

```console
$ cargo tauten tools run -- cargo tauten tools --format json
$ cargo tauten tools run --lite --offline --cpus 2 --memory 4g -- cargo tauten tools --require bounded
```

`tools` reports installed versions against the CLI's compiled lock. Use
`--require proofs|bounded|mutants` to narrow the probes. A full inventory
includes the Ubuntu release, not the legacy builder-only `rust-image`.
The proof base is the reported ID; TLC uses the jar SHA-256 because the
checker banner and distribution have different versions. JSON is one object
per tool: `tool`, `pinned`, `found` (version or report; null when missing),
`status` (`ok`, `differs`, `missing`). Exit 0 for a match, 1 for missing or
mismatched requirements, 2 when no tool answered. This is not a check of
project code.

`tools run` uses Linux, Docker, `nice -n 19` and idle I/O priority on host
and in container. The checkout is read-only at `/workspace`, as the invoking
UID/GID. Output under `/tmp` does not persist. Defaults: at most one quarter
of `nproc` (minimum one; `--cpus` or `TAUTEN_CPUS` can lower it), 8 GiB,
no swap, 1024 PIDs, CPU shares 512. `--offline` disables pulls and container
networking. One user-wide advisory lock in `$XDG_RUNTIME_DIR` (fallback
`/tmp`) serializes cooperating runs across checkouts. It cannot exclude a
job started outside the runner. Check for those before starting. High load
(one-minute average above half of `nproc`) waits ten minutes before checking
again. `--no-wait` returns 2 on contention or high load. Docker startup
failures return 2; otherwise the command sets the exit status.

A Linux probe with `tools run --cpus 2 --offline --memory 512m` on the
pinned proof base saw `nproc=32` but `cpu.max=200000 100000` (two CPUs,
the quota read by the proof gate), `CARGO_BUILD_JOBS=2`, idle I/O, a
non-root UID and a read-only `/workspace`. Size concurrency from the
allowance, not `nproc` alone.

### Build measurements

[Pre-publication rehearsal, 2026-12-18](https://github.com/tauten-dev/tauten/actions/runs/50333788717/job/155316909722)
(`2a0b6a5`, linux/amd64, candidate CLI still at 0.10.1). These are sums of
uncompressed layer tar bytes and compressed manifest layer sizes for an empty
cache, not `docker image ls` disk usage or a timed registry pull.

| Target | Uncompressed bytes | Cold pull bytes |
|---|---:|---:|
| `full` | 17,958,070,784 | 5,456,488,229 |
| `lite` | 3,668,204,032 | 1,198,815,202 |

Cold upper stages including the lite OS and export took 685 s (one CPU,
6 GiB, excluding CLI compilation and the proof base). Both variants shared
the last four compressed layer digests; changing only the CLI changed only
the final digest. The no-network probes ran as the checkout owner. The
Kani harness (unwind 2) and TLC model (`Small.cfg`) each had a planted
failure. These are image smoke tests, not evidence about an adopter.

### Kani, loom and TLC by hand from the image

`check` recognizes `cfg(kani)`. Add `check-cfg = ["loom", "queue_loom"]`
to `[workspace.metadata.tauten]` to recognize those harness names too. This
only adds rustc `--check-cfg` declarations; it does not enable the branches,
exempt a file from source checks or relax a kernel rule. Keep tests behind
their cfg, and route every operation under test through the loom shim.

Try [the fixtures](https://github.com/tauten-dev/tauten/tree/v0.12.0/fixtures/tool-cfg) in a writable temporary copy. Start
from this repository's root, with the 0.12.0 CLI and lite image. The model
and code live in the same directory for this example. Run each positive and
then its control in turn. Save the following as `example.sh` at the root
and run `cargo tauten tools run --lite --cpus 1 -- sh /workspace/example.sh`.
Read both outputs of each pair; the script is a demonstration, not a gate,
and its last command deliberately exits 12.

```sh
cp -R /workspace/fixtures/tool-cfg /tmp/example && cd /tmp/example
cargo kani -p harness --harness fits --unwind 2
cargo kani -p harness --harness fits --unwind 2 --features fault

RUSTFLAGS='--cfg loom' LOOM_MAX_PREEMPTIONS=2 cargo test --locked -p queue --test count
RUSTFLAGS='--cfg loom' LOOM_MAX_PREEMPTIONS=2 cargo test --locked -p queue --test count --features fault

java -Xmx512m -cp "$TLA2TOOLS_JAR" tlc2.TLC -workers 1 -config Small.cfg Smoke
java -Xmx512m -cp "$TLA2TOOLS_JAR" tlc2.TLC -workers 1 -config Zero.cfg Smoke
```

[Observed in lite](https://github.com/tauten-dev/tauten/actions/runs/50592980705/job/156124277164):

| Bounded check | Positive output | Required negative output |
|---|---|---|
| Kani 0.68.0, unwind 2 | `VERIFICATION:- SUCCESSFUL` | ``Failed Checks: called `Option::unwrap()` on a `None` value`` |
| loom 0.7.3, preemptions 2 | `test two_completions ... ok` | `lost completion` |
| TLC 1.7.4, `Small.cfg`, 2 distinct states | `3 states generated, 2 distinct states found, 0 states left on queue.` | `Invariant Zero is violated.` (exit 12) |

Read this as **bounded: checked within the stated bounds**. A missing or
unrelated failure is not a successful control. A timeout, missing tool or
hit bound is incomplete. These are your own runs; the separate recording
command `cargo tauten bounded` is planned for 0.12.0 (loom in 0.13.0).
The image supplies Kani, its compiler and CBMC, not your dependency cache.
For `--offline`, prepare the locked dependencies with `cargo vendor --locked`
and use its source replacement config in the mounted workspace, or mount
your own populated Cargo registry in a project-specific runner. Use
`--memory 12g` for a larger harness if the host has room.

## When to run what

Start with the cheapest check that covers the edit. Make the **workspace**, not each member crate, the unit of release qualification. This is a suggested schedule, not a new CLI policy: a project chooses its required CI jobs. An advisory failure stays visible; dropping a required job means the candidate is **not qualified**. A skipped job is not an observed pass. Nor are a timeout, missing tool, stale record or empty required control inventory. An empty *finding list* from a completed check is different: its covered scope had no errors. See [the CLI exit codes above](#opt-in-ci-check), [control and coverage limits](../../proofs/TRUST.md), and [the baseline commands and qualification results](../measurements/gate-schedule/README.md).

| Check | When and for which inputs | Default use; what an incomplete run means | Reuse | Approximate wall cost (CI history unless noted) |
|---|---|---|---|---|
| `check` (`verify --level fast`) | Local and PR: Rust, manifests, baseline, records, pins. RC: whole adopted scope. | Block once the baseline is adopted; report during an advisory trial. A tool error isn't a clean check. | Rerun on the candidate; baseline entries are allowances, not passes. | Tauten built-workspace self-check: seconds (median 24 s); whole PR gate: tens of minutes. |
| `check --package NAME` | Local edit or PR touching selected crates | Block opted-in rules there; workspace rules reported not run. Not the workspace RC check. | Only the visited baseline entries are judged. | Gripsack runs both package selections inside `test` (typically minutes for the entire stage; no isolated lint timing). |
| `check --structure-only` | Local/PR on layout, manifests or source; may be combined with `--package` | Block the structural rules a project requires. No Clippy verdict. Strop's script specifically blocks TAU-T findings and unchecked crates. | Shares the baseline without retiring compiler-only entries. | Strop's two-workspace layer check: about one minute. |
| `proofs --level ship --plan` | Local, before ship; claim, proof, mutant or gate edit | Report. Exit 0 means a plan was computed, not a gate pass. A preflight refusal stops recording. | No gate, no write, no evidence to reuse. Reads the working tree. | No separate CI timer; don't charge it a proof run. |
| `proofs --level ship` | Before merging changed claim inputs, on a clean commit | Block when updating a required record. A missing stage/result is not a proof. | Carry eligible **proof-mutant** results only (below); recheck translation and proofs. No `try` means full gate. | Budget **hours** when ship needs full recalibration. The full proof jobs in releases [47529064443](https://github.com/tauten-dev/tauten/actions/runs/47529064443) and [47433797007](https://github.com/tauten-dev/tauten/actions/runs/47433797007) took about 2 h 42 min and 3 h 11 min. With reuse, the historical [D2 trial](STATUS.md) took 1–2 min for 0–1 reruns. |
| `proofs` (full) | Scheduled to check for drift; RC, or PR when proof-bearing source, macros, toolchain or gate change | Block publication where proofs are required. Demand a completed audit and every named calibration. | No carried kills at full level. | Hours: median ~2 h for Tauten's scheduled full proofs. Gripsack native proofs: tens of minutes. |
| `proofs --check-record --require-level full` | RC with a committed record; after changes that could stale it | Block if absent, stale, not conserved, unproved, below full, or with carried results. | Reads bound inputs; neither launches Lean nor proves that this SHA's CI ran. | Read-only; not separately timed in Actions. Tauten's ship-level refusal is not a qualification time. |
| Scenario campaign (`playground/scenarios`) | Local/PR when the runner, adapter or scenario target changes; scheduled for broader exploration | Block the project's required cases and planted controls. No cases, only rejects, timeout or missing tool: not a passing campaign. | A saved case can be replayed; it is not a pass on another target. Tested only. | Minutes: the whole scenario stage took ~2–3 min in the two sampled PRs containing it. |
| `cargo tauten mutants` | Local/PR: `--in-diff PATCH` for feedback; `--changed origin/main` for changed crates, including tests-only changes. Scheduled/RC: full, optionally `--shard 0/4` through `3/4`. | Line scans are advisory. Changed crates and full runs block on new survivors, excess counts or stale entries in completely covered crates. `not run` is not a clean verdict. | Separate worker targets; no reuse of kills. Not the mutants that calibrate Lean. | Tauten's [scanner selections](https://github.com/tauten-dev/tauten/blob/v0.12.0/scripts/gate): median 24 min (21–68 min). No whole-crate or shard cost inferred from that [calibration](../dry-runs/mutation-calibration-2026-12-09.md). |

### From a surviving mutant to a test

`cargo tauten init --write` creates an empty `tauten-mutants.json` without replacing a reviewed one. The command uses the tier already in each manifest: kernel is strict, core a ratchet, edge off unless it names paths (then ratchet). To override or narrow a crate:

```toml
[package.metadata.tauten]
tier = "edge"
mutants = "ratchet"
mutant-paths = ["crates/protocol/src/codec/**"] # workspace-relative cargo-mutants globs
mutant-test-args = ["--lib", "--test", "codec"] # Cargo args, not test executable args
mutant-test-gib = 4  # optional Linux per-test address-space cap; validate on the unmutated suite first
# mutant-timeout = 90  # seconds; otherwise use the passing baseline × 5 with cargo-mutants' minimum
```

1. Run `cargo tauten mutants -p PACKAGE --file PATH --print-entries`. Read the missed mutation and its file/function. Stdout is one JSON entry per key; summaries and diagnostics go to stderr. Exit 1 is a policy violation; 2 means the run could not supply a verdict. A missing tool or failing baseline is not an empty run.
2. Choose an input on which the original and mutated functions differ. Assert the **observable result**, not that the call completes. For example, asserting that the explicit workspace root's depth is `Some(0)` distinguishes the original Strop `deepest` from `return None`.
3. Re-run the file: the unmutated tests must pass and the named mutant should be caught. Run `cargo tauten mutants -p PACKAGE --record` over the whole configured scope to retire stale entries. Review the diff. A file- or line-filtered run cannot prune the list. For centrally baselining existing debt, `--record --allow-increase` is an explicit local, reviewed action, not a CI fix. A strict allowance needs `equivalent` or `timeout` and a reason; the tool cannot supply that justification.
4. A timeout isn't caught. A timeout or debt allowance spends **one shared count** on misses and timeouts; an equivalent allowance never accepts a timeout. A test that aborts under `prlimit --as` is caught like any other crash. `TAUTEN_MUTANTS_TEST_GIB` overrides a crate's cap (`0` disables it); no cap is assumed without configuration. Some suites reserve too much virtual memory for a useful cap.

Shards partition sorted selected **packages**, not mutant sites, so every shard can check staleness and counts for the packages it owns. Run every shard. Use `--file` to bisect one expensive package, not as a replacement for its full gate. Per-key counts catch a fixed key traded for a new key, but do not identify a swap between two sites with the same key. Use `ghcr.io/tauten-dev/tauten:<version>-lite`; `ghcr.io/tauten-dev/tools:<version>` is a compatibility alias for 0.11 and 0.12.

### What proof reuse binds

For the version 3 record: **check** below means crediting a claim at check time (`TAU-R003`), **ship** means carrying a previous proof-mutant result. Neither is a cache for `cargo tauten check` findings. Sources: [`check_inputs`, `gate_inputs`, `sources`, `ship_plan`](https://github.com/tauten-dev/tauten/blob/v0.12.0/crates/cargo-tauten/src/proofs.rs), [`claim_inputs`](https://github.com/tauten-dev/tauten/blob/v0.12.0/crates/tauten-check/src/proofs/inputs.rs), [extraction](https://github.com/tauten-dev/tauten/blob/v0.12.0/proofs/extract.sh), and [the trust conditions](../../proofs/TRUST.md#record-provenance-and-ship-bindings-85-91).

| Input | Check-time freshness | Ship reuse |
|---|---|---|
| Feature selection | Manifest declarations are bound; active build flags aren't. Not shown safe across configurations ([#138](https://github.com/tauten-dev/tauten/issues/138)). | Binds the translation reached and checks drift in the gate's configuration, not the flags of another binary (#138). |
| Target triple | Not a separate input. Not shown safe to transfer credit to a different target (#138). | Same limitation; a proof about a translation is not conformance of another target (#138). |
| `--package` | Not bound: it selects sites/crates to check, not how a claim was proved; omitted rules aren't clean. | Not a proof-run selection; the claims manifest determines scope. |
| Root `Cargo.lock` | Not generally bound; extraction copies it. Not shown safe after a resolved dependency changes (#138). | Not directly bound. Drift checks the newly extracted source; a carried calibration is not a test under a changed resolution (#138). |
| Rust toolchain | Pin file bound when present, not an out-of-band compiler override (#138). | Pin bound; unreported effective tools not covered (#138). |
| Tool identities | Not observed by a record reader. A changed pin can stale the record; a tag repointed in the registry cannot (#138). | Reported identities compared when the gate runs; no reported identity means no carry. Unreported tools still trusted (#138). |
| Lint baseline | Not bound, safely: the baseline is read and judged again; it is not a premise of a Lean claim. | Not a proof input. If a custom gate reads it, declare it as gate code. |
| `claims.toml` | Parsed claim entry and gate table bound, not comments or spent amendments. Conservation checked separately. | Same claim declaration required; gate table, reached translation, proof and mutant inputs bound. |
| Gate files | Support files under `proofs/`, the claim's ship inputs and declared external `[gate] code` bound. | Support files and declared gate code bound; mutant definitions per mutant. An unlisted file consumed by a custom gate is not shown safe in either column (#138). |

### Qualify, then publish

**Crates.io workspace.** Use [Tauten's release workflow](../../.github/workflows/release.yml) as a job graph. On the candidate commit, run `docker compose run --rm gate` once for the workspace and the reusable full proofs workflow once. `publish` needs both jobs to **succeed**, checks `git rev-parse HEAD` against `GITHUB_SHA`, then runs `scripts/publish` on a tag push only. `binary` also needs both gates; `github-release` needs both `binary` and `publish` and takes the artifact from this run. Do not add a status override such as `always()` to a publishing job. `workflow_dispatch` exercises the graph without issuing publishing credentials or pushing a tag. This does not change the [local tag policy](../../AGENTS.md#releases-and-pushing): the read-only check of the committed record and the ordinary gate permit tagging; the release workflow runs **full proofs on the tag** before publishing.

**Project-owned binary releases.** Freeze a clean candidate SHA, include the project's `cargo tauten check` scope in its existing test gate, and, for a project that records claims and requires full provenance, run `cargo tauten proofs --check-record --require-level full` before packaging. Keep the native proof gate. A fresh record may legitimately name an earlier commit: an unrelated README edit doesn't change a theorem. Require successful *qualification of this candidate*, not just a passing record check and not `claims.json.commit == HEAD` (committing the record itself changes HEAD).

- [Strop](https://github.com/stropdev/strop/blob/ef777130e9dd01459340cbc48e6faae5d98bce07/.github/scripts/release-local.sh): `sh .github/scripts/release-local.sh qualify VERSION` requires green CI for that SHA (including the structure check in both workspaces) and runs the native proof gate. No Tauten claim record at this pin: don't pretend to check one. `package VERSION` qualifies and checks the extracted bundle. Promote that **same digest- and commit-bound directory**; compare downloaded draft assets before making the release public. [Adopter issue](https://github.com/stropdev/strop/issues/545).
- [Gripsack](https://github.com/gripsack-dev/gripsack/blob/c4916bc4c1fd182f8df8cc4600d87c52401cd621/.ci/pilot.json): retain its selected-package checks in `python3 scripts/local_ci.py test`. Put a required full-record check in the frozen candidate before the package/smoke stages, not once per crate. `scripts/release.py` looks up qualification by candidate ID and checks the commit and hashes of the archived assets; don't rebuild on the publish path. This additional record check is a [proposal](https://github.com/gripsack-dev/gripsack/issues/752), not a description of its current pilot.

[Negative rehearsal transcripts and commands](../measurements/gate-schedule/README.md): in each kind of workspace a failing structural rule and a changed proof-gate input stopped a harmless publish marker. A third control changed only the SHA: the record remained fresh but the candidate comparison still refused. These are local rehearsals, not claims of having run GitHub Actions or published anything.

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
  `ghcr.io/tauten-dev/tauten:0.12.0`.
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
