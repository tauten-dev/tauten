---
rfc: "2026-12-18-one-toolchain-image"
title: "One toolchain image, one pin lock, one way to run it"
status: accepted
implementation: in-progress
authors:
  - fable
created: 2026-12-18
updated: 2026-12-18
issue: "https://github.com/tauten-dev/tauten/issues/157"
milestone: "0.11.0"
supersedes: []
superseded_by: []
blocked_on: []
---

# RFC: One toolchain image, one pin lock, one way to run it

## Summary

Every tauten release publishes one image, `ghcr.io/tauten-dev/tauten:<version>`,
that holds every tool a tauten lane runs: Lean, Aeneas and Charon (the
proof gate), Kani with its CBMC, TLC, the stable Rust toolchain with
Clippy, cargo-deny and cargo-mutants, and `cargo-tauten` itself. loom is a
crate in the project's own lock file and needs nothing installed. A second
tag of the same build, `<version>-lite`, leaves out the proof toolchain for
lanes that do not need 20 GB.

Every pin lives in one file, `docker/tools.lock.toml`, with a checksum per
download. `cargo tauten tools` compares what is installed with that lock;
`cargo tauten tools run -- <command>` starts a command in the project's
pinned image under a CPU and memory allowance, one heavy job at a time.

The full image is built on top of the existing proofs toolchain image, and
the proof gate reports that base as its identity, so adding or bumping a
tool above it does not make any project re-run its proof mutants.

No verdict, rule, finding or record format changes.

## Motivation

The owner asked on 2026-12-18 for tauten to be the one place every project
gets its verification tools from, in a single image, starting with Kani
and loom for Writfold's harness
([writfold#471](https://github.com/writfold-dev/writfold/issues/471)). A
survey of the owner's repositories on that day found the same toolchain
rebuilt and re-pinned in each:

| What | Where it is duplicated |
|---|---|
| The proof toolchain (Lean v4.35.0, Aeneas `nightly-2026.11.07-c5eb4a2`, Charon `8cae8fd` on `nightly-2026-09-17`, mathlib `56a00585`, elan v4.2.4) | The pins are identical in tauten, Writfold, Strop, Gripsack, Cadence, Splicery, Weft and Rootle. Only Cadence and Strop's pull-request job pull `ghcr.io/tauten-dev/proofs-toolchain`. The others build it again from their own `proofs/Dockerfile` (Strop's and Gripsack's differ in comments and a crate name). The workstation holds about fifteen separate 19.8 GB copies |
| TLC (`tla2tools` 1.7.4, sha256 `936a2620…0e88`, Java 21) | Pinned separately in Writfold's tools image, Strop's `models/Dockerfile`, Gripsack's `model` stage, Cadence's gate image, Splicery, Weft and Rootle. Strop's file says: "If tauten's tools image ships TLC, use that one instead" |
| `cargo-tauten` | 0.9.1 in Writfold, Strop, Gripsack and Alder; 0.10.0 and 0.2.0 in two workflows of Cadence; 0.6.0 in Deburr. Current is 0.10.1 |
| cargo-mutants, cargo-deny | 27.1.0 by `cargo install` in a Strop workflow; cargo-deny unpinned through an action in Strop |
| Stale or dropped tools still installed | Writfold's 10.6 GB tools image carries Verus, Z3, TLAPS and Lean 4.21.0, none of which a gate uses |
| CPU caps, "one heavy job", run-as-user | Written into each project's compose file and agent instructions |

Why the tools were split into two images on 2026-12-09, and what this RFC
does about each reason:

- **Size.** The proofs image is 19.7 GB unpacked and 4.43 GB to pull; the
  tools image is 1.46 GB and 0.38 GB. A lint or mutation lane should not
  pay for Lean. Answer: the `-lite` tag.
- **Identity.** A ship-level proof run reuses mutant results only under
  the image ID its gate reported (#91). One more tool in that image would
  have cost every adopter a full recalibration: hours each (tauten's full
  proofs job: median 2 h on a hosted runner; Cadence 143.5 min; Writfold 96
  to 120 min; Strop's `proofs-record` 5 h 04 min). Answer: the base is
  kept and reported, below.

## Behaviour

```console
$ cargo tauten tools                       # each tool: pinned, found, ok | differs | missing
$ cargo tauten tools --format json
$ cargo tauten tools run -- cargo tauten verify --level full
$ cargo tauten tools run --lite --cpus 4 -- cargo tauten mutants --changed origin/main
```

```text
lean           4.35.0                       ok
aeneas         nightly-2026.11.07-c5eb4a2   ok
charon         8cae8fd (nightly-2026-09-17) ok
kani           0.68.0 (cbmc 6.11.0, nightly-2026-08-21)   ok
tlc            1.7.4 (java 21)              ok
rust           1.98.0                       ok
cargo-mutants  27.1.0                       ok
cargo-deny     0.21.0                       ok
cargo-tauten   0.11.0                       ok
proofs-toolchain  sha256:5c1fd168…          ok
```

`cargo tauten tools` exits 0 when every tool the lock names is present and
equal, 1 when one differs, 2 when it found none of them (it is not in an
image). `--require proofs|bounded|mutants` narrows the set to one lane's
tools, for the `-lite` image and for a project that installs tools itself.

`cargo tauten tools run`:

- takes the image from `[workspace.metadata.tauten] image`, which a project
  writes as a tag with its digest
  (`ghcr.io/tauten-dev/tauten:0.11.0@sha256:…`); without it, the tag of
  the running `cargo-tauten`'s own version. `--lite` selects `image-lite`
  or the `-lite` tag;
- mounts the checkout read-only at `/workspace` and runs as the invoking
  user (the logic of `docker/entry.sh`, #42);
- gives the container at most a quarter of the host's CPUs (`--cpus N`,
  `TAUTEN_CPUS` can lower that), a memory limit with no swap, a PID limit,
  and half the default CPU weight. Runs at nice 19 and idle I/O priority;
- holds an advisory lock for the duration, so a second `tools run` on the
  same host waits and says what it is waiting for (`--no-wait`: exit 2);
  checks `uptime` before starting, waiting ten minutes and checking again
  when the one-minute load exceeds half the host's CPU count;
- exits with the command's status, or 2 when Docker or the image is not
  there. A missing image is never a pass.

What an existing setup can notice (CHANGELOG): a new image name; one new
verb; the proofs template's `run.sh` and `compose.yaml` name the new image
and report `proofs-toolchain` instead of `proofs-image` (one recalibration
for a project that takes the new template; none after that until the
proof toolchain itself moves). `ghcr.io/tauten-dev/tools:<version>` keeps
being published, as the same image as `-lite`, for two releases.
`ghcr.io/tauten-dev/proofs-toolchain:<pins>` stays: it is the base.

## Proof obligations

None: no decision logic changes. `binding::fresh` compares tool
identities as before; what changes is which identity the stock gate
reports (below), and that is a trusted report today and stays one.
`proofs/TRUST.md` gains the paragraph under "What the identity covers".

## Design

### The lock: `docker/tools.lock.toml`

One table per tool: `name`, `version`, `url`, `sha256` of the download,
`license`, and what installs it. It covers the base image digests, rustup,
the stable Rust version, Charon's nightly and commit, elan, Lean, Aeneas,
the mathlib revision (by `proofs/lake-manifest.json`), the Kani bundle and
its nightly, the JRE package, `tla2tools.jar`, cargo-deny and
cargo-mutants. The Dockerfile takes each value as a build argument; a gate
test fails when an argument's default differs from the lock, and when
`proofs/TRUST.md`'s toolchain table names a pin the lock does not. The
lock is compiled into `cargo-tauten` and copied to
`/etc/tauten/tools.lock.toml` in the image.

Pins at 0.11.0, all checked on 2026-12-18:

| Tool | Pin | Download | Unpacked |
|---|---|---|---|
| Proof toolchain (base, unchanged) | `ghcr.io/tauten-dev/proofs-toolchain:lean-4.35.0-aeneas-c5eb4a2-charon-8cae8fd`, image `sha256:5c1fd168f399…` | 4.43 GB (12 layers, registry manifest) | 19.7 GB (`docker image ls`) |
| Kani | 0.68.0 (2026-09-16), bundle sha256 `32e2b484…7843d3`; CBMC 6.11.0, Kissat 4.0.1 inside it | 140 MB | 508 MB (measured from the archive) |
| Kani's compiler | `nightly-2026-08-21` with `rustc-dev`, `llvm-tools`, `rust-src` | about 0.55 GB (estimate) | about 1.7 GB (estimate: Charon's nightly with the same components is a 1.66 GB layer, 544 MB compressed) |
| TLC | `tla2tools.jar` 1.7.4, sha256 `936a2620…0e88`; OpenJDK 21 headless JRE | 2.3 MB + about 80 MB (estimate) | about 0.25 GB (estimate; Strop's and Gripsack's whole TLC images are 459 MB including their base) |
| Rust stable, Clippy, rustfmt | 1.98.0 | about 0.3 GB with the next row (the tools image is 0.38 GB in all) | 0.84 GB layer in `tools:0.10.1` |
| cargo-deny, cargo-mutants | 0.21.0, 27.1.0 | | 155 MB |
| `cargo-tauten` | the release | | 10 MB |

| Image | Unpacked | To pull |
|---|---|---|
| `tauten:<v>` | about 23 GB | about 5.5 GB; about 3 min 10 s on a hosted runner by proportion (4.43 GB took 2 min 32 s in tauten's proofs job of 2026-12-17; Strop's job measured 92 to 98 s) |
| `tauten:<v>-lite` | about 4 GB | about 1.2 GB |

The figures marked estimate are replaced by measurements when the image is
first built (acceptance of the build issue). Three Rust toolchains sit in
one `RUSTUP_HOME`: stable is the default; Charon and Kani each select
their own nightly. A project whose `rust-toolchain.toml` names another
version makes rustup fetch it in the container; the image supports the
stable version the tauten release pins.

### Layers

```text
tauten:<v>        FROM proofs-toolchain@sha256:…     (ubuntu 24.04; unchanged, never rebuilt by a release)
                  COPY --link  kani bundle + its nightly
                  COPY --link  JRE + tla2tools.jar
                  COPY --link  stable Rust + Clippy + rustfmt, cargo-deny, cargo-mutants
                  COPY --link  cargo-tauten, /etc/tauten/tools.lock.toml         ← the only layer a normal release changes

tauten:<v>-lite   FROM ubuntu:24.04@sha256:… (the base of the proofs toolchain)
                  the same four COPY --link layers
```

Each tool is installed in its own build stage and copied with
`COPY --link`, so a layer's bytes depend only on its own stage: a release
that changes nothing but `cargo-tauten` pushes and pulls about 10 MB, and
the two tags share their tool layers. Heavy and stable first, light and
frequent last. A project that needs more (Writfold's Dolt and Vale,
Strop's Zig) builds `FROM` the image by digest and adds a layer.

### What the identity covers

Today the stock runner reports the whole image's ID as `proofs-image`,
and a ship run carries a mutant result only when that ID is unchanged. In
the new image that would stale every project on every tauten release.

The full image carries a label, `dev.tauten.proofs-toolchain`, with the
image ID of the base it was built from, set by the build from the lock and
checked by a build test (the image's first layers are the base's layers,
in order). The stock runner reports that value as `proofs-toolchain`. The
standalone base reports its own ID under the same name. So:

- two images with the same proof toolchain report the same identity, and
  nothing is recalibrated when Kani, TLC, the stable toolchain or
  `cargo-tauten` moves;
- a change to the base (Lean, Aeneas, Charon, mathlib, its OS layer) is a
  new identity and a full recalibration, as now. That is a release named
  as such in the CHANGELOG.

Trusted, and to be written into `proofs/TRUST.md`: the label is set by
tauten's image build, and a gate's report of it is as trusted as any tool
identity a gate prints. Layers above the base can shadow a file below
them; the build test runs tauten's own full proof gate in the new image
and requires the same outcome per claim and the same verdict per mutant
as in the base. A project with its own gate reports what its gate
reports, as before.

### Publishing and versions

- The tag is the tauten version; tags are never moved. Projects pin tag
  and digest.
- The release workflow builds and pushes both tags after the gate and the
  full proofs job succeed, as it does for `tools` today (the `tools-image`
  job took 4 min 26 s for 0.10.1). The base is pulled, not built. A
  rebuild of the base is its own change, from the same Dockerfile, when a
  proof-toolchain pin moves; Gripsack's design review of 2026-11 records
  about 11 minutes for a cold build of its two images, its fork of that
  file included.
- Tool bumps arrive in ordinary releases through the lock, one CHANGELOG
  line each. Kani releases a few times a year; a bump changes one layer.
- linux/amd64 only, as now.

## Compatibility and reversibility

Additive. Old tags stay. A project on `proofs-toolchain` or `tools` keeps
working and moves when it likes. Reverting is deleting a verb and a
workflow job; published tags stay pullable.

## Alternatives

- **Two images as now, Kani and TLC added to `tools`.** No identity work.
  It is the `-lite` tag here; what it lacks is the one name and the one
  pin the owner asked for, and a project still wires two images.
- **One image and no `-lite`.** Every lint and mutation lane would pull
  5.5 GB and need a disk-freeing step on a hosted runner (64 to 156 s in
  Strop's job) for tools it does not use.
- **Rebuild everything in one flat Dockerfile.** Every release would push
  and pull 5.5 GB, and the base ID would change each time.
- **Keep reporting the whole image ID.** One full recalibration per
  project per tauten release.
- **Per-tool identities instead of the base ID** (a checksum per binary).
  Narrower than today: the base's OS libraries would stop being bound.
- **Nix or a devcontainer feature.** A second distribution channel for
  the same pins; no project here uses either for its gates.

## Evidence and tests

- Build tests, run in the release workflow and in `scripts/gate` against a
  built image when one is present: every tool answers its version probe
  and equals the lock; a five-line Kani harness is `SUCCESSFUL` and its
  planted fault fails; a ten-line TLA+ model is clean and its negative
  config exits 12; `charon`, `aeneas` and `lake` run; stable is the default
  toolchain and neither nightly leaks into a plain `cargo build`; the
  image runs as a non-root user.
- Parity: tauten's full proofs in `tauten:<v>` against the base, per claim
  and per mutant. Identity: `proofs --level ship --plan` on tauten's own
  record selects nothing after moving to the new image; with a changed
  base it selects everything.
- `cargo tauten tools`: fixtures for ok, differs, missing and "not in an
  image"; `tools run`: a missing image exits 2; the second of two
  concurrent runs waits.
- Measured once and recorded in ADOPTING: both sizes, pull time, build
  time of the upper layers.

## Rollout

All in 0.11.0, each step safe alone:

1. The lock and the Dockerfile test.
2. The image, both tags, built and tested but not pushed (a rehearsal job).
3. The identity label, the runner change and the parity run.
4. `cargo tauten tools` and `tools run`.
5. tauten's own gates and the proofs template move to the image; the
   profile accepts `cfg(kani)` and a project's loom cfg; ADOPTING gets
   "One image" and a recipe for running Kani, loom and TLC by hand from
   it, with the wording rule (bounded, never proved).
6. Publish with the release. The new GHCR package has to be made public
   once by the owner, as `tools` was.

Adopter moves are issues in each tracker and never hold the tag.

## Unresolved questions

None blocks the work. For the owner:

1. The name. `ghcr.io/tauten-dev/tauten` is proposed; `tools` keeps being
   published for two releases.
2. Making the new package public on GHCR (an org setting only the owner
   can change).

## Decision log

- 2026-12-18: drafted (Fable) at the owner's request of the same day for a
  single image that every project uses. Replaces the 2026-12-09 decision
  "a new public image `ghcr.io/tauten-dev/tools` (not the proofs image)"
  with one image in two tags; both reasons for that decision are kept and
  answered above.
- 2026-12-18: Owner accepted, under a blanket approval given that day to
  proceed without waiting (RFC acceptance and merges). It was not a
  line-by-line review; the owner may amend or reverse any part.
- 2026-12-18: Owner tightened the resource limit for #154 from half to a
  quarter of the cores, with nice 19, idle I/O and a load check. The
  one-heavy-job lock is host-wide, not per checkout.
