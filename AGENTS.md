# tauten agent instructions

tauten is a strict Rust discipline plus proofs: lints, a checker and a
proved kernel, so that an agent told "use tauten" writes code inside a known
architecture and every verdict tauten gives is either decided by the Lean-proved
kernel or the compiler, or labelled honestly as weaker. Read `README.md`,
`GOVERNANCE.md`, `docs/ROADMAP.md`, `docs/rfcs/README.md` and
`proofs/TRUST.md` before changing the project.

## Work, issues and RFCs

- All remaining and future work is a GitHub issue in a milestone
  ([roadmap](docs/ROADMAP.md)). A commit that does it names the issue
  (`Refs #N`, `Closes #N` on the last). Close an issue only when the work is
  on `main` and gated; never close one to make a count.
- Designs that are costly to reverse, and any new or changed decision logic,
  are RFCs in `docs/rfcs/` ([process](docs/rfcs/README.md)) with their proof
  obligations first. Agents draft RFCs; only the owner accepts or rejects one.
- Research and planning agents (Fable) write their proposals as `draft` RFCs,
  not as loose plan files. The main agent implements accepted RFCs; planning
  agents do not implement.
- The acceptance gate for any proposal: it is general across projects, it is
  decided by the proved kernel or the compiler (honest labels otherwise), and
  it fits the vision. No narrow checks that cannot be proved.
- Heavy runs share one workstation with other sessions. Never run more
  than one heavy job (proofs, cargo-mutants, adopter builds) at a time;
  cap it at half the cores (`taskset`/`--cpus`) under `nice`, and check
  `uptime` first. Measure costs from existing CI history before running
  anything locally; one local sample is enough unless an issue says
  otherwise (owner, 2026-12-09). Run Alloy only through
  `tools/alloy-referee/alloy-capped`, which caps the memory and CPU of all
  Alloy runs together, and keep its output off `/tmp`
  ([how and why](tools/alloy-referee/README.md#running-alloy-on-a-shared-machine)).
- Adopter repositories (Strop, Gripsack) are under heavy development: do
  not open pull requests there. Rehearse in a disposable copy and file an
  issue in that project's tracker, labelled `tauten`, with the finding or
  the proposed change (owner, 2026-12-09).
- Rejected and parked ideas stay recorded with their reasons and what would
  reopen them (issue #30).

## Proofs first

- New decision logic goes into a kernel crate first
  (`crates/tauten-analyzer-kernel` or `crates/tauten-pool-kernel`), is
  extracted with Charon/Aeneas into `proofs/Extracted/` and proved in
  `proofs/V2Proofs/`, and only then is wired into the shell.
- Every extracted kernel function has a claim in `proofs/Audit.lean` that
  lists its theorems, and every theorem is also in `auditedTheorems` there.
  Both lists are kept by hand, so add to both. Calibration generates changes
  to each function inside Lean and fails if a listed theorem survives all of
  them; passing shows that the theorem depends on the function, not that it
  says enough ([#301](https://github.com/tauten-dev/tauten/issues/301)). A theorem outside the lists is never "proved".
- Release proofs use no axioms beyond `propext`, `Classical.choice` and
  `Quot.sound`; no `sorry`, `native_decide`, `bv_decide` or `ofReduceBool`.
- Commit, then run the full gate (`cargo tauten proofs`, which runs
  `proofs/gate.sh`). It reads the checkout as it is, including uncommitted
  changes, so do not edit while it runs. It writes no record of the result.
- Assumptions about the outside world (filesystem, hashes, tools) are named
  conditions on the claims that use them, never Lean axioms; such claims are
  "proved under assumptions", never "proved".

## Releases and pushing

- Push gated work to `main` regularly.
- **A release needs, on the exact commit, a green run of the project's own Buildbot
  CI, and an independent check, by someone other than the author, of every change
  that alters a verdict** (owner, 2027-01-01). GitHub CI is not the gate. Once
  [#309](https://github.com/tauten-dev/tauten/issues/309) exists, a release
  also needs a soak with its rehearsal against the adopters. The owner accepted this
  as recommended in [#310](https://github.com/tauten-dev/tauten/issues/310)
  (decision 2), with one amendment: "for CI though can we have it our local
  buildkit / buildbot CI not github CI? because the later is just broken now
  honestly (like github is slow and broken for us)".
- **Until tauten is enrolled in that CI
  ([#343](https://github.com/tauten-dev/tauten/issues/343)), there is no release.**
  Green local gates or a green GitHub run do not stand in for it.
- To run that CI on a commit, take a clean checkout of it, on a local branch and with full
  history, and run from a checkout of the `ci-infra` repository:

  ```sh
  python3 -m ci_infra freeze CHECKOUT    # prints candidate_id, and inputs.commit: compare it
  python3 -m ci_infra submit CANDIDATE
  python3 -m ci_infra watch CANDIDATE    # exits 0 only when every gate has passed
  ```

  The record to read is `python3 -m ci_infra status CANDIDATE`. The run is green only if the
  output has a `qualification`; `status` itself exits 0 either way. A candidate is one commit,
  so another commit needs its own run. The CI publishes nothing.
- Read two more things in that output. `gate_files` names the files that define the gates and
  that the commit changed, against `origin/main` of CHECKOUT (fetch first), or against the last
  version for a commit that is on `main`: review those before trusting the result, because the
  CI runs the commit's own gates. `skipped` counts test cases that the CI's machine could not run.
- The gates are in `.ci/pilot.json`: `workspace`, `proofs`, `referee` and `package`. `xtask gate`
  fails when a gate, its command or the version there is not the expected one
  (`crates/xtask/src/ci_profile.rs`), so a version bump changes that file too. `compose.yaml` and
  `docker/ci.yaml` are compared the same way. To change a gate, change both; its command is also
  pinned in `ci-infra`.
- This replaces the rules of 2026-12-04 (agents cut releases without asking) and
  2026-12-05 (do not wait for GitHub CI). Whether an agent may tag without asking
  once the conditions hold was not put to the owner again, so ask. The next release
  is a major version and waits for the owner's word in any case
  ([#349](https://github.com/tauten-dev/tauten/issues/349)).
- Before pushing, the local gates are `docker compose run --rm gate` and
  `docker compose run --rm proofs`. The release run on GitHub still runs its own gate
  and proofs before it publishes the GitHub release and the container images;
  it does not publish to crates.io. Adopters can install from the tag
  straight away (`cargo install --locked --git … --tag vX cargo-tauten`).
  The first publish of a new crate still needs a token from the owner.
- Never print tokens or put personal details in public issues or external
  requests.
