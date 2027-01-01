# tauten agent instructions

tauten is a strict Rust discipline plus proofs: lints, a checker and a
proved kernel, so that an agent told "use tauten" writes code inside a known
architecture and every verdict tauten gives is either decided by the Lean-proved
kernel or the compiler, or labelled honestly as weaker. Read `README.md`,
`GOVERNANCE.md`, `docs/ROADMAP.md`, `docs/rfcs/README.md` and
`proofs/TRUST.md` before changing the project.

## Where 3.0 is built

- 3.0 is a rewrite, and **2.x receives no work** (owner, 2027-01-01: "yes stop 2.0 and save the
  tokens and compute for 3.0"). `main` stays 2.x until 3.0 passes its entry tests and one product
  has moved onto it.
- 3.0 is built on branch `v3`. Pull requests for it target `v3`, not `main`.
- No project moves onto 3.0 until the entry tests pass
  ([#403](https://github.com/tauten-dev/tauten/issues/403)): every known fault of 2.x, labelled `2.x-fault`.
- Milestones: `3.0 · 0 Foundation`, `1 Verdict`, `2 Reader`, `3 Constructs`, `4 Laws`, `5 World`,
  `6 Ratchet`, `7 Kits and first products`. `2.x · known faults` holds the faults; nothing in it is
  scheduled for 2.x.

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

## The flow, applied to tauten itself

This project follows its own flow (`skills/project-flow`), for the foundation after 2.x
([#323](https://github.com/tauten-dev/tauten/issues/323)). Nothing below is signed.

- **Brief:** [docs/decision-brief.md](docs/decision-brief.md). Draft, awaiting the owner.
- **Inventory:** [a dated snapshot](https://github.com/tauten-dev/tauten/blob/6f0488cc2a9ecf3ae6d37994d4e4fa86bbfd1a9a/docs/world-inventory.md)
  on branch `charter/world-inventory-2027-01-01`, not kept on `main`.
- **Charter:** [docs/world-charter.md](docs/world-charter.md). Draft, awaiting the owner.
- **Checks:** none yet.
- An agent never records a proposal as the owner's answer, and never marks either document signed.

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
