# Decisions and assets needed from the owner

Updated 2026-12-27. Settled items are kept at the bottom for the record.

## Open

| # | Decision | What it unblocks | Recommendation |
|---|---|---|---|
| 1 | **Triage of 2026-11-20** (Fable plan, applied): milestone 0.0.5 = #21, #46, #42, #39, #36, #48; #40 and #47 merged into #39; #43 (size budgets) and #45 (build-cache budget) declined and parked in #30; #46 reworded from a keyword table to "the fast stage builds the extracted Lean". | Confirms the milestone | Reopen anything you disagree with. |
| 2 | **Maintenance chains (E2).** Tests whether the bounds E1 relied on survive later edits: 5-8 fresh sessions each adding a feature to one repo, union oracle at the end, arms A vs C. | The only remaining defect-reduction question | Decide whether it is worth a budget; not started. |
| 3 | **Make the GHCR package `ghcr.io/tauten-dev/tauten` public** (an org package setting), once, when 0.11.0 first pushes it ([#155](https://github.com/tauten-dev/tauten/issues/155)). | Anonymous pulls of the one image by every project | Do it as for `tools` on 2026-12-12. |
| 4 | **The image name.** `ghcr.io/tauten-dev/tauten`, with `-lite` for the tag without the proof toolchain; `tools:<version>` keeps being published for two releases. | Nothing waits; it is cheap to change before the first push only | Keep the proposal. |
| 5 | **Kani has one planned consumer** (Writfold's harness, writfold#471) and none in use; Alder's architecture RFC argues against a second prover. The Kani backend ([#161](https://github.com/tauten-dev/tauten/issues/161)) ships on a fixture and the Writfold rehearsal. | Whether #161 holds for a second consumer | Ship it; TLC and loom carry the "two projects" rule for the mechanism. |
| 6 | **`scope` on a bounded check is a sentence the project declares** ("queues of at most 8 items"); tauten prints it as declared and cannot check it against the harness. The alternative is to print only what is mechanical (`unwind`, `preemptions`, the config). | The wording of every `bounded` line | Keep `scope`, labelled as declared. |

## Settled

| Item | Decision |
|---|---|
| One toolchain image; Kani and loom (2026-12-18) | Owner asked for tauten to be the one tool through which every project's formal checks run, in a single image, with Kani and loom brought in, swallowed into tauten or run beside it, whichever is better; Verus was dropped the same day and is not proposed. Applied (Fable): two RFCs, [one toolchain image](rfcs/2026-12-18-one-toolchain-image.md) and [bounded evidence](rfcs/2026-12-18-bounded-evidence.md); milestones 0.11.0 (image: #151 to #157), 0.12.0 (kernel, TLC, Kani: #158 to #163, #167), 0.13.0 (loom, one gate: #164 to #166); the milestone that was 0.11.0 (#133, #125, #106, #136) renumbered 0.14.0 with #141 added; #143 rides in 0.11.0; #140 and #142 to `later`. This replaces "a new public image `ghcr.io/tauten-dev/tools` (not the proofs image)" of 2026-12-09 with one image in two tags, and reverses, for TLC, Kani and loom only, "Verus / TLAPS: no adapters for now" and the #30 entries "second verifier adapters" and "a bounded checker rung for core code" |
| Blanket approval (2026-12-18) | Owner, to the coordinating session: all merges and RFC approvals have the owner's blessing; agents are not to wait on the owner. Under it both RFCs of 2026-12-18 are recorded `accepted` and their pull request merged without a line-by-line review; the owner may amend or reverse any part. The rule that only the owner accepts an RFC stands for anything this approval does not cover. The owner also said that Writfold needs no backward compatibility; that was about Writfold and is not applied to tauten, which has adopters and keeps its compatibility sections. Unchanged: no pull requests in Strop or Gripsack; planning agents do not implement |
| Epic #127 triage (2026-12-09) | Owner confirmed the Fable triage: #130 and #131 declined, #128/#129/#132/#134 merged, cargo-release integration cut, milestones 0.10.0 (#135, #126) and 0.11.0 (#133, #125, #106). Two reversals: measuring defect reduction is a goal again, so #136 is reopened (0.11.0, after #135 and #126 step 1); #130's reviewer experiment is filed in Writfold's tracker. 0.10.0 may ship with only #135 and the #126 step 1 report. Agents do not open pull requests in Strop or Gripsack (both are under heavy development): they file an issue in that project's tracker, labelled `tauten`, with the finding or proposed change |
| Mutation-policy RFC (2026-12-09) | Owner took the proposed answer to all four questions: a new public image `ghcr.io/tauten-dev/tools` (not the proofs image); a default policy per tier; an unlisted timeout fails the run; tauten's own gate moves onto the command. The RFC stays `draft` until the #126 step 1 report amends it, then returns for acceptance |
| 0.2 grooming (2026-11-21) | Owner delegated execution; on a Fable review: both 0.2 RFCs accepted with amendments ([result/world induction](rfcs/2026-11-21-result-world-induction.md): ship `rsys_inv_of_step` plus a miniature; [bounded reads](rfcs/2026-11-21-bounded-capability-reads.md): require `Limit<Bytes>`, `#[non_exhaustive]` `ReadError` convertible to `io::Error`); #35 to later; #66 split (#68); #62 pulled in as a stretch; release issue #70; Gripsack follow-up #69 |
| Verification plan (2026-12-27) | On a two-round critique by Fable and Carbon, four RFCs accepted: [unresolved effect rows](rfcs/2026-12-27-unresolved-effect-rows.md) (0.11.1), [tested laws](rfcs/2026-12-27-tested-laws.md) (0.12.0; verb `cargo tauten evidence`, files `tauten-checks.*`), [cheaper proof re-runs](rfcs/2026-12-27-cheaper-proof-reruns.md) (0.12.0), [wiring witnesses](rfcs/2026-12-27-wiring-witnesses-and-evidence-table.md) (0.13.0; `reviewed` goes, and `model-proved` too unless a project asks for it). New milestone 0.11.1; the README is to open with boundaries and graded evidence (#199) |
| Repositioning | Code discipline + proofs (2026-11-19). Measuring defect reduction is a goal again (2026-12-09, #136); was: only a side effect |
| Discipline plan | `docs/DISCIPLINE-PROPOSAL.md` approved: D0, then X1-X3, then D1-D8 (2026-11-19) |
| Verus / TLAPS | No adapters for now; claims format reserves the tool names (2026-11-19) |
| 0.7 grooming (2026-12-04) | On a Fable grooming of the Gripsack 0.7 issues: [closed dependency lists and declared bans](rfcs/2026-12-04-closed-dependency-lists-and-declared-bans.md) accepted as drafted (widen `TAU-T003`, key `allowed-deps`, build-dependencies counted in every tier); #119 (`ureq`) waived as a list edit; #116 rejected and recorded in #30; [quiet runs](rfcs/2026-12-04-quiet-runs-of-extracted-machines.md) accepted as not liveness, waiting on #69. Milestones 0.7.0 (#115, #119, #114) and 0.8.0 (#118, #117) |
| Releases | Agents cut releases without asking once a milestone or change set is done: tag a commit once the local gates pass on it (`docker compose run --rm gate` and the proofs record), without waiting for GitHub CI (2026-12-05; was: CI green, 2026-12-04); the release run still gates before publishing; first publishes of new crates still need an owner token (2026-12-04) |
| Proofs image | Public on ghcr for 0.1.0, no longer tied to adopter parity (2026-11-21; supersedes 2026-11-19) |
| 0.1.0 scope | #13 (A9 driver) and #35 (D1 shared gate) moved to 0.2; helpers (A10) fold into `tauten-check-kernel` as a module and A9 later ships as a `tauten` feature, so no new crate needs a first-publish token. Reversible (2026-11-21) |
| Roadmap | Accept only general, proved (or compiler-enforced) items that fit the vision; filed as issues #1-#38, ordered in `docs/ROADMAP.md`; K004 dropped for an extract-only stage (2026-11-19) |
| Product shape | Fast checks on stable; deep checks in the pinned image at ship/nightly/release; "effects visible in signatures" (2026-11-19) |
| Name | tauten (2026-11-18) |
| License | MIT (2026-11-18) |
| Domain, org | tauten.dev at Porkbun; GitHub org tauten-dev (2026-11-18) |
| Crate publishing | 0.0.1 with a token, 0.0.2 with trusted publishing; "require trusted publishing" on; the original token revoked (2026-11-18) |
| Repo visibility | tauten-dev/tauten public (2026-11-18) |
| Pilot budget | 36 trials on one model; run 2026-11-18 for $6.29 |
| Proof toolchain image | ghcr.io/tauten-dev/proofs-toolchain; private at first (2026-11-18), public since 2026-11-21 (owner changed the org package policy and the package visibility; anonymous pull verified) |
| Proof tier | Ship, then prove one slice at a time; proofs never block unrelated work (2026-11-18) |
| Held-out benchmark | Approved 2026-11-19: calibration, then Sonnet 5.5 primary and Haiku 5.5 replication (about $400). Calibration round 3 was no-go by the preregistered rule; the held-out run was not started and its budget not spent |
| Container credentials | Long-lived `claude setup-token` token, stored outside the repo (2026-11-19) |
| `tauten-check-kernel` first publish | 0.0.2 with a one-off token, then trusted publishing and "require trusted publishing" via the crates.io API (2026-11-19); the token is to be revoked |
| Writfold proof claims | Accept the added mutants; rewrite `newer`, `better`, `char_step`, `path_step` to be total; accept a full claims re-run after kernel edits for now (2026-11-19) |
| Sovel repo | Leave as is for now; may be made private later (2026-11-18) |
| Writfold adoption | Developed in a separate worktree (2026-11-18); merged to writfold main on the owner's word (2026-11-20) |
| Benchmark publication | Publish the harness, hosts, dev and calibration tasks, results and E1; withhold the 16 unrun held-out tasks (2026-11-20; `bench/WITHHELD.md`) |
| One-off crates.io token | Kept for now for first publishes of new crates; the owner revokes it later (2026-11-20). The local copy was deleted on 2026-11-19, so a new first publish needs the owner to supply a token |
