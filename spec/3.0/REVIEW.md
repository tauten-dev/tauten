# How to review the 3.0 design

This is for somebody who did not write the design and can run commands. Reading alone is not the review. What helps most
is a file that runs: a wrong implementation that a statement accepts, a program that a rule lets through, or a run that
ends otherwise than a page says.

**The commit.** Review `2565ec5c87e8a3391c7d95aada88fdb40a4c9740`, a commit of the branch `docs/v3-architecture`, in a work tree of its
own (`git worktree add --detach DIR COMMIT`), and give the hash with every finding. The pull request that changes the spec moves
this pin, and the commit after the pinned one changes nothing but this paragraph. If the request for a review names a later
commit, take that one. The pages, the sources and the outputs belong together at one commit only.

## Read first

1. [Wiki page 14](../../docs/wiki/3.0/3.0-14-One-change-from-start-to-release.md): one change, from start to release. It shows what 3.0 is for.
2. [`STATUS.md`](STATUS.md): every statement with its status. It is computed, and no page may say more.
3. [Engineering page 16](../../docs/architecture/3.0/16-decisions.md): what was decided for the owner, with the strongest points against, and what two outside rounds found.
4. [Wiki page 13](../../docs/wiki/3.0/3.0-13-The-design-under-its-own-rules.md), 13.6: what the checks do not see.

## Run it

Needed: Docker with the image `ghcr.io/tauten-dev/tauten-lean:v2.11.1`, Rust as `rust-toolchain.toml` names it, and the
crates of the lock files in Cargo's registry. `model/check.sh` also needs Python and Alloy 6.2.0. The first run fetches them (`cargo fetch` in `sketch/` and `pages/`).
After that no part needs a network, and the containers have none. Nothing here pulls an image. Every command below
starts at the top of the repository.

| Command | What it runs |
|---|---|
| `spec/3.0/check.sh` | every part, and one line for each at the end |
| `spec/3.0/check.sh --strict` | the same, and red while something is still owed: a page not converted, a repaired statement that was not yet seen to reject what broke the old one, a row that names nothing that shows it is not empty, an open row without an issue. It also lists every open row with its issue, which is not red |
| `spec/3.0/in-image.sh spec/3.0 ./check.sh` | Lean: builds the statements, audits the axioms, compares with what is recorded |
| `ATTACKS_IMAGE=ghcr.io/tauten-dev/tauten-lean:v2.11.1 spec/3.0/attacks/run.sh` | the programs that test the rules about Rust; then each line of the lists and each condition turned round alone |
| `spec/3.0/sketch/check.sh --strict` | the interfaces, the snippets of the pages, the example products, the skeleton of the tool |
| `ATTACKS_IMAGE=ghcr.io/tauten-dev/tauten-lean:v2.11.1 spec/3.0/sketch/closed/check.sh` | the library's own constructs, under the rule about constructs |
| `ATTACKS_IMAGE=ghcr.io/tauten-dev/tauten-lean:v2.11.1 spec/3.0/attacks/reached.sh` | what the kernels of the examples use, against the lists. After `sketch/check.sh` |
| `spec/3.0/trace/check.sh` | one claim of the tool and one of a product, through every part |
| `spec/3.0/model/check.sh` | the relational copy of the server against the Lean text: the same cases, and the same events. `--mutants` turns one word of the copy at a time, `--search` asks the copy of all small worlds, `--bounded` does a part of both, as the whole check does, and `--full` all of both |
| `spec/3.0/pages/build.sh --check` | the pages against their sources, and their words against the status of each statement |

Inside the image, for a look around with Lean and the pinned compiler at hand:

```sh
docker run --rm -it --pull never --network none -e HOME=/tmp -v "$PWD:/work/repo" -w /work/repo/spec/3.0 \
  ghcr.io/tauten-dev/tauten-lean:v2.11.1 bash
```

With `SPEC3_IMAGE=none`, `check.sh` uses the tools of the machine it runs on and no container.

## What a status means

| Status | There is | There is not |
|---|---|---|
| proved | a statement that Lean's kernel accepted, with no axiom but its standard three | any check that the statement says what the sentence beside it says |
| argued | reasons, and a set of programs or runs of which none breaks it | a proof; somebody may find the program that does |
| assumed | a row of the trusted base, wiki page 9 | any check |
| defined | its definition in a source that compiles | |
| open | an issue, and a sentence on what would settle it | an answer |
| refuted | a countermodel, run again each time so that the old wording stays wrong | a place for it on a page |

## What to press on first now

Two outside reviews have read this design. The second found that most repairs of the first had moved a fault to the place beside
it. The repairs since then were made by cause, and **nobody outside has read them**. The counts are at the end of
[engineering page 16](../../docs/architecture/3.0/16-decisions.md). So begin with these, and ask of each: where did the fault go?

| | What is new | Where | Look here first |
|---|---|---|---|
| A | **The server is one machine.** What is listed and counted is computed from its runs | wiki 7.9; `step`, `acceptable` and `report` in `lean/Spec3/P07Server.lean`; `P07Invariant.lean` | what a statement still supposes: `Honest` and `Sources.Keyed`. A history of events that the small worlds of `P07Search.lean` are too small for |
| B | **One baseline, moved by one event, and no loss is silent** | wiki 7.9, rows silent-loss and baseline.* of `status/P07.tsv`; the sentence by itself in `lean/Spec3/P07Oracle.lean` | that the sentence says too little: a loss that somebody would want to read and that it allows. A way to move the baseline that is no merge. What the count reads that the candidate chooses |
| C | **Who computed a value is in its type** | wiki 7.6; `sketch/cargo-tauten/src/server.rs`; `trace/count-inputs.tsv` | the records of the engines, which the candidate's run hands over ([#496](https://github.com/tauten-dev/tauten/issues/496)). Another value that takes that way, and that no issue names |
| D | **Every rule about Rust asks through one step**, and refuses what does not resolve | wiki 2.10; `attacks/probe/src/step.rs`; `attacks/steps.tsv`, `attacks/refusals.tsv` | code that the compiler calls and the step does not name. One such is known ([#495](https://github.com/tauten-dev/tauten/issues/495)). And the other side: correct code that is refused |
| E | **A counterexample is unresolved until a run agrees with it exactly** | wiki 7.8; `trace/controls.txt` | a way for the second run to end that takes the mark away |
| F | **A witness has to speak of something** | `pages/README.md`; `witness/` | a hypothesis two definitions deep; a case that holds and is beside the point |

## What to press on

For each: a wrong implementation, a program or a run that passes, as a file that runs. The weakest place we know of is named.

| | Statement | Where | Look here first |
|---|---|---|---|
| 1 | **The verdict.** The specification leaves one function | wiki 6.6, 6.8; `lean/Spec3/P06Verdict.lean` | what the proof does not speak of: how the plan is derived, and when a record is valid |
| 2 | **Meeting a minimum.** What is shown is as strong as what was asked, with the engines that are admitted | wiki 6.3 | a change of the policy that lets weaker evidence through and that the ratchet does not count |
| 3 | **A kernel is pure.** A function inside the four lists gives equal answers for equal values | wiki 2.7; `fragment/` | `fragment/entries.tsv`. For each listed function it is trusted that it depends on values only |
| 4 | **Closed constructs.** Nobody outside sees a value that breaks its invariant | wiki 3.1, 3.2; `attacks/conditions.tsv` | safe code with every writer an operation, and no stop in between |
| 5 | **Obligations.** None is lost on any path without a finisher | wiki 3.3; `attacks/owned.tsv` | lists, other crates, a path that gives up |
| 6 | **Progress.** A kernel comes to rest, and has then done what it was for | wiki page 0 | a kernel that hangs or does nothing, and passes; one that waits for events |
| 7 | **Publication.** A reader sees the old file or the new one, whatever happens | wiki 5.7 | a wrong publisher that meets all four parts, or a start inside the model that breaks them |
| 8 | **The ratchet.** A count of 0 means that nothing was loosened | wiki 7.3, 7.4; `lean/Spec3/P07Ratchet.lean` | the entry for everything else, the hash of a cone, a commit that changes a pin |
| | **The ledger.** What a run of the server did not see met binds until the owner has read it | wiki 7.8; `lean/Spec3/P07Server.lean`; rows R07-18 to R07-67 of `regress/P07.tsv`; the block "the ledger" in `trace/controls.txt` | a history in which refuted code is released with a count of 0 and nobody acknowledged it. Try merges, a job that ends without an answer, and a new name. Rows R07-18 to R07-30 are the ways that were found, each against the rule that closes it; R07-31 to R07-36 are runs of the skeleton with a ledger and without. R07-40 to R07-67 came later: most are histories of the whole server, and some are runs. The build of the Lean files searches the server's step in a small world. The search over the world model was made elsewhere and is not run here (#464) |
| 9 | **Keys and tiers.** One key, one input. Green later means green earlier | wiki 12.3, 12.5, 12.6 | two inputs of an engine with one key; a tree green at the last tier and red at the first |
| 10 | **Laws that say enough.** An outcome for each position, determination, and what is kept | wiki 4.3, 4.4, 4.6 | a wrong function that passes all three; a set of statements for which what is owed never ends |

Two questions about the whole:

- What on these pages is claimed more strongly than its row in `STATUS.md`?
- Where is the trusted base too short? A condition of any statement that is neither a claim that a run owes nor a row of wiki 9.1 is a finding.

What is known to be open needs no finding: every `open` row names its issue. That a proposed way to settle one cannot work is a finding.

## Plant a fault and see it

A check that only ever passed shows nothing. Each fault below was planted at the commit that added this file, and found by the
command beside it. Undo each with `git checkout -- spec/3.0`.

| The fault | Planted by | Found by |
|---|---|---|
| a case for other hypotheses than those of its row | `sed -i 's/w3.case/w2.case/' spec/3.0/witness/P05.tsv` | `spec/3.0/pages/build.sh --check` |
| a definition is called proved | `sed -i 's/^tiers\tdefined/tiers\tproved/' spec/3.0/status/P12.tsv` | `spec/3.0/pages/build.sh --check` |
| evidence of an engine that was not admitted is enough | `sed -i 's/ && decide (b ∈ bm)//' spec/3.0/lean/Spec3/P06Interface.lean` | `spec/3.0/in-image.sh spec/3.0 ./check.sh` |
| the tool calls a run past its time red | `sed -i 's/else { Ending::OverBudget }/else { Ending::Verdict(Color::Red) }/' spec/3.0/sketch/cargo-tauten/src/ending.rs` | `spec/3.0/trace/check.sh` |
| a blocked draft goes out | `sed -i 's/{ draft.approved \&\& !draft.blocked }/{ draft.approved }/' spec/3.0/sketch/draft/src/policy.rs` | `spec/3.0/sketch/check.sh` |
| floats are data | `sed -i 's/^TyKind::Float\tno\tno/TyKind::Float\tyes\tno/' spec/3.0/fragment/types.tsv` | `attacks/run.sh`, as above |

`spec/3.0/check.sh` plants its own faults in the pages and in Lean in every run, in a copy. The lists and the conditions are
turned round line by line by `attacks/lines.sh` and `attacks/conditions.sh`.

## A finding

Give the commit, the statement by its label, the file that runs, what you saw, and what the page says. If a page promises
something that no statement carries, quote the sentence. Findings go into an issue of the milestone of the page's part.
