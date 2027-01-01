# Rules for the world inventory

For a project with shipped code. The file to copy is
[inventory-template.md](inventory-template.md). An inventory is evidence only: it chooses nothing,
proposes nothing and drafts no options. It is committed in the project
(`docs/world-inventory.md`) at a named commit and is **not signed**. The charter cites its rows by
id and does not repeat them.

A project with no code has no inventory, unless its design documents are extensive enough to
survey. Then the same template is used on the documents: the header says "Read at: <commit>,
design only" and "Binary used: none", every row is `prose only` and `intended`, and every mark is
`[doc]` or `[inferred]`.

Row ids are stable and never reused: `N` entities, `A` actors, `L` needs from the platform (B2), `V` verbs, `X` disagreements,
`P` pairings, `R` refusing states, `C` converging verbs, `S` strong statements, `H` concerns.
In a charter `A1` is an assumption, so cite an actor's row as "inventory A1".

## A dated snapshot

The inventory is taken for one sign-off and is not updated afterwards. Facts in it that matter later
live on as issues and tests.

The repository's own rule wins over this method. Where it does not allow such a document on the main
branch (some allow only proofs, tests and counterexample inputs in the tree), the inventory is
committed on a branch that is never merged and never deleted. The charter's header cites it by full
commit hash, with a permanent link:

```
Inventory: world-inventory.md at <hash> on branch charter/world-inventory-<date>; a dated snapshot, not kept on main
```

Where the charter cites a commit that exists only in its pull request, that pull request is merged
with a merge commit, not squashed, or the citation is updated to the merged commit.

## Rules

1. **No choice words.** "Should", "proposed", "recommended", "option" do not appear in A to K.
2. **Code decides what ships; prose decides what was intended.** Where they differ, both go in
   C3 and neither is resolved here.
3. **A `[run]` never touches the owner's real state.** Temporary directories, throwaway
   processes, a copy of a repository.
4. **A cited test exists; it was not seen to pass** unless the row says `[run]`.
5. **Earlier models are not evidence.** They go in J.
6. **A need is a sentence that could be false.** Each row of B2 has a
   [probe](../../project-flow/references/step-4-candidate.md#1-probes) or reads `unprobed`. A need its
   probe refuted is a failure: it goes to section G and gets an issue.
7. **No length budget.** The four inventories are 6,000 to 8,000 words, and that is fine for a
   reference nobody signs. The budget is on the charter.

## Who writes and who checks

| | |
|---|---|
| Writes | One agent, in one session, from a clean export of one commit. It is a survey, not a design. |
| Checks | The charter writer, as its first act: it samples ten rows across sections, follows each citation, and reports any that is wrong in the charter's pull request under "Inventory corrections". A wrong row is fixed in the inventory before the sign-off, with a dated line at its end. |
| The owner | Reads section A, B and C1 headings at the world stop (step 2). Signs nothing here. |

## Exit condition (observable)

- The file is committed with the complete header.
- Every row has an id and a mark.
- Every disagreement in C3 has an issue number.
- Every row of B2 has a probe or reads `unprobed`.
- Section G has one block per menu entry, each with "Ingredient present: yes/no".
- `grep -n -i "should\|proposed\|recommend\|option" world-inventory.md` finds nothing in A to K.

## What these rules correct

Four inventories were written up to 2027-01-01. Their structure (sections A to J) worked and is
kept. These are the corrections.

| # | What went wrong | Evidence | Correction |
|---|---|---|---|
| 1 | Section G drafted the owner's options, although the header said "chooses nothing". The charters copied them, and that is where the 24 to 26 decisions came from. | The Collet inventory, section G: "Choice first: which actors count. (a) Kernel and time only; (b) plus other same-uid programs ...; (c) plus hostile remote output", which is Collet charter D4 word for word. The Gripsack inventory's header: "It chooses no objective ... and proposes nothing." | G records, per menu entry: is the ingredient present (with a row id), which failures in the history it would have caught, and what evidence exists. No options, no "choice first". |
| 2 | Nothing was run, so failures that a two-line command shows were reported as readings, or not at all. The Collet charter writer then ran the installed binaries and reproduced six. | The Collet inventory: "Nothing was built or run except the installed binaries' `--help`/`--version`". Collet PR #54, "Failures reproduced while writing". | The inventory agent may run the installed or built binary on temporary files and throwaway processes, never on the owner's real state, and records the command. A suspected failure that is cheap to run is run. |
| 3 | The binary at hand was not the code that was read. | The Tympan inventory: "`tympan 0.12.2` ..., older than the code read". The Gripsack inventory: installed `grip` 1.7.3, code at 1.7.4. | The header states both versions. A `[run]` row names the version it ran on. Where they differ, a `[run]` result is evidence about that version only. |
| 4 | "Closed" was read as "fixed". | Tympan PR #534: "Closed issues whose fault is still in the code (#453, #461, #462, #466) are listed as open failures, because they were folded into #503 and #506." | Every issue cited has a state from a fixed list: `open`, `fixed in <commit>`, `closed, folded into #N` with `fault still in code: yes / no / not checked`. |
| 5 | Only the doubtful rows were marked ("[U]", "unconfirmed"); everything else read as equally certain. | The Collet inventory ("none found [U]"); rows without a mark are the large majority. | Every row carries `[run]`, `[read]`, `[doc]` or `[inferred]` (see the flow, "Marks"). |
| 6 | Disagreements between prose and code were spread through C, G and I, and the charters turned them into decisions. Only one of the four had a section for them. | Collet charter P1 to P15; Tympan Q14 to Q24; Gripsack section 7. | Section C3 lists every disagreement with an id and the issue it was filed as. They are bugs until someone shows otherwise. |
| 7 | The inventory lived outside the project, so the charter had to carry its facts. | All four were kept elsewhere. More than half of each charter restates them. | Commit it in the project's repository, with stable row ids. |
| 8 | One inventory was read from a work tree with uncommitted edits. | The Tympan inventory: "exported from the worktree ... its uncommitted edits ... were not used". | Read from a clean export of one commit (`git worktree add --detach`), and say so. |
| 9 | Earlier model results sat beside evidence. | Handled well already: section J, "claims only, not used above". | Keep J exactly so. |
