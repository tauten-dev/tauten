# Wording that the trial model suggests

Proposals, not decisions; the owner decides, and the charter is not edited here. Evidence is a command of `models/relational/tauten-world/`, argued and checked for the worlds listed.
"3.0" says whether the draft architecture (#406) already settles the point; a point it settles still needs the charter's word, because the charter is what the owner signs.

## Changes to the decision rows

| # | Where | Proposed | Evidence | 3.0 |
|---|---|---|---|---|
| W1 | D6 | Name locks, markers and the pin in an option: "(a) policy, **locks, markers and the version of tauten that a product pins**"; "the comparison is made **by the version pinned at the base**" | `P_O3run_D6c_O_against_sentence__all`: a counterexample. `Pin__P_all`: with the comparison left to the pinned version, a pin lowered to 2.x is counted by nobody; `Pin__3_all`: none found | decided: the pin is an entry, the base's tool compares; no lock and no marker is left |
| W2 | D2 (b), (c) | "each function is answered for **or waived; a waiver is printed and counted**". Start (b) with "a, and" | `OneWorldFn_D2c_D4c_not_waived`, `PlainRefuser_D2c_W_not_waived`: no green; `Waiver_Reachable`. `Limit_FailedClaimGreen` | decided: waivers; every law that is there is owed |
| W3 | O1, O2, D2 (b) | "answers for" means: an accepted statement that **depends on** the function, not one that names it | `NoDependence__O1green_D2c_N`: a counterexample; `_W`: none found | decided per function (adequacy), not per statement: see `disagreements.md` E3 |
| W4 | D2 (c) | "a decision" is every function whose result type has finitely many kinds of answer, and **each** kind has a case; or: say that (c) does not ask it of functions outside the kernel | `Limit_MeantDecision`, `PlainRefuser_D2c_W_not_waived` | decided: rule NV, for every crate that may perform no effects |
| W5 | D5 (c) | "both bases **as the Buildbot recorded them**; a commit with neither base counts everything that is relaxed" | `C_O3_run__without_HistoryKept`, `__without_StoreKept`; `Orphan_run__none` | half: the last release yes; where a branch started is still read from the repository |
| W6 | D5 (c) | "the count a release shows is made **against the release before it**, not against the last one when the run was made" | `C_O3_release__without_NoReleaseBetween`, `A_listed__without_NoReleaseBetween` | open |
| W7 | O3 | "a loosening is a change that **may** let more pass"; harmless changes are counted too | `SameChange__some`, `P_O3_D6d_only_weaker__all` | decided: "incomparable" |
| W8 | O3, D6 | Say whether these count: a list that is no longer read, a function that is gone or no longer has a refusing type | `Limit_UnreadList`, `Limit_Subject` | decided: untied files and subjects are entries |
| W9 | O3, D6 (b) | "a check **whose text changed**", not only one that is gone | `CutProduct__3_all`: 3.0 as drawn does not see it | **against**: 3.0 has no entry for it |
| W10 | O2, D4 | "every list a verdict reads is derived, tied, **or printed as not tied and counted**"; a tie counts only if this run saw it fail when the two were parted | `A3_Verdict_Source` against `A3_Tied_Or_Printed`; `Limit_IdleTie` | decided: three states, both halves run every time |
| W11 | D3 (a) | Its note "cannot be met: the first actor writes it" is too strong: a run that compares the file with what it found has none found, for green runs | `D3a_compare_green__none`, `D3a_compare_all_runs__some` | moot: 3.0 takes (c) |
| W12 | O1 | "green" names the strength it was reached at; a release rests only on the full one | `A3_Green_any_tier` | decided: tiers |
| W13 | O1 to O3 | They are met by a tool that is never green. Say that it is meant, or add that a product that meets everything gets its green | `Limit_NeverGreen` | open: quiet progress of tauten itself (page 11) says it ends, not that it is green |
| W14 | none | A fix dropped without a test needs its own line (brief guard G1) | `Fix__P_all`, `Fix__3_all` | open, and said so |

## Assumptions the charter does not have

Each in the charter's manner, with the run that fails when it alone is taken out. Without them, **no** objective of O1 to O3 is free of a counterexample under M1 to M3 (every `P_*__M` in `Options.als`).

| # | Proposed sentence | Fails without it | 3.0 |
|---|---|---|---|
| N1 | A result that the owner reads was printed by tauten; nobody else wrote it. Or: the owner reads results on the build server only | `VF_*__some`, `C_green__without_PrintedByTool` | the second form (10.4) |
| N2 | Every release rests on a run of the build server, with the version its commit pins | `C_O3_release__without_ReleaseOnBot`, `Limit_ReleaseNoRun` | a rule of the server (07, step 6) |
| N3 | The build server knows every earlier release of a product and the commit of each | `C_O3_run__without_StoreKept` | T12 |
| N4 | The repository shows where a change left the main line | `C_O3_run__without_HistoryKept`, `A_counted__without_HistoryKept` | not listed |
| N5 | No release comes between a run and the release that rests on it (or W6) | `A_listed__without_NoReleaseBetween` | not listed |
| N6 | What a prover reports a theorem to depend on, and to rest on, is so and is all | `C_green__without_DependenceSeen`, `C_strength__without_RestsSeen` | the first replaced by adequacy; the second in T6 |
| N7 | A case that was run and answered "yes" shows that the function says yes | `C_green__without_CaseSeen` | T1, T6 |
| N8 | A tie that was seen to fail on a parted copy, and passes, would have failed on the difference there is | `C_strength__without_TieCatches`, `__without_PartSeen` | a limit (8.6), not in the list |
| N9 | Two different statements have two different hashes | `C_O3_run__without_HashesDiffer` | T11 |
| N10 | The version of tauten that a commit pins is a tauten | `A3_Green_any_pin` | not listed; the change of pin is counted |
| N11 | The same inputs give the same result; or a red result is kept | `N_rerun_until_green`, `A_theoremN__without_Stable` | a hypothesis of page 12, and 12.3 breaks it |

## The three new requirements

The owner's decisions of 1 January 2027, put in charter wording.

| # | As | Proposed sentence | What the model says |
|---|---|---|---|
| R1 | objective, under O1 | **Nothing is opt-in.** What a product owes follows from its source and from the relaxations written in it. Leaving something out never makes a result better, and every relaxation is in the result and in the count | `PrincipleN_functions`, `A3_AllAnswered`: none found. `PrincipleN`, `TheoremN`: counterexamples to the stronger sentences on page 10. In the charter's own D2 (b) what is owed follows from marks and lists |
| R2 | objective, under O3 | **tauten is checked in stages.** No release of tauten rests on the word of that release: the version before it, a fixed start that is not tauten, and planted faults judge it, and the two versions agree claim by claim on tauten and on two products | `Circle_self_only`, and `Only_*` for what each judge adds. `Full_prev_right`: it is not a guarantee; say "what no planted fault, product or law touches stays unseen" |
| R3 | assumption or limit | **3.0 stands beside 2.x.** Objectives are stated for results of 3.0. A product that still pins 2.x has 2.x's results, and its first 3.0 release has no base: everything relaxed in it is listed once | `VV_*__none`, `Others_Present`, `Limit3_FirstRelease` |
