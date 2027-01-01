# Wording that the trial model suggests

Proposals, not decisions; the owner decides. Evidence is a command of `models/relational/tauten-world/`,
argued and checked for the worlds listed. Nothing here is in force.

| # | Where | Proposed | Evidence |
|---|---|---|---|
| W1 | D6 | Name locks, markers and tauten's pin in an option: "(a) policy, **locks and markers** ... (c) b, tauten's own checks, **and the version of tauten that a product pins**; the comparison is made by the version pinned at the base" | `Lock__O3_D6c_O`, `Marker__O3_D6c_O`, `Pin__O3_D6c_S`: counterexamples. `G_Pin`: none found with the pin counted. `Pin_to_old_tool`: the lowered version is the one that runs |
| W2 | D2 (b), (c) | Start with "a, and". Say what a product without kernel functions gets, and a function with only "not tied" statements: for example "green, if the result names each function that no checked statement answers for" | `Limit_FailedClaimGreen`; `NoKernel_D2b`, `OnlyWorlds_D2c_D4c`, `OneWorldFn_D2c_D4c`: no green. With that sentence (`Amendments.als`, `G_*`) green is reachable and eight of the nine faults stay excluded, the pin by W1; the dropped fix does not. Against: green then means less, and #334 asks that zero claims be an error |
| W3 | O1, D2 (b) | "answers for" means: an accepted statement that **depends on** the function, not one that names it. The same for the claims list in O2 | `NoDependence__O1green_D2c_N`, `NoDependence__O2_D4c_N`: counterexamples; `_W`: none found. `HiddenByWorld__O2_D4c_N_W0`: D4 (c) alone stops catching #372 once a world is tied |
| W4 | D2 (c) | "a decision" is every function whose result type has a refusing value, not one that is marked | `Limit_MeantDecision` shows what this leaves out |
| W5 | D5 (c) | Both bases as the Buildbot recorded them, **main's commit too**. As worded, "survives rewritten history (M3)" is so for the release half only | `O3run_D5c__123DB` against `O3run_D5c_release_half__3B` in `Assumptions.als` |
| W6 | Assumptions | Add: "what a run reports as the dependence of a theorem on a function is so" (or make it a demand on the tool, #301); and "a run that a release rests on is made by the Buildbot" | `O1green__12`, `O1aside_D3c__123D`, `Limit_OtherCommit_OwnRunner`: counterexamples without them |
| W7 | O3 | Say that the first release states that it has no base, and that the count is of the net change | `Limit_FirstRelease`, `Limit_TakenBack` |
| W8 | O3, D6 (c) | tauten is checked by its last released version, not by the one under test | `Self_OwnTool_written_by_agent` against `Self_ReleasedTool` |
| W9 | O2 | A tie counts only if this run, or a recorded one, saw the check fail when the two were parted | `Limit_IdleTie` |
| W10 | none | A fix dropped without a test needs its own line (brief guard G1): no result can show it | `Fix__all_recommended_W`, `G_Fix`: counterexamples |
