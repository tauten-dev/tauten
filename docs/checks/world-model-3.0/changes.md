# Changed after the first run

- `O1_green` (`Objectives3`): "something was owed that needs a record" failed, on a product with one structural claim. The assert now asks that something was owed; the first form stays as `Worded_checked`, with its counterexample.
- `sees`, `agree` (`Stages3`): a defect that belongs to no kind of claim counted as seen and as listed. `S_repaired` failed on that alone. Now no tool sees it.
- `Nothing_passes_*`, `Red_passes_*` (`Stages3`): some repository of an adopter exists; without one B5 compares nothing.
- `quiet4` (`World3`): a run without a verdict was not looked at, so the rule that keeps its refutations seemed unneeded.
- `Fresh_samples` (`Judge3`): fresh draws are made by the sampler only.
- The first run of the ledger had no trace at all, since every run was given a base. A base may be absent now.
- An earlier message about the ledger's second wording said that nothing gets round "not behind the base". That rule had not been run together with the others. It fails: `Behind_no_merge`.
- Three checks of the fourth wording of the ledger at wider bounds were taken out: two of them, `Fourth_wider` and `Fourth_five`, had none found before merges were added; the third never ended a run. The `Fifth_*` checks ask the same of the last wording, with merges, at the same bounds.
- No run was killed by the memory cap. Runs stopped by hand: earlier states of `Objectives3`, and two long runs of all of `World3`; what they had not answered was run by name on the same definitions.
