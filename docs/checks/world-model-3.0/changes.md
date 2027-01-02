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

# Fourth round

- The control for a kernel that loses a request did not reproduce at first: the change lost every request. With a kernel that may lose one it does.
- `All_O1_green`, `All_O1_left_out` (`Objectives4`): failed on a claim without a promise, since "its minimum is a `Need`" is true of no minimum in Alloy. `asks` now wants one. The oracle was wrong, and not the tool.
- `All_O2_source`: failed on a red run whose word stands over a tie that had failed. That is a finding; the clause `SaysPassed` was added, and `Without_SaysPassed` keeps the run.
- `GradeAll` first said that the law that looks at its function is also checked. That was not needed and is gone.
- The comparison with Lean: two changed words were not seen because the line was idle beside another one, and one because no case had a base without records. That case was added (`m_gone_no_record`).
- `Protocol4`: a run always ended, and an entry was written at its end. Runs without an end, and entries at admission, came after the first answers; the asserts then ask of the time at which a record was admitted.
- `Objectives3` was removed, with its results; `round3-controls` still reads it from git. `Fourth_without_SameCommit`, `Fourth_without_FromBase`, `Old_no_noise`, `Fourth_old_noise` (`World3`) and `No_kind_dropped_unlisted` (`Stages3`) were removed, since they could find nothing.
- `World3` was run by name and not as a whole. Commands that use none of the changed definitions have their answer from the third round.

# After the fourth round: bases without an order

- **The asserts on lost laws (`lostSinceLast`, `lostInNewLine`, `lostFromBehind`) were too weak.** A time that is absent is in every set of times in Alloy, so a run that was never published counted as a release between, and hid a loss. They now speak of published runs only. Every command of `Protocol4` was run again, and no answer changed.
- `Tips_all` failed four times on the way to the last wording: on that same fault in its own assert; on a commit released after one that has it behind (now refused, `Onward`); on a commit that joins two lines (now counted against both, `HeadLines`); and when a commit without a release behind it was compared with the tips of all in place of those of its line (now both).
- `LineFits`, a rule about which line a run may name, was tried and is not needed beside `HeadLines`.
- "Ended", "not stopped" and "once" were facts of `Protocol4`, or missing; they are switches now.
