Checked: sketch: nothing checked | candidate: <gates passed>; argued N, unprobed N, unchecked N, open N   (under the RFC's title)

## Why                                           (at most 8 lines)
Serves:    T3 (brief), or fixes CE2 of check O2 (docs/checks/O2-safety.md).
Does not:  <what it deliberately leaves out>

## World delta                                   (a table; "none" is a valid answer)
| Kind   | Row                         | Change                         |
|--------|-----------------------------|--------------------------------|
| verb   | `apply --expect DIGEST`     | added; reads plan, writes home |
| entity | Plan digest                 | added                          |
| actor  | —                           | none                           |
| objective / parameter / assumption | —            | none                           |

## Effect on signed objectives
| Objective | Found by the selection (step-4-candidate.md, 2b)? Through what? | Run before | Run after |
|-----------|--------------------------------------------|------------|-----------|
| O2 Safety | yes: `apply`                               | CE1, CE2 (report link) | CE1 gone; CE2 gone; none new, scope 5, 8 steps (report link) |
| O1 Closure| no                                         | —          | —         |

## Limits
What this design cannot tell apart or prevent, and what it answers then.
| Limit | The two situations, or the actor's move | What the verb reports or does | What would remove it, and why it is not chosen |
|-------|-----------------------------------------|-------------------------------|------------------------------------------------|

Exercised: workloads <...>; schedules <...>; old data <...>; combinations of versions <...>. Nothing else was.

## Tests this RFC owes
| From | Test on the binary | Negative control: `regression` (fails before the change) or `planted` (the faulty implementation, and who chose it) | Cheapest cheat, and what rejects it |
|------|--------------------|---------------------------------------------------------|-------------------------------------|
| CE1  | `tests/objectives/o2_ce1_symlink.rs` | regression | refuses every path; the test also applies to an ordinary file |
| T3, new | `tests/apply_expect.rs` | planted: ignores the digest (the reviewer) | always refuses; the test also applies a plan whose digest matches |

## Removal (only if the RFC removes or changes something shipped)
What is removed; who uses it today, with evidence (history, scripts, issues, downstream
projects); what replaces it; how a user finds out. The owner decides this section by itself.

## Evidence for this design            (not in the 70 lines; rules: step-4-candidate.md)
| Gate | Result, with its run | or `not applicable: <the condition that is false>; <row of the delta, or "world delta: none">` |
|------|----------------------|----------------------------|
| Probes | <how many; the rows are below; the list compared with what the skeleton touched> | |
| 2a The design's statements in a checker | <file, at commit; result; scope> | |
| 2b The objectives asked of its definitions | <world model, at commit; each objective with its result; scope> | |
| Walking skeleton | <branch, command; verbs that could not be written; one behaviour directly and under the design: lines, time> | |
| Seam trace | <link, or the table here; rows that differ; the case run through each hand-over; for a tool that judges, who computes each input; for a model, its guards and fields against the design> | |
| Cheapest cheats | <each of the list, with its witness> | never |
| Marks; snippets compile, examples run | <the command that runs them> | never |
| Attack | <another maker's model, or a fresh agent; rounds; taken, refused, open; the `Checked` line agrees with the rows> | never |

Evidence rows, one per claim the design relies on. Assumptions and laws have theirs in the two tables after it.

| Claim (a promise, by id) | Depends on | Result, with its run | For revision | If anything under it is missing: conditional on <id>, or out of scope |
|--------------------------|------------|----------------------|--------------|------------------------------------------------------------------------|
| P1 a crash leaves the old file or the new one | A1, A2, L3 | `[run: ...]` for a killed process | <commit> | conditional on A2 |

| Assumption | Probe, and the failure it induced | On (platform, version) | The event happened | Seen to fail |
|------------|-----------------------------------|------------------------|--------------------|--------------|
| A1 | `probes/A1-rename-atomic`; process killed | <...> | <what shows it> | <the run where it was broken> |
| A2 | `unprobed`: <why> | — | — | — |

| Assert, law or theorem | At revision | Rests on: definitions, charter rows, bounds | Unlisted premises | Boundary cases witnessed; for a statement with conditions, the case that meets them | A second mechanism or input? | Cheapest cheats, with what rejects each, and the input where the mechanism passes |
|------------------------|-------------|---------------------------------------------|-------------------|--------------------------|------------------------------|-----------------------------------------------------------------------------------|

| What the model cannot say | Goes to: probe, skeleton, replay, or `unchecked` |
|---------------------------|--------------------------------------------------|

## Open questions (in the project's own section of that name, if its RFC template has one)
| Question | Options | Proposed, and why | Against the proposal |
|----------|---------|-------------------|----------------------|
