Checked: sketch: nothing checked | candidate: <gates passed>; argued N, unprobed N, open N   (under the RFC's title)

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
| Objective | Does its check name anything in the delta? | Run before | Run after |
|-----------|--------------------------------------------|------------|-----------|
| O2 Safety | yes: `apply`                               | CE1, CE2 (report link) | CE1 gone; CE2 gone; none new, scope 5, 8 steps (report link) |
| O1 Closure| no                                         | —          | —         |

## Limits
What this design cannot tell apart or prevent, and what it answers then.
| Limit | The two situations, or the actor's move | What the verb reports or does | What would remove it, and why it is not chosen |
|-------|-----------------------------------------|-------------------------------|------------------------------------------------|

## Tests this RFC owes
| From | Test on the binary | Must fail before the change | Cheapest cheat, and what rejects it |
|------|--------------------|-----------------------------|-------------------------------------|
| CE1  | `tests/objectives/o2_ce1_symlink.rs` | yes | refuses every path; the test also applies to an ordinary file |

## Removal (only if the RFC removes or changes something shipped)
What is removed; who uses it today, with evidence (history, scripts, issues, downstream
projects); what replaces it; how a user finds out. The owner decides this section by itself.

## Evidence for this design            (not in the 70 lines; rules: step-4-candidate.md)
| Gate | Result, with its run | or `not applicable: <why>` |
|------|----------------------|----------------------------|
| Definitions in a checker | <file, at commit; result; scope> | |
| Probes | <how many; the rows are below> | |
| Walking skeleton | <branch, command; verbs that could not be written> | |
| Seam trace | <link, or the table here; rows that differ> | |
| Cheapest cheats | <below, and beside each law> | |
| Marks; snippets compile, examples run | <the gate's command> | |
| Attack | <another maker's model, or a fresh agent; rounds; taken, refused, open> | |

| Assumption | Probe | On (platform, version) | Seen to fail |
|------------|-------|------------------------|--------------|
| A1 | `probes/A1-rename-atomic` | <...> | <the run where it was broken> |
| A2 | `unprobed`: <why> | — | — |

| Assert, law or theorem | Rests on: definitions, charter rows, scope | Unlisted premises | Cheapest cheat | Rejected by |
|------------------------|--------------------------------------------|-------------------|----------------|-------------|

| What the model cannot say | Goes to: probe, skeleton, replay, or `unchecked` |
|---------------------------|--------------------------------------------------|

## Open questions (in the project's own section of that name, if its RFC template has one)
| Question | Options | Proposed, and why | Against the proposal |
|----------|---------|-------------------|----------------------|
