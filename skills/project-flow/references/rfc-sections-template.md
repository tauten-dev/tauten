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

## Limits          (proposed, not yet decided by the owner: tauten #358; optional until then)
What this design cannot tell apart or prevent, and what it answers then.
| Limit | The two situations, or the actor's move | What the verb reports or does | What would remove it, and why it is not chosen |
|-------|-----------------------------------------|-------------------------------|------------------------------------------------|

## Tests this RFC owes
| From | Test on the binary | Must fail before the change |
|------|--------------------|-----------------------------|
| CE1  | `tests/objectives/o2_ce1_symlink.rs` | yes |

## Removal (only if the RFC removes or changes something shipped)
What is removed; who uses it today, with evidence (history, scripts, issues, downstream
projects); what replaces it; how a user finds out. The owner decides this section by itself.

## Open questions (in the project's own section of that name, if its RFC template has one)
| Question | Options | Proposed, and why | Against the proposal |
|----------|---------|-------------------|----------------------|
