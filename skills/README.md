# Skills

Agent skills for taking a project from "why build it" to checked and proved code. They follow
[the six-step flow](project-flow/references/flow.md). Start with `project-flow`. These are the
canonical copies.

One page to start with: [the card](project-flow/references/flow.md#the-card).

| Skill | Use it to | Step |
| --- | --- | --- |
| [project-flow](project-flow/SKILL.md) | find the step a piece of work is at; write the decision brief, take a design or RFC from sketch to candidate, repair a design that broke, write an amendment | 1, 4, 6 |
| [world-charter](world-charter/SKILL.md) | take the inventory and write the charter the owner signs | 2 |
| [objective-check](objective-check/SKILL.md) | write, measure and replay one check for one signed objective; run Alloy safely | 3 |
| [rust-architecture](rust-architecture/SKILL.md) | lay out Rust crates in rings and choose the evidence each can have | 5 |
| [second-opinion](second-opinion/SKILL.md) | put a design, a charter or a critique to a model of another maker, or to a fresh agent when none can be reached | 2, 4 |

Two old names remain as pointers, because instructions elsewhere use their paths:
`world-first-modeling` (now the first three skills) and `algebraic-architecture` (now
`rust-architecture`).

One check has been run under step 3 (Collet O1, 1 January 2027). Step 4's gates have been run
once, on one design; steps 5 and 6 have not yet been run under these rules, so
the skills that serve them are provisional.

## What is where

A `SKILL.md` is a short procedure: what to do, where to stop, what never to do. Each text has one
home:

- **The method** (the flow, the steps, the menu of objectives): `project-flow/references/`.
  [`docs/method/`](../docs/method/README.md) is an index to it.
- **Templates and their rules:** the `references/` of the skill that fills them in.

## Installing

A skill is a directory with a `SKILL.md` and, for most, `references/`. Install the skills **side by
side**: they link to each other as `../<skill>/`. Copy or symlink the whole directories to one of:

- **Every project of one person:** `~/.claude/skills/` or `~/.agents/skills/`.
- **One project:** `.claude/skills/` or `.agents/skills/` in the project.

For example, from the root of a project, with `TAUTEN_HOME` set to a tauten checkout:

```sh
mkdir -p .claude/skills
for s in project-flow world-charter objective-check rust-architecture second-opinion; do
  ln -s "$TAUTEN_HOME/skills/$s" .claude/skills/
done
```

A symlink follows the checkout; a copy has to be refreshed by hand. Use a copy for anything
committed to a project, since an absolute symlink works on one machine only. A project that follows
the flow needs no copy: it names its brief, inventory, charter and the tauten tag in its `AGENTS.md`
([example](project-flow/references/flow.md#where-things-live-in-a-project)).

*Proposed, not yet decided by the owner:* a personal setup deploys these directories from a tauten
pinned at a tag, so that nothing changes until the pin is raised.
