# Skills

Agent skills for starting or redesigning a project. These are the canonical copies.

| Skill | Use it to |
| --- | --- |
| [project-flow](project-flow/SKILL.md) | find the step a piece of work is at; write the decision brief |
| [world-charter](world-charter/SKILL.md) | take the inventory and write the charter the owner signs |
| [objective-check](objective-check/SKILL.md) | write, measure and replay one check for one signed objective |
| [algebraic-architecture](algebraic-architecture/SKILL.md) | lay out a Rust workspace in rings and give each verification tool one boundary |

**Interim:** the superseded parts are removed; the skills are being rebuilt around
[the flow](project-flow/references/flow.md).

## Using a skill

A skill is a directory with a `SKILL.md` and its `references/`. Copy or symlink the whole
directory to one of these places:

- **One project:** `.claude/skills/` or `.agents/skills/` in the project.
- **Every project of one person:** `~/.claude/skills/` or `~/.agents/skills/`.

For example, from the root of a project, with `TAUTEN_HOME` set to a tauten checkout:

```sh
mkdir -p .claude/skills
ln -s "$TAUTEN_HOME/skills/project-flow" .claude/skills/
```

A symlink follows the checkout; a copy has to be refreshed by hand. Use a copy for anything
committed to the project, since an absolute symlink works on one machine only.

Skills for working on tauten itself are in `.claude/skills/`, not here.
