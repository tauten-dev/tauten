# Skills

Two agent skills for starting or redesigning a project. These are the canonical copies.

| Skill | Use it to |
| --- | --- |
| [world-first-modeling](world-first-modeling/SKILL.md) | describe a project's world, its adversaries and its laws before designing features |
| [algebraic-architecture](algebraic-architecture/SKILL.md) | lay out a Rust workspace in rings and give each verification tool one boundary |

**Status: draft.** Both will be revised after a pilot of the
[world-model method](../docs/method/world-model-objectives.md). Until then, the warning at the
top of each `SKILL.md` names the parts that are superseded.

## Using a skill

A skill is a directory with a `SKILL.md` and its `references/`. Copy or symlink the whole
directory to one of these places:

- **One project:** `.claude/skills/` or `.agents/skills/` in the project.
- **Every project of one person:** `~/.claude/skills/` or `~/.agents/skills/`.

For example, from the root of a project, with `TAUTEN_HOME` set to a tauten checkout:

```sh
mkdir -p .claude/skills
ln -s "$TAUTEN_HOME/skills/world-first-modeling" .claude/skills/
```

A symlink follows the checkout; a copy has to be refreshed by hand. Use a copy for anything
committed to the project, since an absolute symlink works on one machine only.

Skills for working on tauten itself are in `.claude/skills/`, not here.
