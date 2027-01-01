# Alloy 6 notes

1. **Fixed and changing state.** Keep identities (`Key`, `Node`, `Commit`) as plain `sig`s. Mark
   relations that change with `var` (`var trusted: set Key`).
2. **Every event constrains every `var` relation.** An event that says nothing about `r'` lets `r`
   change freely. Write `r' = r` where nothing happens.
3. **Allow a step in which nothing happens** (`stutter`), so that finite traces close into the
   loops Alloy needs.
4. **Write each outside actor's moves as events**, beside the tool's own. A fact that forbids a
   move hides the case the check is for.
5. **Show that the honest path exists.** A `run` that reaches each honest step guards against facts
   that contradict each other. It says nothing about the asserts.
