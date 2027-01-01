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
6. **Extra moves for an outside actor make a safety result safer. Extra knowledge or power for the
   tool makes a "can do" result worthless.** In a model of what the tool can achieve, give the tool
   only what it can see and do at that moment.
7. **Do not write `lone sig X extends P`** where `P` is abstract. On Alloy 6.2.0 the other children
   of `P` then get a smaller scope than the command gives, and a check can report no counterexample
   where one exists
   ([Alloy #357](https://github.com/AlloyTools/org.alloytools.alloy/issues/357)). Write
   `sig X extends P {}` with `fact { lone X }`, or give every child its own scope in the command.
