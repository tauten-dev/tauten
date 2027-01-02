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
   that contradict each other. It says nothing about the asserts, and a fault
   that turns only runs red [does not count](model-rules.md#every-fault-turns-a-check-red).
6. **Extra moves for an outside actor make a safety result safer. Extra knowledge or power for the
   tool makes a "can do" result worthless.** In a model of what the tool can achieve, give the tool
   only what it can see and do at that moment.
7. **Do not write `lone sig X extends P`** where `P` is abstract. On Alloy 6.2.0 the other children
   of `P` then get a smaller scope than the command gives, and a check can report no counterexample
   where one exists
   ([Alloy #357](https://github.com/AlloyTools/org.alloytools.alloy/issues/357)). Write
   `sig X extends P {}` with `fact { lone X }`, or give every child its own scope in the command.

## Running under the shared cap

Run Alloy only through `alloy-capped`. All its runs on the machine share one memory and CPU limit.

1. **Your run may wait for a turn.** It prints that it waits. Do not kill and restart it: it would go to
   the end of the queue. The wait does not count against the referee's `--timeout`. Status 75 means
   that no turn came and nothing was solved.
2. **Do not set `ALLOY_MEM_MAX`, `ALLOY_CPU_QUOTA` or `ALLOY_RUNS_MAX` for one run.** The limits are set
   once for all callers, and another value is ignored with a warning. `alloy-capped --limits` shows them
   and what is running and waiting. With one of the variables set it changes the limit for everybody, so
   agree on that first.
3. **A solve that was killed, timed out or never started is no result**, neither SAT nor UNSAT. In a
   direct run that is any status but 0, such as 137 for a kill, and also status 0 without a progress line
   for the command that ends in `SAT` or `UNSAT`. The referee names these under "Solves without a result"
   and exits 3 while one is left. Run it again with the same `--out`, and with a higher `--timeout` if
   one is a `timeout`: that is cached, and the same limit gives the same answer. Never report such a
   check as passed or its mutant as killed.
4. **A direct run has no memory watchdog.** The referee ends a run at 4 GB; a direct run has reached
   5.4 GB, and can get the runs of others killed. The wait for memory pressure to fall does not prevent
   that. Prefer the referee, and start a direct run under `timeout`.
5. **Do not suspend a run** (Ctrl-Z). Waiting, it loses its place; solving, it keeps its turn from others.
6. **The first run on an old `--out` solves again.** Results and timeouts cached before the referee
   required a progress line are not used, because they do not show that the command was solved. This
   happens once. Do not rely on an old report made with `--solver CNF`, `KK` or `electrod.elo`: these
   solve nothing, and every check was reported as UNSAT.
