# Review questions

Ask these of a draft RFC before proposing it to the owner:

- [ ] **No circular yardstick:** Were the tasks in `docs/basis/tasks.toml` gathered from real user/agent pain rather than transcribed from today's subcommands?
- [ ] **No scope-exclusion excuses:** Does any "principle" exist solely to defend a missing orthogonal mode or missing inverse verb (e.g., `adopt` without `release`, `pin` without `drop`)?
- [ ] **No false refinement:** Does every formal model capture consent/refusal, permission bits, path hierarchy, and crash boundaries honestly?
- [ ] **Every memory has C, R, U, D:** Can a user create, list, restore/inspect, and delete every durable artifact without manually editing internal state directories?
- [ ] **No smuggled irreversibility:** Are reversible units (`up`/`down`) separated from explicitly marked one-way triggers?
- [ ] **No dead-end transitions:** Can every valid state transition (including granularity changes like whole-dir $\leftrightarrow$ per-leaf) execute and roll back in one transaction?
