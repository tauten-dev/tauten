# Alloy 6 idioms

1. **Static universe vs. mutable state (`var`):** Keep immutable identities (`Key`, `Node`,
   `Commit`) as plain `sig`s; mark evolving relations (`var trusted: set Key`) with `var`.
2. **Explicit honest + adversary moves + `stutter` in `fact Traces`:** Every event predicate
   must constrain `r'` for **every** `var` relation, and `fact Traces` must include `stutter`
   so finite traces close cleanly into lasso loops.
3. **Positive `HappyPath_*` reachability runs (`expect 1`):** Prove `fact Traces` is consistent
   and exercises every honest transition without vacuity.
