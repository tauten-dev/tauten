# Executable Completeness Basis Templates

Grounded in Collet $\mathcal{B}_2$ (`collet/docs/basis/{tools,tasks}.toml`, `collet/tests/basis.rs`)
and Gripsack $\mathcal{B}_{\text{grip}}$ (`gripsack/docs/rfcs/2026-12-31-model-and-completeness-basis.md`).

## 1. Stage-Counting & Carrier Rules

- **Forbidden untyped carriers:** Reject `"None"`, `"Any"`, `"SchemaJSON"`, or `""`. Every
  operator edge must connect concrete typed carriers (e.g., `Rec<port>`, `UnifiedPatch`,
  `Loc`, `Block`, `PlanDigest`, `EditorSession`).
- **Stream vs Envelope distinction:** A JSON object wrapping an array (`{"items": [...]}`)
  is **not** `Stream<Rec<s>>`—it forces a `jq` unpacking stage ($+1$). Streaming JSONL
  (one schema-locked record per line) is `Stream<Rec<s>>`.
- **Stage counting ($k \le 3$):**
  - Each invoked domain tool process (including reshaping glue such as `jq`, `cut`, `awk`,
    `sed`) counts as **1 stage**.
  - Zero-fork shell argument passing (`xargs -r`, shell handoff helper `__edit_loc`, `cd`)
    counts as **0 extra stages**.
- **Closure filters on edges:** Any operator with `scrapes_structured_prose = true`,
  `requires_retype = true`, or `violates_c4 = true` is excluded from valid BFS paths.
  Explicitly audited opt-in extractors (e.g., compiler-error `Loc` extraction for tools
  without JSON output) must sit on a small, closed allowlist.

## 2. Starter `docs/basis/tools.toml`

```toml
# Declarative typed-morphism graph for Basis B.
# Embedded via include_str! in tests/basis.rs (effects = []).

[[tool]]
id = "my_tool"
tier = "tier1"          # tier1 | borrowed
position = "below"      # inside | below | above (or domain substrate)
status = "shipped"      # shipped | planned_m2 | planned_m3
plane = "HM"            # H (interactive) | M (pipe/machine) | HM (coupled)
summary = "Short single-sentence physical responsibility"

[[tool]]
id = "borrowed_giant"
tier = "borrowed"
position = "below"
status = "shipped"
plane = "M"
summary = "Existing vetted CLI kept permanently outside Tier 1"

[[operator]]
id = "my_tool.list_jsonl"
tool = "my_tool"
input = "DomainQuery"
output = "StreamRec<Item>"
status = "shipped"
scrapes_structured_prose = false
requires_retype = false
violates_c4 = false

[[operator]]
id = "my_tool.pick_item"
tool = "my_tool"
input = "StreamRec<Item>"
output = "SelectedRec<Item>"
status = "shipped"
scrapes_structured_prose = false
requires_retype = false
violates_c4 = false
```

## 3. Starter `docs/basis/tasks.toml`

```toml
# External catalogue of real daily workflows (never derived from today's AST).
# Each milestone moves named tasks from expected_now = false -> expected_target = true.

[[task]]
id = "T01"
name = "Select a live item and apply a race-free action without jq"
start_carrier = "DomainQuery"
goal_carrier = "ActionApplied"
max_k = 3
expected_baseline_pass = false
expected_target_pass = true
witness = ["my_tool.list_jsonl", "my_tool.pick_item", "my_tool.apply_stdin"]
```

## 4. What `tests/basis.rs` Must Assert

Keep the test 100% pure (`effects = []`, `#![forbid(unsafe_code)]`) by reading both files
with `include_str!("../docs/basis/tools.toml")` and `include_str!("../docs/basis/tasks.toml")`:

1. **Carrier hygiene:** Zero operators or tasks use forbidden untyped carriers; every
   operator references a declared `tool.id`; every `audited_loc_extractor = true` is on
   the explicit allowlist.
2. **Real BFS reachability (not witness string matching):** Run shortest-path BFS from
   `task.start_carrier` to `task.goal_carrier` over all closure-valid operators available
   at each milestone (`<= milestone`), verifying `dist <= task.max_k` matches
   `expected_*_pass` exactly—and verify the declared `witness` chain is itself type-valid
   and within `max_k`.
3. **Tier 1 irredundancy:** For every `tier = "tier1"` tool `T`, remove all operators owned
   by `T` and re-run BFS across the target milestone. Assert that **at least one** catalogue
   task becomes unreachable within `max_k`. If removing `T` breaks zero tasks, `T` is
   redundant and fails admission.
4. **Honest baseline tracking:** Track the exact count (`18 / 26 -> 24 / 26 -> 26 / 26`,
   or `13 / 28 -> 28 / 28`) across milestones so regressions fail CI immediately.
