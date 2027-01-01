# The two layers: constructs in product code, and checks over them

Not signed. An agent's analysis behind the entities Construct, Check and Join of the
[world charter](../world-charter.md), and behind task T3 of the brief: "expose user space
constructs that just helps the runtime checks, like the two layers worked in tandum".

Facts are cited by row of the inventory's
[joins file](https://github.com/tauten-dev/tauten/blob/6f0488cc2a9ecf3ae6d37994d4e4fa86bbfd1a9a/docs/world-inventory/joins.md)
(`J`, `MJ`) and of the inventories themselves (`K` constructs, `T3` use by adopters; products
`K01` to `K46`). Nothing here was run. Sections 5 and 6 are proposals for RFCs; each is a
**Recommendation (not a decision; the owner decides)**.

## 1. The layers, in plain words

- A **construct** is something of tauten that a product's code uses: a type (`WriteDir`, `Pool`),
  a macro (`#[refined]`), or a marker that does nothing by itself (`#[startup]`). It lives in the
  product's program.
- A **check** is something that reads the product's code and can turn a run red: a rule over what
  the compiler saw, a proof about a translated function, a test, a search.
- A **join** is a construct together with the check that relies on it. The pair gives what
  neither gives alone.

There is a third route beside them: a kernel crate is translated to Lean and proved. In 2.x the
three routes do not read each other's results, with one exception in `advise` (inventory T1).

## 2. What the pairs give today

Grouped by the pattern. "Alone" is what each side gives without the other.

| Pattern | Construct alone | Check alone | Only the pair | Joins |
|---|---|---|---|---|
| **Made at one place only** | a value with private fields; any code can call its constructor | knows which functions make such values | access to the system is made at named places, so a function without the value in its arguments did not make one | J1, J4, J5 |
| **Use is counted** | input and output | a budget over the calls it knows | each part of the code reaches only the files, network, clock and programs it is allowed | J2, J3, J9, J14, J15 |
| **An obligation that must be met** | nothing: a marker | the drops on every normal path | dropping the value without finishing it is an error | J6 |
| **Not held across a wait** | nothing: a marker | 14 guard types it knows by itself | a product's own guard is treated like a lock guard | J7 |
| **A shape that must not change unseen** | nothing: a marker | compares the shape with a recorded one | a changed field of stored or sent data needs a recorded decision | J8, J33 |
| **A statement in the source** | a check at run time | a translation of the same expression | the predicate that runs is the one a theorem can be about. No proof links a contract to the function's body | J10, J11 |
| **A decision proved once, used by a type** | safe Rust | a proof about the kernel function | a stale handle or stamp is refused by a decision that is proved | J12, J13 |
| **A count that only shrinks** | a recorded number | a fixed limit | old excess passes, new excess fails | J20 |

## 3. Where the pairs are weak

| Finding | Rows |
|---|---|
| A check recognises a construct in five ways. Four are text: a marker alias, the printed path of a definition, a configuration entry, a naming convention. The alias written by hand works as the marker | joins, first table; J4 |
| Constructs with no rule and no proof: `brand`, `Machine` with `WorldDriver` and `Conform`, `publish_atomic`, `FakeFs`, `SharedManualClock`, `tauten::testing`, `EntryName` | joins, section 3 |
| Constructs with a proof and no rule: `Pool`, `StateCell`. No rule reports a hand-written compare in their place | J12, J13 |
| Eleven joins that a document states and the code lacks | MJ1 to MJ11 |
| The rules and the proofs speak about the same kernel crate and neither reads the other's result: no rule knows which functions are proved, or that a caller uses them | J18; #277 |
| Nothing ties the Rust `Machine` to the Lean machine library | MJ6, J24 |
| The library and the checker have versions of their own, joined by a sentence | J29, A13 |
| Of four adopters read, none uses `Pool`, `StateCell`, `Machine` or `publish_atomic` in production. Eleven more constructs and settings are used by none of the four | inventory T3 |
| No document of the 2.0 rewrite describes the two layers as a whole | inventory T2 |

## 4. What this means for the charter

- O1 (an honest result) needs each construct to say what it gives alone, and each check to say
  what it does without its construct. A marker that does nothing alone is honest only if the result
  says whether its check was on.
- O2 (one source) applies to the joins themselves. The table of joins in the agent guide, the help
  texts and the rule pages are copies kept by hand (J31, MJ1 to MJ5).
- O3 (a loosening is counted) covers a removed marker, which nothing notices today (A2).

## 5. Rules for the layers, proposed for RFCs

| # | Rule | Why | Strongest point against |
|---|---|---|---|
| L1 | A check knows a construct by what the compiler says it is, never by text | matching by name failed in both earlier lines (#184, #298) | a product's own type with the same role stays unknown unless it opts in, as today |
| L2 | Every construct states what it gives alone. Every check states which construct it relies on and what it does without it | section 3: seven constructs with no check at all | more text to keep true; it must be generated (L4) or it drifts |
| L3 | A construct with no check, and a check with no construct, are named as such in the result | O1 | a longer result |
| L4 | One table of joins is generated from the code. Guides and help texts are made from it | O2; J31 | the generator is one more program to trust |
| L5 | A construct enters only when two products delete their own copy for it, and leaves when fewer than two use it | four constructs used in production by none of the four adopters read | a good construct may wait for its second user |
| L6 | The library and the checker are one version, or the result says they differ | J29, A13 | adopters can no longer raise one without the other |

## 6. What the pairs could unlock

Each row takes a pattern of section 2 and asks what it would give to a kind of guarantee the
products hold by hand today. "State" says how far this is from existing. None is proposed for
building here, and L5 applies to each.

| Pattern, extended | Would give | Kinds (products) | State |
|---|---|---|---|
| A proved function must have a caller: the facts of the rules meet the list of claims | a theorem counts only if a shipped program reaches its function | K36 (27 rows); seven needs | the two halves exist and are not joined (J18) |
| A statement in the source, at several strengths | one statement for a test, a bounded search and a proof | K01, K02, K05 | the seed exists (J10, J11); the tool waits for the bake-off |
| A step machine with a world written in Rust, explored and replayed | a protocol or a crash checked against the same moves in a model and on the built program | K06, K07, K10, K11, K39 | the trait exists with no check (J22); the tie to Lean is missing (MJ6); not tried |
| Made at one place only, for other values than access | consent that only a person's input can make; a secret that no output accepts; outside text that reaches a screen only through cleaning | K15, K18, K19 | the pattern exists for access only. A tool cannot tell a person's key from injected input |
| No effects, therefore the same answer | a part with no clock, no chance and no environment gives the same output for the same input | K24 (36 rows), for the pure part | the effect rows exist; iteration order is not covered |
| A shape lock on both sides of a seam | what one program emits is what the other reads | K21, K22; seven needs on chains | the lock exists per project; nothing compares two projects |
| An obligation that must be met, for more than values | a child process, a task or the terminal is given back on every way out | K09 | exists for values; unwinding is not seen (J6) |
| A frame as a value, with rules over it | layout, contrast and key tables checked in one place | K27, K28, K30 | three products hold separate copies of the laws and the auditors (products 5.1) |
| A check that a stale result is refused, with a rule that reports the hand-written compare | a result applies only to the thing it was made for | K08 (29 rows) | type and proof exist (J13); no rule; no production use |
