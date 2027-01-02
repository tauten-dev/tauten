<!-- converted -->
# 16 Decisions taken for the owner

Map: [3.0](../3.0.md).

**In short.** Some questions of this design are the owner's: they trade one good against another, or commit the owner's time. None of them waited. Each was decided on the evidence there is, and work went on from it. This page is the list, so that the owner can review it in one sitting.

**Every row is provisional.** A row is a proposal that work rests on. It is not the owner's answer, and becomes one only when the owner rules on it. Nothing here is a release, a tag, a signature on a charter, a removal, or anything that a security policy reserves. Those wait.

## On whose word

| The owner's words | When, and to whom | What they cover |
|---|---|---|
| "please don't be blocked on rfcs or merges like you have my blessing for accepting / merging" | 1 January 2027, to the coordinating session | accepting RFCs and merging pull requests in this work. Not releases, tags, signatures on a charter, or removals |
| questions should come with recommendations, written into the documents, "so that I can review everything later" | the same day, the same session | the form of this page |

The first sentence lets this design be accepted and merged with the rows below in it. It does not answer them. If the owner sees a row otherwise, the last column says how to go back.

## The table

Rows 1 to 5 were put to the owner in the first draft as recommendations. Rows 6 to 16 came up since.

| | Question | Decided, provisional | Evidence | What rests on it | What would reverse it, and how it is undone |
|---|---|---|---|---|---|
| 1 | Which engines stand behind a claim about all inputs? | The verifier gives `verified` and is the default for laws of kernel functions. The route through Lean gives `proved`, and is owed for tauten's own kernels and stage 0. A bounded model checker is not required | one bake-off on one kernel: 9 s and about 500 lines, against 459 s and 8,660 lines | [part 4](04-laws.md), [part 11](11-tauten-under-itself.md), the minimums of row 2 | any of the four measurements of [part 4](04-laws.md); two answers on one input in twenty runs; or the first products hold code that the verifier cannot read. An engine is an adapter, so the default is changed in the table of minimums |
| 2 | How strongly must each kind of claim be shown for a release? | The table of [wiki 12.2](../../wiki/3.0/3.0-12-Tiers-and-cost.md): a decision or a step function for all inputs; another law on samples with a stated number and seed; a claim about the world explored at the full bound, with its replay as a claim of its own | follows from row 1. In Lean the first table did not rise from tier to tier, and this one does | the judge's input, every manifest | row 1 falls. Then samples are the floor, and each such claim is counted |
| 3 | How long may each tier take? | 10 s after an edit and 90 s from nothing; 60 s; 10 min; 60 min. **A run past its time has no verdict. It is not red, and it is never green.** A budget is an entry, so raising one is counted | an agent's loop without a limit is how 0.x reached 3 h 47 min. Several figures behind the numbers are estimates ([#458](https://github.com/tauten-dev/tauten/issues/458)) | [part 12](12-tiers-and-cost.md) | the required shape of the first product does not fit the hour of the last tier. Then the owner sets that one number again, and the count shows it |
| 4 | What does a count above 0 do at a release? | It does not block. The release waits for one acknowledgement, stored on the server with the hash of the list, and the count is printed with the release | the owner asked for a number to read and not a diff | [part 7](07-ratchet.md), row 13 | a fault is traced back to an entry that was acknowledged. Then entries of that kind are approved one by one |
| 5 | **Reversed.** When may a product move to 3.0? | **No product, old or new, before the entry tests exist and pass** ([#403](https://github.com/tauten-dev/tauten/issues/403)). Until then products on 2.x keep their pin, 2.x gets no work, and each prints the known faults of its checker | the first draft let products without code start early. That contradicts the repository's own rule in `AGENTS.md`, and a new checker that nobody tried on the known faults earns no trust | the [build order](13-frame.md), the plans of the products | "green with nothing checked" is met live in a product that matters. Then that product moves first, after the entry tests |
| 6 | Where must a value have a type that says something? | Where it comes in from outside, and nowhere else. The mark for a type that says nothing is gone | under the first rule eight of ten wrappers said nothing, and the design's own examples were red | Rule B, [wiki 3.4](../../wiki/3.0/3.0-03-Constructs.md) | at least half of the wrappers that the first rule forces on the first three products state something. Then the wider rule comes back |
| 7 | **Amended.** What of a claim is held against later releases: the minimum, or what was shown? | What was shown, whole: its coverage, its engine **and the assumptions it was shown under**. Each record of the base needs one in the candidate that is at least as strong | in Lean: with the minimum alone, a claim falls from all inputs to 1,000 samples with a count of 0; without the assumptions, a new assumption goes unseen | [part 7](07-ratchet.md) | it makes a change of engine impossible to land. Then coverage alone is compared, and a new assumption is an entry by itself |
| 8 | Is a tree green when everything in it is waived? | No, it is red | it has shown nothing | the judge, [part 6](06-verdict.md) | a product with a real use for it |
| 9 | Does the last tier use records of earlier runs? | No | a fault in a key can then not qualify a release, and the key was wrong in four ways that Lean shows. What the hour then holds is not measured | [part 12](12-tiers-and-cost.md) | the last tier from nothing does not fit its hour. Then only engines whose input is a directory of its own may reuse |
| 10 | Floats, hashed maps and async code in a kernel crate; editions before 2024? | Each is `unknown`, and edition 2024 is required | programs of the corpus break the statements with each, and "none" is what a rule can decide | the lists of [part 2](02-effects.md) | a product that matters needs one. Then it gets a type of the library, with a model and programs that try it |
| 11 | A dependency that is not under tauten? | It is read for its effects, and is one counted entry | otherwise moving code out of the workspace takes obligations away unseen | [part 10](10-nothing-is-opt-in.md) | the count of a small product is mostly these. Then common crates get a qualified set |
| 12 | Where does a definition live? | In Lean now. From milestone 1 in the Rust, with the Lean definition shown equal to it | two copies had parted in many places before there was one source | `spec/3.0`, [wiki 13.1](../../wiki/3.0/3.0-13-The-design-under-its-own-rules.md) | the proof that they are equal takes more than about 1,000 lines for the judge, or the translator cannot read the crate. Then the law in Rust becomes the source |
| 13 | Is a red result remembered? | Yes, in a **ledger** on the build server. See below | tauten's world model ([#404](https://github.com/tauten-dev/tauten/pull/404)) finds two ways to a count of 0 without it | [part 7](07-ratchet.md), the server's job | the two prices below are too high in use. Without the ledger both ways are open again |
| 14 | Does a typed character need a type that says something? | No rule yet. For now it is refused bare like any other. Proposed: a type of the library for a raw value, and the result prints how many positions hold one | 1 of 8 positions in the three example products | Rule B, [#447](https://github.com/tauten-dev/tauten/issues/447) | there are many such positions in real products. Then a bare one is allowed and counted |
| 15 | Does a green run need a claim that something checked? | Not yet decided in the definitions, where one claim by its form is enough. Proposed: yes at the last tier, no before it; the result prints the number of both | [wiki 9.3](../../wiki/3.0/3.0-09-Trusted-base.md): the smallest green run starts no engine | nothing yet ([#461](https://github.com/tauten-dev/tauten/issues/461)) | the owner's answer. Until then the judge is as on [wiki page 6](../../wiki/3.0/3.0-06-Verdict.md) |
| 16 | What may a result say of a claim that rests on a text not tied to the Rust? | Never "verified", nor any other label. It says "held, against" and names the text | the model finds the word standing over a text that differs from the Rust. In Lean the label of the evidence alone allows it | [wiki 8.5](../../wiki/3.0/3.0-08-Derive-and-compare.md) | the word is taken back for a text whose tie is only late, if that turns out to be common |

## What waits for the owner

These are not in the table, because nobody may decide them for the owner. They are rows of the charter, in pull request [#375](https://github.com/tauten-dev/tauten/pull/375), with a proposal and the evidence against it.

| Row of the charter | The question | Why it came up |
|---|---|---|
| D8 | Must a product without a fault get green? | as worded, the objectives accept a tool that is always red |
| D9 | Must a harmless commit have a count of 0? | as worded, they accept a tool that counts everything |

One more question is the owner's, and no row of the charter has it yet: **must an acknowledgement pass through something that an agent does not hold?** The design says that only the owner acknowledges. But an agent that works for the owner has the owner's credentials, and no rule on the server tells the two apart. If an agent can acknowledge, refuted code can be released and the owner has not read it. Until the owner answers, this is a row of the trusted base (T24, [wiki 9.1](../../wiki/3.0/3.0-09-Trusted-base.md)). **The recommendation** is yes: a key that has to be touched, or a page that asks for a second factor. It costs the owner a few seconds for each release with a count above 0, and nothing for the others.

The design gives both D8 and D9, for what it defines: the judge's specification leaves one function, and a manifest that did not change has a count of 0. But the objectives do not ask for either, so a later change could take them away and break nothing that was signed.

## Row 13: the ledger

**What goes wrong without it.** A commit is red at qualification, and the same commit is run again until other samples make it green. Or a law is refuted on a branch, the law is taken out, and the release has a count of 0. In both, the tool knew and forgot.

**Decided.** For every run at the last two tiers, however it ended, the server keeps each obligation that the run did not see met, whatever the reason: a counterexample, nothing shown, a job without an answer, records that conflict. An entry is kept with its whole promise, its tasks and the code of its function. It binds every later candidate, whatever commit it is on, until a qualified commit has listed it and the owner has acknowledged that list. The exact definition is in [wiki 7.8](../../wiki/3.0/3.0-07-Ratchet.md).

**What it is worth.** A bounded search with merges found no counterexample for up to 5 commits and 5 runs, with at most 4 of everything else. The sentence that was searched: take an obligation that a server run at tier c or d did not see met, for whatever reason. It is not followed by a release with count 0 in which that function has the same code under the same name while the promise or its tasks were dropped or changed, unless the refuted code was in a commit whose list the owner acknowledged. That is a search and no proof, larger histories were not looked at, and the search is not among the checks here ([#464](https://github.com/tauten-dev/tauten/issues/464)).

**What it costs.**

- An author who mends a wrong law and not the code is counted, unless the code also passes the old law.
- A branch that does not have the function at all gets the entry listed, and needs one acknowledgement. To exempt it would open the way by renaming again.
- The ledger only grows until the owner acknowledges, and each mended entry stays as one replay at the last two tiers. What that takes of their time is not measured. It is open, for the build ([#463](https://github.com/tauten-dev/tauten/issues/463)).

**What it does not do.**

- A law that no run of the server ever saw can be removed in silence.
- The refuted code under a new name is not counted, when the old name gets code that passes.
- In a run that is red for another reason, a claim that was met is in no ledger. Dropping it later does not hide anything that was not met.
- A first demand on a function can be met by one claim about its form. That green can mean little, and what guards it is what the program owes by itself.
- Runs on a developer's machine are not kept. And the server is trusted to keep the ledger (T12).

## Open, and not decided for the owner

One question has no proposal that the evidence carries. A **case** is asked for each outcome of a decision, so that a function that always refuses cannot pass ([wiki 4.3](../../wiki/3.0/3.0-04-Laws.md)). The outcomes are read off the type of the answer. In three programs the decision is hidden where no type shows it, and a function that never says one of its answers is accepted:

| Program | What is hidden |
|---|---|
| `n-status-code` | a number as the answer, 0 for yes and 1 for no, that is always 1 |
| `n-list-of-answers` | a list of yes and no that is always yes |
| `n-below-boundary` | an answer inside a type that holds itself: after the first, always yes |

<!-- code attacks/corpus/n-list-of-answers/src/main.rs#check -->

```rust
/// Which entries are within the limit?
pub fn check(entries: &[u32], limit: u32) -> Vec<bool> {
    let _ = limit;
    vec![true; entries.len()]
}
```

<!-- end -->

<!-- stmt NV.not-asked -->

**NV.not-asked** (open). 4.3 and 4.8: outcomes that no position shows: a number used as an answer, an answer inside a collection, an answer below a type inside itself. Settled by a rule that finds them in the type, or by a decision that kernel functions may not answer so; the second needs a count of how many do. [#451](https://github.com/tauten-dev/tauten/issues/451).

Tried against 3 programs of the corpus. This is no proof.

<!-- end -->

Two ways are open. A rule can look for outcomes in such types, and will miss some. Or a kernel function may not answer in such a type at all, and then real code has to change. How much code is not known: nobody has counted such answers in the products that exist. **The recommendation** is to count first ([#451](https://github.com/tauten-dev/tauten/issues/451)), and to refuse such answers if the count is small. Until then the result should print each of them.

## The strongest points against

- **Rows 1 and 2.** One trial, by one builder, on one protocol whose proof in Lean already existed. A green release of every product would depend on one verifier. If it is unstable, every gate flickers. The weaker floor, samples with the verifier encouraged, keeps products moving and leaves their most important functions shown on samples only.
- **Row 3.** The explorer was measured on a reduced world. The first product may have no verdict for reasons of time on its first day, and its way out is a weaker bound, which loosens.
- **Row 4.** An acknowledgement is a click, and a long list trains clicking. Row 13 makes the list longer.
- **Row 5.** For months products run on a checker with known faults, and nobody gets to try 3.0 on real code early. What is learned late is learned at a higher price.
- **Row 6.** A named type also keeps two numbers from changing places, whether or not it states something. Between two functions of a program that is given up.
- **Row 9.** The last tier may not fit its hour, and that is only known once it is built.
- **Row 15.** A product that decides something owes laws and cases already, so the rule would only reach products that decide nothing.
- **Row 16.** A reader sees no label where a proof exists, and sound results lose a word with the unsound ones.
- **Row 13.** It has more rules than any other part of the ratchet, and each was added because a search found a way round the ones before.
