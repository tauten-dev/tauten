<!-- converted -->
# 16 Decisions taken for the owner

Map: [3.0](../3.0.md).

**In short.** Some questions of this design are the owner's: they trade one good against another, or commit the owner's time. None of them waited. Each was decided on the evidence there is, and work went on from it. This page is the list, so that the owner can review it in one sitting.

**Every row is provisional.** A row is a proposal that work rests on. It is not the owner's answer, and becomes one only when the owner rules on it. Nothing here is a release, a tag, a signature on a charter, a removal, or anything that a security policy reserves. Those wait.

## On whose word

| What the owner said, in our words | When, and to whom | What it covers |
|---|---|---|
| work should not wait for RFCs or merges; both may be accepted in the owner's name | 1 January 2027, to the coordinating session | accepting RFCs and merging pull requests in this work. Not releases, tags, signatures on a charter, or removals |
| a question comes with a recommendation, written into the document, and is reviewed later | the same day, the same session | the form of this page |

The first line lets this design be accepted and merged with the rows below in it. It does not answer them. If the owner sees a row otherwise, the last column says how to go back.

## The table

Rows 1 to 5 were put to the owner in the first draft as recommendations. Rows 6 to 16 came up after it. Rows 17 to 21, and the change to row 13, are from 2 January 2027: an outside review read the repaired design, and the repairs that followed needed these answers.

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
| 12 | Where does a definition live? | In Lean now. From milestone 1 on in the Rust, each function in the step that builds its crate and the three that decide first, with the Lean definition shown equal to it ([build order](13-frame.md)) | two copies had parted in many places before there was one source | `spec/3.0`, [wiki 13.1](../../wiki/3.0/3.0-13-The-design-under-its-own-rules.md) | the proof that they are equal takes more than about 1,000 lines for the judge, or the translator cannot read the crate. Then the law in Rust becomes the source |
| 13 | **Amended.** Is a red result remembered? | Yes, in a **ledger** on the build server. The ledger is no file of its own any more: the server is one machine, and the ledger is computed from its runs. See below | tauten's world model ([#404](https://github.com/tauten-dev/tauten/pull/404)) finds two ways to a count of 0 without it. For the amendment: an outside review published a stopped run, and one commit twice, under the separate definitions (R07-60 in [`P07.tsv`](../../../spec/3.0/regress/P07.tsv)) | [part 7](07-ratchet.md), the server's job, rows 17 and 18 | the two prices below are too high in use. Without the ledger both ways are open again |
| 14 | Does a typed character need a type that says something? | No rule yet. For now it is refused bare like any other. Proposed: a type of the library for a raw value, and the result prints how many positions hold one | 1 of 8 positions in the three example products | Rule B, [#447](https://github.com/tauten-dev/tauten/issues/447) | there are many such positions in real products. Then a bare one is allowed and counted |
| 15 | Does a green run need a claim that something checked? | Not yet decided in the definitions, where one claim by its form is enough. Proposed: yes at the last tier, no before it; the result prints the number of both | [wiki 9.3](../../wiki/3.0/3.0-09-Trusted-base.md): the smallest green run starts no engine | nothing yet ([#461](https://github.com/tauten-dev/tauten/issues/461)) | the owner's answer. Until then the judge is as on [wiki page 6](../../wiki/3.0/3.0-06-Verdict.md) |
| 16 | What may a result say of a claim that rests on a text not tied to the Rust? | Never "verified", nor any other label. It says "held, against" and names the text | the model finds the word standing over a text that differs from the Rust. In Lean the label of the evidence alone allows it | [wiki 8.5](../../wiki/3.0/3.0-08-Derive-and-compare.md) | the word is taken back for a text whose tie is only late, if that turns out to be common |
| 17 | **Amended.** What is a commit counted against? | With **one baseline** for each repository: the manifest of the last commit that the server merged into the main line, as the server computed it. Every run at every tier and on every branch is counted against it, entry by entry. One event moves it, a merge that the server accepted. A release is a tag on a commit that was the baseline, and moves nothing. Before the first merge it is the empty manifest | the rule before took the tips of several sets of releases, picked by the line that a commit named and by what it had behind it. An outside review of 3 January 2027 found two histories that lose a released law at a count of 0, and two in which a run that nobody read moved the base of the main line (R07-68 to R07-70 in [`P07.tsv`](../../../spec/3.0/regress/P07.tsv)). Now no loss is silent, in every state that the server can reach (row silent-loss, [wiki 7.9](../../wiki/3.0/3.0-07-Ratchet.md)) | the count of every run, and so row 4 | the owner needs two lines at once in one repository. **The price** is under the table |
| 18 | **Amended.** May an older commit be released? | Yes, if it was the baseline once, with a run at the last tier. It is counted against the baseline of now, like every commit. So the owner reads all that was added since | the old rule refused it, for a late release could change what the next one was counted against (R07-63). A release moves nothing now, so nothing is left to refuse. A run is merged once (row publish.once, [wiki 7.9](../../wiki/3.0/3.0-07-Ratchet.md)) | row 17 | fixes of older commits are common, and the owner learns nothing from the long lists |
| 19 | Who may compute what the count depends on? | Only the server and the tool of the base. The type of a value says who computed it, and the count has no argument for what the tool of the candidate says | a tool of the candidate that read the old policy, or the old law, got its number. Now it gets none ([`count-inputs.tsv`](../../../spec/3.0/trace/count-inputs.tsv); rows inputs-by-type and candidates-tool, [wiki 7.6](../../wiki/3.0/3.0-07-Ratchet.md)) | rows 4, 7 and 17; the job of the server in [part 7](07-ratchet.md) | the tool of the base often cannot read a tree that is in order, and there is no number. Then the rule for a changed pin is widened. The limit is below the table |
| 20 | What does a rule about Rust do when it cannot resolve what the compiler would call? | It refuses. A law that branches on the answer it judges is refused and not analysed. Every walk over types has a limit, and so has the text of the outcomes | under the earlier rules seven programs passed that should not, and two had no answer in 60 s ([#486](https://github.com/tauten-dev/tauten/pull/486)). Each rule with what it refuses and its limit is in [`steps.tsv`](../../../spec/3.0/attacks/steps.tsv), and each refusal in [`refusals.tsv`](../../../spec/3.0/attacks/refusals.tsv) | parts [1](01-facts.md) to [5](05-world.md), and every result that says "in the fragment" | **The price:** honest programs are refused. How many on a real product is not measured ([part 15](15-open-measurements.md)). If the first products show a rate that is too high, the dependence through a branch is computed, and the one refusal goes. The others stay |
| 21 | What counts as a witness that a statement speaks of something? | A case in which its hypotheses hold together, and which says what it covers. A rejection is the plain negation of the goal, applied to the wrong implementation that it names. Definitions of the project are opened one level | three empty demonstrations passed before. Under the new audit 82 rows lost their witness ([#487](https://github.com/tauten-dev/tauten/pull/487)), and three statements had a premise that nothing can meet ([#486](https://github.com/tauten-dev/tauten/pull/486)). The rule is in [the formats](../../../spec/3.0/pages/README.md) | every row that says "theorem" | a hypothesis is found two definitions deep that makes a row empty. Ten rows would need a second definition opened ([#487](https://github.com/tauten-dev/tauten/pull/487)). Then the audit opens two levels ([#482](https://github.com/tauten-dev/tauten/issues/482)) |
| 22 | What may the count read of a candidate? | Its manifest, as the tool of the baseline reads it, and nothing that its author chooses beside: no branch, no parent, no named line | each time that the base was picked with something the candidate chooses, somebody found a choice that hid a loss: R07-56, R07-62 to R07-64 and R07-68 to R07-71 in [`P07.tsv`](../../../spec/3.0/regress/P07.tsv) | rows 13 and 17, [wiki 7.9](../../wiki/3.0/3.0-07-Ratchet.md) | a case in which the right base cannot be known without the history. Then what is read comes from the server's own list of merges, and not from the commit |
| 23 | What is counted when the tool cannot compare an entry of the baseline? | That entry, by its name. Fifty such entries count fifty | one entry for the whole manifest would let fifty deletions go with a new tool at a count of 1 (R07-72 and R07-73) | the count, a change of the pin of tauten | a new version of tauten makes most entries incomparable, and the owner reads a list of the whole manifest. Then that version has to bring a translation that the server checks |

**The limit of row 19.** The run of the candidate's tool starts the engines and hands their records to the server, and that it alters none is not shown ([#496](https://github.com/tauten-dev/tauten/issues/496)). What to do about it is open, and is below.

**The price of row 17.** There is one line for each repository. Only a commit that was merged can be released. So a fix that stands on an older commit has to become the baseline itself: the owner reads everything that was added since. It comes back only with a later commit that has it, and one that has lost it too is merged at 0 (row baseline.fix-takes-out, [#569](https://github.com/tauten-dev/tauten/issues/569)). And a commit that somebody pushes past the server never was the baseline. The next run counts all that it took out, together with its own. What goes away with the amendment: lines, tips, the releases behind a commit, and the second base beside them. So does the need to trust what Git says of the order of commits.

## What waits for the owner

These are not in the table, because nobody may decide them for the owner. They are rows of the charter, in pull request [#375](https://github.com/tauten-dev/tauten/pull/375), with a proposal and the evidence against it.

| Row of the charter | The question | Why it came up |
|---|---|---|
| D8 | Must a product without a fault get green? | as worded, the objectives accept a tool that is always red |
| D9 | Must a harmless commit have a count of 0? | as worded, they accept a tool that counts everything |

One more question is the owner's, and no row of the charter has it yet: **must an acknowledgement pass through something that an agent does not hold?** The design says that only the owner acknowledges. But an agent that works for the owner has the owner's credentials, and no rule on the server tells the two apart. If an agent can acknowledge, refuted code can be released and the owner has not read it. Until the owner answers, this is a row of the trusted base (T24, [wiki 9.1](../../wiki/3.0/3.0-09-Trusted-base.md)). **The recommendation** is yes: a key that has to be touched, or a page that asks for a second factor. It costs the owner a few seconds for each release with a count above 0, and nothing for the others.

**And one on the baseline: at which tier is a commit merged?** What was shown is a part of the manifest, and a run at the last tier shows more than one at the tier before. The design does not say how a baseline of one tier is compared with a run at another. This is what the definitions give today (row baseline.two-tiers, [wiki 7.9](../../wiki/3.0/3.0-07-Ratchet.md)):

| The baseline was merged at | the run is at | the count |
|---|---|---|
| tier c | tier c or d | nothing by the tier |
| tier d | tier d | nothing by the tier |
| tier d | tier c | 1 for each claim of which only tier d shows so much, though nobody lowered anything |

The count errs on the safe side, and it is noise. In the other direction something is lost: what only the run of a release showed is in no baseline, for a release moves nothing. If all merges are at tier c, a later release that shows less of it is not counted for that. What was promised is counted in each case. Three ways are open: every merge at tier c, and the loss above is accepted; every merge at tier d, which costs up to an hour for each; or what was shown is stored for each tier, and compared with runs of that tier only. **No recommendation yet**: what tier d takes is not measured ([#458](https://github.com/tauten-dev/tauten/issues/458)), and it decides between the first two.

The design gives both D8 and D9, for what it defines: the judge's specification leaves one function, and a manifest that did not change has a count of 0. But the objectives do not ask for either, so a later change could take them away and break nothing that was signed.

## Row 13: the ledger

**What goes wrong without it.** A commit is red at qualification, and the same commit is run again until other samples make it green. Or a law is refuted on a branch, the law is taken out, and the release has a count of 0. In both, the tool knew and forgot.

**Decided.** For every run at the last two tiers, however it ended, the server keeps each obligation that the run did not see met, whatever the reason: a counterexample, nothing shown, a job without an answer, records that conflict. An entry is kept with its whole promise, its tasks and the code of its function. It binds every later candidate, whatever commit it is on, until a qualified commit has listed it and the owner has acknowledged that list. The exact definition is in [wiki 7.8](../../wiki/3.0/3.0-07-Ratchet.md).

**Amended on 2 January 2027.** The server was several definitions, each right about the value that it was given. Now it is one machine with one step: `Spec3.P07Server`, [wiki 7.9](../../wiki/3.0/3.0-07-Ratchet.md). It keeps the runs, what the owner has read, and which runs were merged and released. The ledger and the baseline are functions of these, so they cannot disagree with them.

- A run is running, passed, failed or stopped. A record that comes after its end changes nothing.
- A run is merged once, and only when it passed. It is released only when it passed at the last tier.
- **Amended again on 3 January 2027**, after the outside review. That a counterexample was run again and failed again is an event of its own. Before, the entry said so as soon as the record was admitted, and a run that was stopped in between left an entry that said more than was seen. Now such an entry is unresolved. It counts for every later commit until the owner has read it (row ledger.not-run-again).
- A run that was stopped or that failed enters everything that it did not see met, at each of its tiers.

What holds of it is stated for every state that it can reach, by any events in any order (rows runs.frozen, publish.once and ledger.keeps). The same step is searched in small worlds on every build (row machine.searched). What would reverse it: a server that cannot check and act in one step. Then it refuses a merge or a release when the ledger changed since the check.

**What it is worth.** A bounded search with merges found no counterexample for up to 5 commits and 5 runs, with at most 4 of everything else. The sentence that was searched: take an obligation that a server run at tier c or d did not see met, for whatever reason. It is not followed by a release with count 0 in which that function has the same code under the same name while the promise or its tasks were dropped or changed, unless the refuted code was in a commit whose list the owner acknowledged. That was a search and no proof, on an earlier form of the server. What `check.sh` runs today is the search of the machine in Lean, a search of the relational copy of it, and a comparison of that copy with the Lean text, step by step.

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

Two questions are open. The second, who carries the answers of the engines, has a recommendation at the end of this section. The first has no proposal that the evidence carries. A **case** is asked for each outcome of a decision, so that a function that always refuses cannot pass ([wiki 4.3](../../wiki/3.0/3.0-04-Laws.md)). The outcomes are read off the type of the answer. In three programs the decision is hidden where no type shows it, and a function that never says one of its answers is accepted:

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

**Who carries the answers of the engines?** The run that the server starts for a candidate carries them to the server. An answer that is altered on the way would be believed ([#496](https://github.com/tauten-dev/tauten/issues/496)). What bounds it today: the server starts only released versions of tauten (row released), so the carrier is a released tool, and the pin of the candidate chooses which. To lower that pin is counted: a pin is an entry, and one that moved is in the number (row pin-change, [wiki 7.6](../../wiki/3.0/3.0-07-Ratchet.md)). The mark does not say whether it went up or down.

There are two ways out. The server starts the engines itself, and admits their answers without the tool in between. Or the answers travel a way that the tool cannot write to. **The recommendation** is to keep the released tool as the carrier for 3.0, with a moved pin counted, and to decide between the two ways in step 6, when tauten runs under itself, on what that run shows. What would change it: any entry test in which a released tool alters an answer.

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
- **Row 17.** Earlier wordings looked complete too, until a search or a reader found a history that went round them. This one is shown for every state (row silent-loss), and that is only as good as the sentence. The sentence says nothing of a promise that was never merged.
- **Row 19.** The type says who computed a value, and not whether it is right. And the records of the engines still pass through the candidate's hands.
- **Row 20.** A rule that refuses what it cannot follow is safe for tauten and dear for the author. Nobody has counted how dear.
- **Row 21.** The audit sees that a statement speaks of something. It does not see whether that is the thing that matters.
- **Page 3, constructs and Rule B.** Its table has no row with the status proved or defined: 6 are argued, 1 is assumed and 10 are open ([`P03.tsv`](../../../spec/3.0/status/P03.tsv)). Its subject is what the Rust compiler does, so its evidence is reasons and programs: 97 of the 220 in the corpus. A program that nobody wrote is not among them.

**And against the design as a whole: no outside reader has seen it as it is now.** These are the counts ([#435](https://github.com/tauten-dev/tauten/issues/435)):

| Outside round | On | Result |
|---|---|---|
| first | the rewritten design | 16 findings. All were reproduced and repaired |
| second | those repairs | of the 16, 4 were closed, 9 had moved to a neighbouring boundary and 3 were open. There were 15 new ones. The answer was "not ready to build from" |

After the second round the repairs were made by cause and not by instance: the server as one machine ([#488](https://github.com/tauten-dev/tauten/pull/488)), who computed a value ([#491](https://github.com/tauten-dev/tauten/pull/491)), one step for the rules ([#486](https://github.com/tauten-dev/tauten/pull/486)) and the audit of witnesses ([#487](https://github.com/tauten-dev/tauten/pull/487)). Two more finished what these left ([#492](https://github.com/tauten-dev/tauten/pull/492), [#494](https://github.com/tauten-dev/tauten/pull/494)). **No outside round has read the design since.** The method allows two for one design, and both are used. The first round of repairs moved most faults instead of closing them, so a reader should expect that some of the 15 moved as well.

What stands in place of a third round is weaker, because all of it comes from inside the project:

- **The whole check.** Each repair was merged after all of it had run again, and after a planted fault was seen to turn it red ([#435](https://github.com/tauten-dev/tauten/issues/435)).
- **The server's step.** 83 faults were planted one at a time, each weakening one condition. One is noticed by nothing, and its author judged that it changes nothing ([#488](https://github.com/tauten-dev/tauten/pull/488)).
- **The skeleton.** 81 faults, each weakening one condition of that repair. 33 had no control at first. Of these 30 are red now, two conditions did nothing and are gone, and one changes nothing ([#491](https://github.com/tauten-dev/tauten/pull/491)).
- **The rules about Rust.** 53 refusals and checks were taken out one at a time. At first 29 were missed. Now 34 are noticed and 19 survive, each with its reason in [#486](https://github.com/tauten-dev/tauten/pull/486); the places where a missing answer is refused are also in [`refusals.tsv`](../../../spec/3.0/attacks/refusals.tsv).
- **The world model** ([#404](https://github.com/tauten-dev/tauten/pull/404)) tried the bases and the states of a run before they were written here, and found nothing against them in small worlds. A copy of the machine is now in [`spec/3.0/model`](../../../spec/3.0/model/check.sh), with the same state, the same eight events and one switch for each field of `Rules`. `check.sh` gives both machines the same states and the same next event, and compares the whole state after it, the ledger, the baseline, and the list and the count of the run that the event is about: on 69 traces, 39 more runs of them on a server with one thing wrong, and a sample of the search of `Server.Small` with two runs beside the first commit. The cases for the definitions of evidence, green, what was not met, the marks and the entry are compared too. Not compared: tiers a and b, four kinds of the manifest (floor, admits, seconds, budget), and any world that neither the traces nor that search has. The copy was made by hand.

A sweep finds a condition that nobody tries. It does not find one that nobody thought of. That is what the outside rounds found.

## Challenged by an outside review, 3 January 2027

This section is later than the text above it. A third outside review has now read the design, after the repairs of the second. Its answer: it is not to be built from yet. Its findings about the definitions are repaired by cause, in [#526](https://github.com/tauten-dev/tauten/issues/526), [#529](https://github.com/tauten-dev/tauten/issues/529), [#530](https://github.com/tauten-dev/tauten/issues/530) and [#531](https://github.com/tauten-dev/tauten/issues/531). Here is what it says against the decisions. Each answer is a recommendation, and none is the owner's.

| Row | What the review asks | Recommended | Where |
|---|---|---|---|
| 9 | let the last tier use records of earlier runs for proofs, and draw and replay anew only | **keep the row** until tier d was measured from nothing. The key was wrong in four ways, and this tier is the one that does not rest on it. A critique of the whole direction, of the same day, asks for the same reversal | [#540](https://github.com/tauten-dev/tauten/issues/540), after [#458](https://github.com/tauten-dev/tauten/issues/458) |
| 14 | do not ask for a wrapper around a bare character that says nothing | **keep the row**: refused like any other for now, and the count on real products decides | [#447](https://github.com/tauten-dev/tauten/issues/447) |
| 15 | a green run of the last tier needs at least one claim that an engine checked | **yes**, as the row proposes | [#461](https://github.com/tauten-dev/tauten/issues/461) |
| 17, 18 | what a commit is counted against can be narrowed by what the commit chooses, and the second base beside it has weaker conditions | done, in rows 17, 18, 22 and 23: one baseline for each repository, a manifest that the server stores, moved only when it accepts a merge into the main line | [#529](https://github.com/tauten-dev/tauten/issues/529) |
| 20 | compute the dependence through a branch in place of refusing it | **keep the row**. To refuse what is not followed is the principle. The count of honest laws that are refused can change it | [#541](https://github.com/tauten-dev/tauten/issues/541) |

The review also asks to take three things out, and to settle one limit of the ledger:

| Proposal | Recommended | Where |
|---|---|---|
| a fresh draw is a setting of the last tier, and not a kind of job | **yes**, if what it shows still stays out of the manifest | [#537](https://github.com/tauten-dev/tauten/issues/537) |
| a tie is checked for a domain that is not empty, and by a corpus, and not by four observations in every run | **yes**, for readers that tauten ships | [#538](https://github.com/tauten-dev/tauten/issues/538) |
| a wider job covers a narrower one in the plan | **yes**, by containment only | [#539](https://github.com/tauten-dev/tauten/issues/539) |
| a release waits for the runs that still go on | **yes** | [#464](https://github.com/tauten-dev/tauten/issues/464) |

Four questions for the owner. The first three nobody had asked, and the fourth stands above without an issue:

| Question | Recommended | Where |
|---|---|---|
| May a kernel have several requests open at the same time? | **decide after step 0**, which shows whether the tool's own kernel needs it. Until then one request, and to run engines side by side is the business of an adapter behind it | [#533](https://github.com/tauten-dev/tauten/issues/533) |
| How do entries of a branch that was given up leave the ledger? | by the owner's reading, as now, and never by themselves. To delete a branch would else be a way to forget a counterexample | [#542](https://github.com/tauten-dev/tauten/issues/542) |
| How does the owner let a new tool through whose comparison with the old one gives no number? | each entry that cannot be compared counts, by name, and the owner reads them | [#530](https://github.com/tauten-dev/tauten/issues/530) |
| Must an acknowledgement pass through something that no agent on the machine holds? | **yes**, and it has to work from more than one machine | [#543](https://github.com/tauten-dev/tauten/issues/543) |

**The plan of the build was challenged as well.** It asked the first crate for things that later steps build. A critique of the whole direction adds that the design has been repaired on paper three times without meeting real code. [The build order](13-frame.md) now begins with a step that measures, and no further round of repairs starts before it has reported. It also says for each step which rules of tauten stand outside the circle ([#532](https://github.com/tauten-dev/tauten/issues/532)).

## Decided on the measurements of step 0

This section is later than the text above it. Step 0 of [the build order](13-frame.md) has reported ([#532](https://github.com/tauten-dev/tauten/issues/532)). Here is what its numbers decide, and what they do not. Each row is a recommendation, taken so that work can go on, and is not the owner's answer, except where it says "answered" ([the owner's answers](#the-owners-answers-of-3-january-2027)). The numbers are in the [results](../../../spec/3.0/measure/RESULTS.md); the letter names the part.

**A limit that was set before a measurement is not moved after it.** Where a result misses one, this page says "missed", and what the earlier text said would follow.

| | Question | Decided, provisional | The number it rests on | What would reverse it | Where |
|---|---|---|---|---|---|
| 1 | Does the Lean route stand for the functions that decide (row 12)? | **Yes, for the judge: row 12 stands, and step 1 builds the second form.** The first form missed one of the four limits of [#532](https://github.com/tauten-dev/tauten/issues/532), and the limits were not moved. In the second form the status, the axioms under the equality and the lines are met. That no function is without a meaning was measured with options that the issue does not name, and the crate that is built shows it with the issue's own commands. Limit by limit [below](#the-second-form-against-the-limits). The other two functions that decide are not shown yet | A2: 660 lines by hand, against about 1,000; the three standard axioms; no function of the library without a meaning. **The first form, A, missed** that: 13 functions and one type | the crate changes so that one of the limits is missed. `v3/check.sh` is then red | [#532](https://github.com/tauten-dev/tauten/issues/532), [#438](https://github.com/tauten-dev/tauten/issues/438), [#500](https://github.com/tauten-dev/tauten/issues/500), [#558](https://github.com/tauten-dev/tauten/issues/558) |
| 2 | Do both engines stay (row 1)? | **Yes.** The second form meets the limit for the verifier, which the first missed. So the owner's rule for a second miss of the Lean route does not come into play. Row 1 stays as provisional as it was: the verifier for laws of kernel functions, Lean for tauten's own functions that decide. **Decided, for either engine: every set of trusted lines carries two controls that run with it. `false` cannot be shown, and a green can be reached. Without both the result is not green** | B2: 14.3 to 15.6 s for the colour and 9.4 to 9.7 s with the reasons, against 60 s, and no trusted line. **The first form, B, missed** that: 24 trusted lines. The first set of them gave `false` while the run said "0 errors" | for the controls: nothing that is known | [#532](https://github.com/tauten-dev/tauten/issues/532), [#378](https://github.com/tauten-dev/tauten/issues/378), [#557](https://github.com/tauten-dev/tauten/issues/557) |
| 3 | How are the lists of the fragment made? | **By runs, and no more by hand.** A function is named by its definition. A line exists only with the run that produced it. Two levels are printed apart | C: no kernel passes, the three examples and the tool's own included (76 of its 98 functions are refused). On the adopter's kernel 281 of 396 refusals come from the naming of paths alone | a generated list accepts a function that a program then shows to break a statement, and the sweep cannot be made to see it. Then each line is reviewed as well | [#445](https://github.com/tauten-dev/tauten/issues/445), [#551](https://github.com/tauten-dev/tauten/issues/551), [#554](https://github.com/tauten-dev/tauten/issues/554), [#555](https://github.com/tauten-dev/tauten/issues/555), [#556](https://github.com/tauten-dev/tauten/issues/556) |
| 4 | When do steps 1 and 2 start? | **Answered by the owner, 3 January 2027** ([the owner's answers](#the-owners-answers-of-3-january-2027)), for step 1: when the two measurements have reported, the second form of the judge and the walk through library bodies, the small core is built. **Provisional, as before: step 2 not before the tool's own kernel passes the generated lists** | A and B: the two limits that are missed. C: the 76 of 98 | for step 2: the kernel passes but for a few functions, each with a reason that the real reader alone can settle. Then these are named, and step 2 starts | [the build order](13-frame.md), [#532](https://github.com/tauten-dev/tauten/issues/532), [#555](https://github.com/tauten-dev/tauten/issues/555) |
| 5 | Does the budget of the first tier stand (row 3)? | **Yes**, and the reader is shipped built for release. That is a requirement | D: after an edit 0.4 s on the adopter's kernel, and 4.3 to 4.6 s on the largest example. Built for development, 9.9 to 12.4 s there, against a budget of 10 s | the real reader passes 10 s on one of the three largest adopters. Then facts are summed up once for each crate | [#458](https://github.com/tauten-dev/tauten/issues/458) |
| 6 | May a kernel function answer with a number or a collection? | **Yes, counted and printed for each function.** It is refused only at a function that the manifest names as deciding | E: 81 of 388 functions (21%). The plan was to refuse them if they are few, and they are not | the first products have few of them, or a hidden decision passes a release unseen. Then they are refused everywhere | [#451](https://github.com/tauten-dev/tauten/issues/451) |
| 7 | Does a value with nothing to state need a type (row 14)? | **Nothing is decided.** The row stays, and the count is taken again on the first product with a surface of 3.0 | E: 450 of 591 positions, in public signatures and not in commands, events or answers | that count | [#447](https://github.com/tauten-dev/tauten/issues/447) |

**Row 1, the first form against the limits of [#532](https://github.com/tauten-dev/tauten/issues/532).**

| Limit, as it was set | Found | |
|---|---|---|
| the translator ends with status 0 under `-abort-on-error` | it ends without an error on the form with loops. The script did not give it that option | not shown as it was asked |
| no axioms in the translation | 13 functions of the library and one type come out without a meaning | **missed** |
| only `propext`, `Classical.choice` and `Quot.sound` under the equality | these three | holds |
| at most about 1,000 lines by hand | 633 | holds |

The 146 lines by hand that give the 13 a meaning do not meet the second limit. They put trusted definitions in the place of axioms, and nothing compares them with the library.

**What is owed before the consequence is taken.** [#532](https://github.com/tauten-dev/tauten/issues/532) named a form with sorted lists in place of sets, and with identifiers that are not text. The form that was measured kept `BTreeSet` and `String`. Most of what is missing comes from there: five of the 13 functions are of the set, with the type, and five are of the text. The other three are the order of an array, which the order of a hash uses; the equality of a pair, in `Coverage::includes`; and a loop over a borrowed `Vec`. So to change sets and text alone is not enough, and the second form has to do without these three as well.

**The second measurement** took the same function in that form, through both engines, with the limits unchanged; [its result](#the-second-form-against-the-limits) is below. With it went the control that [#532](https://github.com/tauten-dev/tauten/issues/532) asked for and that was not run: a wrong judge is translated in the same way, and its equality is refuted.

| The second form | What follows |
|---|---|
| all four limits hold | row 12 stands, and step 1 builds that form |
| a library function is still without a meaning, or another limit is missed | the law in Rust is the source, and the judge rests on the verifier |
| and the verifier still needs a trusted item | both routes have failed. Step 1 does not start, and the form of the judge is open |

### The second form, against the limits

This was a new measurement with the same limits. Each is compared with the text of [#532](https://github.com/tauten-dev/tauten/issues/532), and each number is read from the raw output in `spec/3.0/measure/`, at `269a34f`. The three words are those of [the rule](../../../skills/project-flow/references/measurements.md).

| Limit of #532 | Found | Where it is read | |
|---|---|---|---|
| 1: the second command, with `-abort-on-error`, ends with status 0 | 0: for `verdict` with what it calls; for the whole file without some derives; and for the whole file | `a2-lean/raw/form.txt` line 23, `file-plain.txt` line 23, `file.txt` line 25 | **met** |
| 1: axioms in the translation, none | none for `verdict` with what it calls, and none for the file with `validate` in it. But the first took an option that starts from one function, and the second eight that leave derived functions out. The issue's two commands have neither. With them, the whole file has 14, of derived functions that none of the functions asked about calls | `form.txt` lines 26 and 27, `file-plain.txt` lines 26 and 27, `file.txt` lines 27 to 41 | **not shown as asked** by this measurement. The crate that is built shows it, below |
| 1: axioms under the equality, only the three | `propext`, `Classical.choice`, `Quot.sound` | `a2-lean/raw/times.txt` lines 16, 48 and 80 | **met** |
| 1: lines by hand for the equality, at most about 1,000 | 660. **The raw file does not have it:** `sizes.txt` ends after its fifth line, before the rows for the proof. `count.sh`, run again on the files at this revision, gives 660, and 955 with the reasons and the rest | `a2-lean/count.sh`, run again | **met**, by the count that was repeated |
| 2: under the verifier within 60 s | 14.3 to 15.6 s for the colour, 9.4 to 9.7 s with the reasons, 0 errors | `b2-verus/raw/run.txt` lines 2 and 3, 6 and 7, 10 and 11; 14 and 15, 18 and 19, 22 and 23 | **met** |
| 2: no trusted item beyond the verifier itself | none | `b2-verus/raw/sizes.txt` lines 7 and 8 | **met** |
| the control: a wrong judge of row `verdict-wrong` is translated, and its equality refuted | `conflictPasses`: status 0, and the equality is shown false of it | `a2-lean/raw/wrong.txt` lines 13 to 24 | **met** |

The verifier is given the conditions of the judge as a law written for it. That this law says what `Spec3.Judge.judge` says was compared by reading, and not by a machine.

**The crate that is built**, `v3/crates/tauten-verdict`, goes through the two commands of the issue with no option added: status 0, and no function or type without a meaning. It leaves `Debug` and `Hash` out and has a type of its own where the measured form had a pair and an `Option`. What is shown of it is more than the equality that was measured: its one deciding function is `Spec3.Judge.Run.judge`, validation included, for all that code outside the crate can build, and so are the validation, the functions that owe nothing, what lasts of a green, and the constructors. That has the same three axioms and 1,436 lines by hand, the 17 wrong copies and their refutations included; the limit that was set for all of it is 1,500. `v3/stage0/check.sh` measures it again on each run of `v3/check.sh`, and is red when one is missed.

**It differs from the sketch in four places**, because the sketch lets a caller reach a green that the definition does not give. There is no `ValidRecord`: a record that one plan admitted could be judged under another, so the verdict takes what was read and validates it itself. A plan is a checked value with one entry for each job. A job about a claim that nobody owes is red, because the definition takes no notice of a counterexample there. And `Lasting` comes from a `Green`, and no longer from a record. Pages 6 and 7 show the sketch's form.

**What the definition assumes** is true of every value that a caller can build, by a constructor, or it is checked and red with a reason of its own. What no code can see, such as that a run id is fresh, is listed beside the table in the documentation of the crate ([#558](https://github.com/tauten-dev/tauten/issues/558)).

**Several requests open at once** ([#533](https://github.com/tauten-dev/tauten/issues/533)). The results say that the tool's own kernel, as the sketch has it, does not need them: a step ends in one action with one request, and the next engine starts after the last one has ended ([results, A2 and B2, 6](../../../spec/3.0/measure/RESULTS.md)). That was read from the code of the sketch and not measured by a run. By the recommendation of that issue the second reading then stands for 3.0: one request open, and the spreading of engines behind it. Whether it is acceptable that no product can have two open is still the owner's answer.

### What stays from the first measurement


- **A finding about style.** The translator reads a loop where it refuses adapters of iterators, and it reads a search only when that is a function of its own.
- **What the equality assumes.** Each record is of this run, no record and no obligation covers nothing, and the lengths of the lists have a bound. Each of these is owed by what comes before the judge, or the equality does not count. `validate` can give what concerns a record. It sees no obligation and no list, so the rest needs a type or a check of its own ([#558](https://github.com/tauten-dev/tauten/issues/558)).
- **Not tried:** the other two functions that decide, `validate`, and the sketch's own derive `Data`.

**Where the two controls of row 2 are enforced.** In step 1 by the script of stage 0, for the judge. In step 4 by the adapters of both engines, which give no record without them. They do not see a trusted line that is wrong and contradicts nothing, such as a definition in Lean that says something else than the library does. For that, cases are run on the compiled code and in the engine, and compared.

**The two levels of row 3.** The first is what the rules accept. The second is narrower: what the translator reads. A function that is owed `proved` has to be inside the second. The model for such a sweep is `attacks/sweep.sh`, which does it for the types of the library ([#553](https://github.com/tauten-dev/tauten/pull/553)). What a run cannot show, that a listed function has no effect and answers by its arguments only, stays in the trusted base (T4 and T18).

**What row 6 leaves open.** No rule refuses such answers today. And a function whose type shows no choice is not one that decides, as the rules find it. So something else has to give it that name, and whatever does may only add a duty and never take one away. That is settled in [#451](https://github.com/tauten-dev/tauten/issues/451).

**One question for the owner.** May a kernel crate hold formatting code, `Debug` or `Display`, by hand or derived? It is the largest cause of refusals that is left in the adopter's kernel once the naming is mended: 51 of its 111 refused functions written by hand, which is every such function that it has ([#559](https://github.com/tauten-dev/tauten/issues/559)).

| Option | What it does to the 51 | For and against |
|---|---|---|
| it stays refused in a kernel, and moves out of the crate | 51 leave | no rule is switched off. But the trait `Data` of the library asks for `Debug` today and would have to stop, and Rust lets no other crate implement it for the kernel's types, so what moves out is a function or a wrapper |
| it is a named class, allowed where no function that decides can reach it | 51 stay, and are printed | nothing changes for authors. But a rule is switched off for the class, and all rests on "cannot reach it" |

**The recommendation** is the first, for an exemption is a place where a rule is switched off.

**Why a measurement now comes before a second round on paper.** All of step 0 took less than an hour, and it found causes that three rounds of reading had not: that the lists go by a printed path, and what exactly the translator refuses in the sketch's own judge.

## The owner's answers of 3 January 2027

This section is later than the text above it. The owner answered four questions on 3 January 2027, to the coordinating session. They are given here in our words. These are answers, and not recommendations.

| | The answer | What it settles |
|---|---|---|
| 1 | **Step 1 starts when two measurements have reported: the second form of the judge ([#532](https://github.com/tauten-dev/tauten/issues/532)), and the walk through the bodies of library functions ([#555](https://github.com/tauten-dev/tauten/issues/555)).** There is no further round on paper between them and the build. If the Lean route misses the limits again, the verifier is the default engine. 3.0 is cut to what step 0 shows to work. **What is built first is a small core of three parts:** the verdict crate ([#500](https://github.com/tauten-dev/tauten/issues/500)); the check of the fragment, with the engine that wins the measurement; and the ratchet, with one baseline on one line ([#529](https://github.com/tauten-dev/tauten/issues/529)). Its purpose is that the next product, tally, is started on the new foundation first | row 4 of [the section above](#decided-on-the-measurements-of-step-0), for step 1. For its rows 1 and 2, what a second miss means; the numbers are still to come. [#532](https://github.com/tauten-dev/tauten/issues/532), [#555](https://github.com/tauten-dev/tauten/issues/555), [#435](https://github.com/tauten-dev/tauten/issues/435) |
| 2 | **Yes to one trial, on kerf.** Its protocol of several steps, which edits in place, gets a small relational model and an executable world in Rust with generated schedules, in place of a long temporal model. The other projects decide after the trial | no row of this page. The flow says so at [step 3](../../../skills/objective-check/SKILL.md#an-executable-reference-world) ([#564](https://github.com/tauten-dev/tauten/issues/564)) |
| 3 | **Yes, twice.** The flow asks before any model whether a thing belongs in the tool. And one shared page states the world that all the owner's tools live in, linked from every charter | no row of this page. The rule is [does it belong here](../../../skills/project-flow/references/belongs-here.md), and the page is [a draft](../../method/workstation-world.md) that the owner has not signed ([#564](https://github.com/tauten-dev/tauten/issues/564)) |
| 4 | **A second party builds standalone tools beside tauten, and attacks each oracle of the core before it merges.** The tools are a checker of boundaries and seams, `froe`, and the generator for the model rules, in Rust. Each has a repository of its own in this organisation. The core is built from this repository | who builds [#524](https://github.com/tauten-dev/tauten/issues/524): nothing is started on it here. Who attacks the oracles of [#500](https://github.com/tauten-dev/tauten/issues/500) and of what follows |

**What the answers leave open.** Each was found when they were written in, and none is decided here ([#564](https://github.com/tauten-dev/tauten/issues/564)):

- **Both routes may miss.** The table of [the second form](#decided-on-the-measurements-of-step-0) says that step 1 does not start if the verifier still needs a trusted item as well. The first answer makes the verifier the default and does not name that case.
- **The open repairs.** Until now step 1 also waited for [#529](https://github.com/tauten-dev/tauten/issues/529), [#530](https://github.com/tauten-dev/tauten/issues/530) and [#531](https://github.com/tauten-dev/tauten/issues/531) to be merged. The first answer names the two measurements only, so the gate does not name the repairs any more.
- **The order of the steps.** [The build order](13-frame.md) has the adapter of the verifier in step 4 and the ratchet in step 6. The small core has both at the start.
- **Row 5 of [the table](#the-table)** lets no product move to 3.0 before the entry tests pass. The first answer starts a product on the small core, and does not speak of the entry tests. Until the owner says otherwise the row stands.
- **Verbs that only read.** By the crash-window test as it is worded, such a verb is a separate tool. May a reader of the tool's own store stay in the tool, when it adds no durable thing and no format of its own? [The recommendation](../../../skills/project-flow/references/belongs-here.md#the-crash-window-test) is that it may. Until the owner answers, a charter marks such verbs "reads only" and puts each to the owner.
