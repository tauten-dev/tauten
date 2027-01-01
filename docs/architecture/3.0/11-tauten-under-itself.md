# 11 tauten under itself

Map: [3.0](../3.0.md). Exact definitions: [wiki page 11](../../wiki/3.0/3.0-11-Tauten-under-itself.md).

**Defined as.** tauten is a product under its own flow: charter, kernels with laws and adequacy, a shell that only interprets, a hostile world, and replay on the built `cargo tauten`. It takes no relaxation a product could not take. A release is stable when the previous release accepts the new source, the new tool accepts itself, the two agree claim by claim on tauten and on two adopters, and the entry tests pass. What breaks the circle is ranked by what only each check catches.

This part was not in the draft spine as a part; the spine had "self-check" as a line of the engineering frame.

## What 2.x has, and what failed

2.x runs some of its rules on itself. [#303](https://github.com/tauten-dev/tauten/issues/303): not with lints, formatting and mutation of its own Rust, and a missing binary where its size is checked was not an error. [#302](https://github.com/tauten-dev/tauten/issues/302): rules without a planted violation. Five fixes were lost in the cut-over from 0.x to 2.0 because the tests that held them did not come along (740 tests became 32). tauten's own world model states the limit that a tauten checked only by the tool built from the commit under test counts for nothing.

## The pieces

| Piece | Crate | Budget |
|---|---|---|
| verdict function | `tauten-verdict` | empty |
| effect propagation, budget check | `tauten-effects` | empty |
| manifest comparison | `tauten-ratchet` | empty |
| derivation of what is owed, the rules | `tauten-rules` | empty |
| construct kernels (pool, stamp) | `tauten-pool-kernel`, in `tauten` | empty |
| record and fact decoding, the run plan | `tauten-facts`, `cargo-tauten` | empty |
| the library | `tauten` | empty, except the doors and the interpreter, which are the code Rule I permits to perform effects |
| the command-line program and engine adapters | `cargo-tauten`, `tauten-engines` | empty: the run plan is a kernel that emits requests; `main` makes the capabilities |
| the reader | `tauten-reader` | relaxation "crate not analysed"; one |
| procedural macros | `tauten-macros` | not an artifact; its output is checked wherever it is used |

tauten's manifest therefore starts with one relaxation for code, the reader, plus what its documents need. The list of relaxation kinds tauten may use is the list every product has; a rule compares.

tauten's world: the repository, which may change during a run; an author who wants green; engines and a compiler that may crash, hang or print anything; the build server. Its invariant: exit status 0 only with a green result for the tree hash taken at the start, equal to the hash at the end, every satisfied obligation backed by a record valid for this run. Its progress claim: with a quiet world, every run ends with a result within a bounded number of steps.

## Stages

Stage 0, not tauten: the pinned compiler; the pinned proof engine; a hand-audited script of a few dozen lines that runs the engine on the verdict kernel's laws and the entry tests under the compiler's own test runner; the generated statements of those laws, committed.

Stage n checks n+1, with $T_n$ the last release: **B1** $T_n$ accepts the new source; **B2** the new tool accepts itself; **B3** both agree claim by claim, and their fact bases agree on shared relations; **B4** the new tool is red on every planted fault of the entry corpus and green on every control; **B5** both agree on two adopters. A difference is red unless the change listed it, and a listed difference is an incomparable entry. The rehearsal against two adopters that [#309](https://github.com/tauten-dev/tauten/issues/309) asks for is B5.

## What breaks the circle, by unique catch

1. The entry tests ([#403](https://github.com/tauten-dev/tauten/issues/403)): the only ground truth from outside; catch a fault that returns.
2. Metamorphic tests on the built binary: catch a breach of Principle N and any path to exit 0 around the verdict.
3. The base's tool and the server's job: catch a candidate that weakens its own gate.
4. The proof engine on the kernels' laws: catches any error inside those functions, for every input.
5. Stage agreement: catches a new blindness relative to the old tool.
6. The relational model of the charter: catches a gap in the design; nothing in the implementation until its traces are replayed.
7. A second implementation of the verdict: rejected; it catches nothing rank 4 does not.

## Tested against itself

This part is the test. Its own planted faults: a tauten source in which the verdict function returns green on an empty set (stage 0 must fail); one in which a rule reports nothing (B4 must fail); one that differs from the release on one claim without listing it (B3 must fail); one that pins itself as its own base (the server ignores the candidate's pin for the comparison).

## Cost

Stage 0 and B1 to B4: before every merge into tauten, inside tier c. B5 and the metamorphic set: at qualification of a tauten release, estimated 20 to 30 min, to be measured on the first two adopters.

## Limits

A blind spot that every stage shares, that no entry test plants and the charter model does not concern, is inherited without a sign. The first release has no previous stage. A dishonest previous binary is outside the design. Wiki page, 11.6.
