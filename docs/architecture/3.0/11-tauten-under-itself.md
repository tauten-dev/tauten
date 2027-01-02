<!-- converted -->
# 11 tauten under itself

Map: [3.0](../3.0.md). Exact definitions and statements: [wiki page 11](../../wiki/3.0/3.0-11-Tauten-under-itself.md).

**In short.** tauten is a product under its own flow, with a charter, kernels, laws and a hostile world. It takes no relaxation that a product could not take. A release is stable when the last release accepts the new source, the new tool accepts itself, the two agree claim by claim on tauten and on two adopters, and the entry tests pass. Agreement is a check against getting worse. What makes a result right for an adopter is something else, and is listed below.

## What 2.x has, and what failed

2.x runs some of its rules on itself. It does not run lints, formatting and changed functions on its own Rust, and a missing binary was no error where its size is checked ([#303](https://github.com/tauten-dev/tauten/issues/303)). It has rules without a planted violation ([#302](https://github.com/tauten-dev/tauten/issues/302)). Five fixes were lost between 0.x and 2.0 because the tests that held them did not come along: 740 tests became 32. The world model of tauten already says the limit: a tauten that was checked only by the tool built from the same commit counts for nothing.

## The pieces

| Piece | Crate | Budget |
|---|---|---|
| judge | `tauten-verdict` | empty |
| effect propagation, budget check | `tauten-effects` | empty |
| manifest comparison, the server's step | `tauten-ratchet` | empty |
| derivation of what is owed, the rules | `tauten-rules` | empty |
| generators, ties, the word of a result | `tauten-derive` | empty |
| construct kernels (pool, stamp) | `tauten-pool-kernel`, in `tauten` | empty |
| record and fact decoding, the run plan | `tauten-facts`, `cargo-tauten` | empty |
| the library | `tauten` | empty, except the doors and the interpreter, the code that may perform effects |
| the command-line program and engine adapters | `cargo-tauten`, `tauten-engines` | empty: the run plan is a kernel that returns requests, and `main` is one call |
| the reader | `tauten-reader` | relaxation "crate not analysed", counted once |
| procedural macros | `tauten-macros` | not an artifact; its output is checked wherever it is used |

The manifest of tauten starts with one relaxation for code, the reader, plus one for each dependency that is not under tauten, plus what its documents need. A rule compares the kinds of relaxation that it uses with the list that every product has.

The world of tauten, its invariant and its progress claim are in wiki 11.1.

## Stage 0

Stage 0 runs without tauten. It needs the pinned compiler, the pinned proof engine, and a script of a few dozen lines that a person has read.

| Function | Its exact definition | Wrong versions that have to fail |
|---|---|---|
| the judge | `spec/3.0/lean/Spec3/P06Interface.lean` | those of row verdict-wrong |
| the comparison of manifests | `spec/3.0/lean/Spec3/P07Ratchet.lean` | those of row count.wrong |
| the propagation of effects | the least solution, on [page 2](../../wiki/3.0/3.0-02-Effects.md) | those listed on that page |

For each, the translator turns the Rust function into Lean, and a statement written by hand says that it equals the definition. The wrong versions are written in Rust as well and go through the same script. So a script that checks nothing is found: a wrong version would pass.

After that the script runs the entry tests under the test runner of the compiler.

## Stages

The old version is the last release, pinned by digest on the build server. The five conditions B1 to B5 are in wiki 11.3.

**B3 and B5 compare results as files.** The comparison is over the claims that either result has. A claim with two different answers is red. A claim on one side only is red too, unless the change listed it. Each listed difference is an entry of the manifest of tauten. A comparison over the claims that both have would pass a new version that knows none.

**B5** is the rehearsal that [#309](https://github.com/tauten-dev/tauten/issues/309) asks for. It runs on pinned commits of two adopters. They are chosen to differ: one is a batch tool and one waits for events.

**What agreement does not give.** It starts from the old version being right about the same source. So it says nothing about an adopter on which the old version was wrong, or that neither was run on. For a result on an adopter these carry the weight:

- the three functions of stage 0, for all inputs;
- the corpus for the reader, where anything it does not know is `unknown` and so red;
- the entry tests for the derivation, each at the place where its fault was, over all functions, all files or all runs as the fault was;
- the changes with a known direction, run on each adopter.

## What breaks the circle

The ranking, with what each check finds and no other does, is in wiki 11.4. A second implementation of the judge is not built. Only one function meets the definition, and the proof engine compares with that.

## Tested against itself

This part is the test. It has planted faults of its own:

- a tauten whose judge is green on an empty set: stage 0 has to fail;
- a tauten in which a rule reports nothing: B4 has to fail;
- a tauten that differs from the release in one claim and does not list it: B3 has to fail;
- a tauten that knows no claim: B3 has to fail. Under the first form of B3 it passed (row S.union);
- a tauten that names itself as its base: the server does not read the pin of the candidate for the comparison;
- a tree that is edited during a run: no status 0.

## What is open

- **Stage 0** (row stage-zero). Whether the judge can be translated, and how long the proof is, is measured in step 0 of [the build order](13-frame.md). The script is the work of step 1, with the judge; the other two functions join it in steps 2 and 6. If that proof is too large, [part 6](06-verdict.md) says what is done instead.
- **The cost of B5**, below.

## Cost

Stage 0 and B1 to B4 run before every merge into tauten, inside tier c. B5 and the changes with a known direction run at the qualification of a release. That is estimated at 20 to 30 min, to be measured on the first two adopters. A run over its budget has no verdict.

## Limits

A blind spot that every version shares, that no entry test plants and that the model of the charter does not touch is inherited without a sign. The first release has no previous one. A last release that is dishonest is outside the design. Wiki page, 11.6.

## If the author does not use it

It is not for authors of products. For authors of tauten it is the job of the server.
