# Does it belong here

Asked in [step 1](step-1-decision-brief.md) and [step 2](step-2-world-charter.md), before anything is modelled, and
again for every verb or feature that is added later, before its RFC is written. No solver answers it.

| Asked | Where the answer is written |
|---|---|
| [One authority](#one-authority) | the brief, section 1 |
| [What it owns](#what-it-owns) | the charter, section 1 |
| [The crash-window test](#the-crash-window-test) | the charter, beside each verb. The brief names no verb |
| [The removal test](#the-removal-test) | the brief, beside each task; the charter, beside each verb |

## One authority

The brief names the one thing that the tool is the authority for: what every other tool asks it about, and does not
decide for itself. If it takes two names, ask whether there are two tools.

Invented, for a mail queue: "which letters are still to be sent". How a letter looks is not its business.

## What it owns

The charter lists the durable things that the tool writes and owns: files, stores, locks, records. Each has where it
lives, and what is lost with the machine ([the shared world](https://github.com/tauten-dev/tauten/blob/v3/docs/method/workstation-world.md)).

## The crash-window test

For every verb or feature, new or existing:

> Must it change the tool's durable state inside the same crash window as an existing safety promise, so that a crash
> between the two would break the promise?

- **Yes: it belongs.** The promise that it shares a window with is written beside the verb.
- **No: it is a separate tool.** It meets this one across a file or a stream, and that seam gets a stated format with a
  version. The seam is written beside the verb.

Invented, for the queue, which promises that a confirmed letter is not lost:

| Verb | Same crash window as | Lets the tool remove |
|---|---|---|
| `accept` | yes: "a confirmed letter is not lost". It stores the letter and then confirms it | the spool folder that scripts write to |
| `report` | no: a separate tool, over the stream `queue-events`, version 1 | nothing |

For a verb that has shipped, "no" takes nothing away by itself. To split it off is a removal, and
[the owner decides it](flow.md#what-an-agent-never-does).

**A verb that only reads** changes no durable state. By the test as it is worded it is a separate tool, as the `report`
row shows. May a reader of the tool's own store stay in the tool, when it adds no durable thing and no format of its
own? That is **a question for the owner** ([#564](https://github.com/tauten-dev/tauten/issues/564)). **Recommended:** it
may stay. It is marked "reads only" beside the verb, is not counted as the tool's authority, and still answers the
removal test. A reader that needs state or a format of its own is a separate tool. Until the owner answers, a charter
marks such verbs "reads only" and puts each to the owner.

## The removal test

Every addition names what it lets the tool remove: a verb, a file, a mode, a rule, a step done by hand. Or it says
"nothing", in so many words. **A brief whose additions all say "nothing" is put to the owner as growth**, in one
sentence above the signing line.

## No fixed number

There is no fixed number of verbs or relations, and none is a target. A limit on the rows of a charter is a limit on
the page, not on the tool.

## Why it is asked first

- It happened: the predecessor of one tool grew to dozens of verbs under formal gates, because a solver checks that statements agree and has no opinion on whether a verb belongs.
- It happened: a review of nine models found that the facts the tools share were discovered late, and separately in each.

A checker for these tests is being built as a separate tool; until it exists, the table is filled and read by hand.
