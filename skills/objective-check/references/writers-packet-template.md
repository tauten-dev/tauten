# Packet: <O-id> <name>

Prepared by: <coordinator>, <date>. Charter v<N>, signed <date>, at <commit>.

## The task
Try to break the objective below. Deliver counterexamples, or say that none was found and to what
bound. Write one check, and its report from check-report-template.md.
Run in a world that is its own `git init` root, with `GIT_CEILING_DIRECTORIES`, a built (not
inherited) environment including a temporary `HOME` and `VISUAL`/`EDITOR`, and stdin from `/dev/null`.

## The world
<the charter's header and section 1, copied>

## The objective
Statement:  <copied>
Parameter:  <each decision it depends on: the question, and the option the owner chose with the
            owner's words. Not the other options, and not the "Against" cell.>
Where the parameter names documents or chains, quote each chain with the sentence that says what it
does. A pairing with no such sentence is written `no stated effect`; the report marks any oracle for
it as the writer's.

## Facts
<inventory sections A, B, C1, D, E, F. D without its "Tried?" column, E without its "Issue" column.>
Pairings in scope are those the parameter names; list any other under "outside the parameter". The
task must not widen this.

## Real formats
<captured output of the binary, schemas, --help, with the version they came from>

## Method
objectives.md, sections 3, 4, 7 and 8. The referee README (models only).

## Held back from you
Something was left out on purpose: why this objective is here (charter 2b), known failures, strong
statements and earlier verdicts (inventory C3, G, I, J), the issue tracker for this objective, and
earlier models of this project. Do not look for them. If you come across one, say so in the report.
