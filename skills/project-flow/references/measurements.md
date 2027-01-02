# Measurements that decide something

For a measurement that a design rests on, at any step. When one is owed in a repair:
[after one round, measure](repair.md#after-one-round-measure).

## The limits come first, and stay

1. **Before it runs, write down** in the design or its issue: what is measured and on what code, each limit, and
   what follows if that limit is missed. Commit it: the order has to be visible afterwards.
2. **Record the result against each limit**, in one of three words:

   | Word | Means |
   |---|---|
   | met | measured as asked, and within the limit |
   | missed | measured as asked, and outside it |
   | not shown as asked | not run, or run on something else or in another way. It is not a pass |

3. **A miss is written "missed", with what the earlier text said follows.** "It stands, on conditions" is not one of
   the words.
4. **Another try is a new measurement with the same limits**, and the text says that it is one. The first result stays.
5. **Two agents.** One reads the numbers. Another writes the result into the design, and compares it with the text that
   set the limits, not with the first one's summary.

It happened: a limit allowed no library function without a meaning in the translation. [The result](https://github.com/tauten-dev/tauten/blob/16eb212/spec/3.0/measure/RESULTS.md?plain=1#L20-L21)
had 13, given one by 146 lines written by hand, and the first reading said that the route stands, on conditions. The
agent that carried the reading into the pages compared it with the issue, and found the miss.

## A number is read from the raw file

Whoever repeats a count opens the raw output first, also when a reviewer or another agent reported it. In a design page
or an issue:

- a number has **the file and the line** it was read from, at a revision;
- a percentage has **both of its numbers**, and says what they count.

It happened: a reading said 21%. That was 81 of 388 functions whose answer *is* a value that can hide a decision, such
as a number or a collection. [The raw file](https://github.com/tauten-dev/tauten/blob/16eb212/spec/3.0/measure/e-counts/raw/counts.txt#L11-L17)
also had the two counts that mattered: 210 of 388 (54%) have such a value somewhere in the answer, and 92 of 388 (24%)
have one and show no outcome.
