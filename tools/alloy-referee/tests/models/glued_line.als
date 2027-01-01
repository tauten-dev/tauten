-- Two formulas on one line without `and`: Alloy reads two, and so must the referee.
-- `some B` is dead, which a clause `some A some B` would hide.
sig A, B {}
fact F { some A some B }
assert T { some A }
check T for 2 expect 0
