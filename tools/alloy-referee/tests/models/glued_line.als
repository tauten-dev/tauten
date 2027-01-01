-- Two formulas on one line without `and`: the splitter keeps them as one clause, which
-- cannot be put in brackets. The self-check must stop the run there.
sig A, B {}
fact F { some A some B }
assert T { some A }
check T for 2 expect 0
