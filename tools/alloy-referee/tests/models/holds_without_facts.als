-- The assert follows from the declarations alone; the only fact is unrelated to it.
sig A { r: set A }

fact Unrelated { some A }

assert T { all x: A | x.r in A }

check T for 3 expect 0
