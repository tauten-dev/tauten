-- A `let` macro. Alloy gives the names in its body a meaning only where the macro is used, so they
-- have none in a generated file without the last use; that is no difference. `a.r in A` is dead,
-- which the referee cannot say: a macro's body is not split.
sig A { r: set A }
let good = { no a: A | a in a.r
             all a: A | a.r in A }
fact F { good }
assert T { all a: A | a not in a.r }
check T for 3 expect 0
