-- Comments between the lines of a command scope. Without `but 4 Node` the check is UNSAT.
sig Node {}
assert AtMostTwo { #Node <= 2 }
check AtMostTwo for 2 -- raised for Node on the next line
  but 4 Node // and no `expect`, so nothing else would notice
run Many { #Node = 4 } for 2 but /* an inner comment */
  4 Node expect 1
