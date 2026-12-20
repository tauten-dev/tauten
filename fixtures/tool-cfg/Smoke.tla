---- MODULE Smoke ----
EXTENDS Naturals
VARIABLE n
Init == n = 0
Next == n' = (n + 1) % 2
Small == n < 2
Zero == n = 0
====
