"""The loop over the Vec goes through as_slice."""
import sys
f = sys.argv[1]; s = open(f).read()
def sub(a, b):
    global s
    assert s.count(a) == 1, (s.count(a), a)
    s = s.replace(a, b)
sub("    let jobs: &[Planned] = &plan.jobs;\n    for p in jobs {", "    for p in plan.jobs.as_slice() {")
open(f, "w").write(s)
