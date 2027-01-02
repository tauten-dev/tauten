"""Sets and texts are gone, and the two other forms of the first measurement are kept."""
import sys
f = sys.argv[1]; s = open(f).read()
def sub(a, b):
    global s
    assert s.count(a) == 1, (s.count(a), a)
    s = s.replace(a, b)
sub("*generator == *g && *seed == *s &&", "(generator, seed) == (g, s) &&")
sub("    let jobs: &[Planned] = &plan.jobs;\n    for p in jobs {", "    for p in &plan.jobs {")
open(f, "w").write(s)
