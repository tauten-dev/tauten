"""Right colour, wrong reason: what was refuted is said to be not shown."""
import sys
f = sys.argv[1]; s = open(f).read()
def sub(a, b):
    global s
    assert s.count(a) == 1, (s.count(a), a)
    s = s.replace(a, b)
sub('red.push(Reason::Refuted(o.claim.clone()));', 'red.push(Reason::NotShown(o.claim.clone()));')
open(f, "w").write(s)
