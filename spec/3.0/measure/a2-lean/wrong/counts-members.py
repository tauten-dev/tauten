"""Is there room for the members of `a` in `b`? A subset by length."""
import sys
f = sys.argv[1]; s = open(f).read()
def sub(a, b):
    global s
    assert s.count(a) == 1, (s.count(a), a)
    s = s.replace(a, b)
sub('    for x in a { if !holds(b, x) { return false } }\n    true\n', '    a.len() <= b.len()\n')
open(f, "w").write(s)
