"""A bound over one set of values is taken for the same bound over another."""
import sys
f = sys.argv[1]; s = open(f).read()
def sub(a, b):
    global s
    assert s.count(a) == 1, (s.count(a), a)
    s = s.replace(a, b)
sub('*domain == *d && *size >= *s', '*size >= *s')
open(f, "w").write(s)
