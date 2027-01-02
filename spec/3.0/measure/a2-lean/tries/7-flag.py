"""The search for the first record is a loop inside the loop, with what it found in a variable."""
import sys
f = sys.argv[1]; s = open(f).read()
def sub(a, b):
    global s
    assert s.count(a) == 1, (s.count(a), a)
    s = s.replace(a, b)
sub('        match first_of(records, &p.job) {', '        let mut first: Option<&Record> = None;\n        for r in records { if first.is_none() && r.found.record.job == p.job { first = Some(&r.found.record); } }\n        match first {')
open(f, "w").write(s)
