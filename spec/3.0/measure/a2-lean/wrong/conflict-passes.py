"""`conflictPasses` of the row verdict-wrong: does not notice that one job has two conclusions."""
import sys
f = sys.argv[1]; s = open(f).read()
def sub(a, b):
    global s
    assert s.count(a) == 1, (s.count(a), a)
    s = s.replace(a, b)
sub('            Some(first) => if differs(records, &p.job, first) { red.push(Reason::Conflict(p.job.clone())) },\n', '            Some(_) => {}\n')
open(f, "w").write(s)
