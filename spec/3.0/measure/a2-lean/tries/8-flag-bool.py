"""Whether a record is planned is a loop inside the loop, with a flag."""
import sys
f = sys.argv[1]; s = open(f).read()
def sub(a, b):
    global s
    assert s.count(a) == 1, (s.count(a), a)
    s = s.replace(a, b)
sub('    for r in records { if r.by != plan.header.run || !planned(&plan.jobs, r) { red.push(Reason::NotOfThisRun(r.found.record.job.clone())); } }', '    for r in records {\n        let mut fits = false;\n        let jobs: &[Planned] = &plan.jobs;\n        for p in jobs { if p.job == r.found.record.job && p.key == r.found.key { fits = true; } }\n        if r.by != plan.header.run || !fits { red.push(Reason::NotOfThisRun(r.found.record.job.clone())); }\n    }')
open(f, "w").write(s)
