"""`validate` finds its job as the sketch does, and tests the sets in loops."""
import sys
f = sys.argv[1]; s = open(f).read()
def sub(a, b):
    global s
    assert s.count(a) == 1, (s.count(a), a)
    s = s.replace(a, b)
sub('    let Some(job) = planned_job(&plan.jobs, &found.record.job) else { return Err(Invalid::NoSuchJob) };', '    let job = plan.jobs.iter().find(|p| p.job == found.record.job).ok_or(Invalid::NoSuchJob)?;')
open(f, "w").write(s)
