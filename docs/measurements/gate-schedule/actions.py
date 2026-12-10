"""Read-only cost evidence: the last ten successful runs of each path.

python3 actions.py > actions.csv
Run spans exclude time before the first job and include gaps between jobs;
parallel job durations must not be added. Zero matches produce no timing.
"""
import csv
from datetime import datetime
import json
import subprocess
import sys

QUERIES = [
    ('tauten-dev/tauten', 'ci.yml', 'pull_request'),
    ('tauten-dev/tauten', 'proofs.yml', 'schedule'),
    ('tauten-dev/tauten', 'release.yml', 'push'),
    ('stropdev/strop', 'ci.yml', 'pull_request'),
    ('gripsack-dev/gripsack', 'audit.yml', 'schedule'),
]


def gh(repo, *args):
    return json.loads(subprocess.check_output(['gh', 'run', *args, '-R', repo]))


def seconds(start, end):
    return int((datetime.fromisoformat(end) - datetime.fromisoformat(start)).total_seconds())


def main():
    w = csv.writer(sys.stdout, lineterminator='\n')
    w.writerow(['repository', 'workflow', 'event', 'commit', 'run_id', 'scope', 'started_at', 'completed_at', 'seconds'])
    for repo, workflow, event in QUERIES:
        for run in gh(repo, 'list', '--workflow', workflow, '--event', event, '--status', 'success',
                      '--limit', '10', '--json', 'headSha,databaseId'):
            jobs = [j for j in gh(repo, 'view', str(run['databaseId']), '--json', 'jobs')['jobs']
                    if j['conclusion'] == 'success']
            if not jobs:
                raise ValueError(f'no successful jobs in {run}')
            prefix = [repo, workflow, event, run['headSha'], run['databaseId']]
            rows = [(j['name'], j['startedAt'], j['completedAt']) for j in jobs]
            rows.append(('workflow span', min(r[1] for r in rows), max(r[2] for r in rows)))
            for scope, start, end in rows:
                w.writerow([*prefix, scope, start, end, seconds(start, end)])


if __name__ == '__main__':
    main()
