"""Extract stage spans from the hosted Tauten PR gate logs in actions.csv."""
import csv
from datetime import datetime
from pathlib import Path
import re
import subprocess
import sys

w = csv.writer(sys.stdout, lineterminator='\n')
w.writerow(['run_id', 'stage', 'seconds'])
for row in csv.DictReader(Path(__file__).with_name('actions.csv').open()):
    if (row['repository'], row['workflow'], row['scope']) != ('tauten-dev/tauten', 'ci.yml', 'gate'):
        continue
    rid = row['run_id']
    cmd = ['gh', 'run', 'view', '-R', row['repository'], rid, '--log']
    log = subprocess.run(cmd, text=True, capture_output=True)
    if log.returncode:
        print(f'{rid}: log unavailable', file=sys.stderr)
        continue
    prev = None
    for t, label in re.findall(r'\t(\S+Z) (== [^\r\n]+|gate: passed[^\r\n]*)', log.stdout):
        ts = datetime.fromisoformat(t)
        if prev:
            w.writerow([rid, prev[0], round((ts-prev[1]).total_seconds())])
        prev = (label.removeprefix('== '), ts) if label.startswith('== ') else None
