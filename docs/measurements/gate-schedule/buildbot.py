"""Read the ten most recent completed Gripsack pilot qualifications.

python3 buildbot.py ~/.local/share/buildbot-ci > buildbot.csv
Only public source commits, stage names and durations leave the archive.
"""
import csv
import hashlib
import json
from datetime import datetime
from pathlib import Path
import sys


def main(state):
    batches = []
    for path in (state / 'archive').glob('*/qualification.json'):
        q = json.loads(path.read_text())
        candidate = json.loads((state / 'inbox' / path.parent.name / 'candidate.json').read_text())
        profile = candidate['inputs']['profile']
        if profile['project'] != 'gripsack':
            continue
        commit = candidate['inputs']['commit']
        if [g['gate'] for g in q['gates']] != [g['id'] for g in profile['gates']]:
            raise ValueError('incomplete qualification')
        stages, starts, ends = [], [], []
        for g in q['gates']:
            raw = (path.parent / 'evidence' / g['gate'] / g['attempt'] / 'receipt.json').read_bytes()
            if hashlib.sha256(raw).hexdigest() != g['receipt_sha256']:
                raise ValueError('receipt hash mismatch')
            receipt = json.loads(raw)
            if receipt['returncode'] != 0 or receipt['source_commit'] != commit:
                raise ValueError('not a passing receipt for this commit')
            starts.append(datetime.fromisoformat(receipt['started_at']))
            ends.append(datetime.fromisoformat(receipt['finished_at']))
            stages.append((g['gate'], round(receipt['elapsed_seconds'])))
        stages.append(('qualification span', round((max(ends) - min(starts)).total_seconds())))
        batches.append((max(ends), commit, stages))
    w = csv.writer(sys.stdout, lineterminator='\n')
    w.writerow(['finished_utc', 'commit', 'scope', 'seconds'])
    for end, commit, stages in sorted(batches, reverse=True)[:10]:
        for scope, seconds in stages:
            w.writerow([end.isoformat(), commit, scope, seconds])


if __name__ == '__main__':
    main(Path(sys.argv[1]))
