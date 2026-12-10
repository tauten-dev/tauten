"""Export *verdicts*, not timings, from completed #126 calibration invocations.

python3 collect.py /path/to/cal126/out [--interrupted STOPPED_RUN]
The live queue writes run.json only after cargo-mutants exits. Leave active
runs alone. Explicitly name an interrupted run only after its worker exited;
its observed sites survive but its exit status is unknown. Keep discovery
separate from tests, and a failed baseline
separate from an observed mutant timeout.
"""
import argparse
import csv
import gzip
import hashlib
import io
import json
import shlex
from collections import Counter
from pathlib import Path


def rows(root, interrupted):
    runs, observations = [], []
    markers = list(root.glob('*/run.json'))
    for name in interrupted:
        folder = root / name
        if folder.parent != root or (folder / 'run.json').exists():
            raise ValueError(f'{name}: expected one unfinished run')
        if not (folder / 'mutants.out/outcomes.json').is_file():
            raise ValueError(f'{name}: no partial results')
        markers.append(folder / 'start.json')
    for marker in sorted(markers):
        folder = marker.parent
        name = folder.name
        run = json.loads(marker.read_text())
        argv = run['argv']
        listed, baseline, counts = None, '-', Counter()
        if '--list' in argv:
            raw = (folder / 'stdout').read_bytes()
            sites = json.loads(raw)
            listed = len(sites)
            observations.extend((name, 'Listed', m['package'], m['name']) for m in sites)
        else:
            data = folder / 'mutants.out/outcomes.json'
            inventory = folder / 'mutants.out/mutants.json'
            if inventory.exists():
                listed = len(json.loads(inventory.read_text()))
            elif run['status'] == 0 and 'No mutants' in (folder / 'stderr').read_text():
                listed = 0
            raw = data.read_bytes() if data.exists() else b''
            if raw:
                result = json.loads(raw)
                for o in result['outcomes']:
                    verdict, scenario = o['summary'], o['scenario']
                    if scenario == 'Baseline':
                        baseline = verdict
                        observations.append((name, verdict, '-', '(unmutated baseline)'))
                    else:
                        m = scenario['Mutant']
                        counts[verdict] += 1
                        observations.append((name, verdict, m['package'], m['name']))
                assert sum(counts.values()) == result['total_mutants'], name
        runs.append((name, run['project'], run['commit'], run.get('test_opt_level', '0'),
                     run.get('status', 'interrupted'), listed, baseline, *(counts[k] for k in
                     ('CaughtMutant', 'MissedMutant', 'Unviable', 'Timeout')),
                     hashlib.sha256(raw).hexdigest() if raw else '-', shlex.join(argv)))
    return runs, observations


def write_table(f, header, data):
    w = csv.writer(f, delimiter='\t', lineterminator='\n')
    w.writerow(header.split()); w.writerows(data)


if __name__ == '__main__':
    dst = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', type=Path)
    parser.add_argument('--interrupted', action='append', default=[])
    args = parser.parse_args()
    runs, obs = rows(args.root, args.interrupted)
    if not runs or not obs:
        sys.exit('no completed observations; leaving checkpoint untouched')
    with (dst / 'runs.tsv').open('w') as f:
        write_table(f, 'run project commit opt exit selected baseline caught missed unviable timeout sha256_result command', runs)
    with (dst / 'observations.tsv.gz').open('wb') as f:
        with gzip.GzipFile(fileobj=f, filename='', mode='wb', mtime=0) as gz:
            with io.TextIOWrapper(gz, encoding='utf-8', newline='') as t:
                write_table(t, 'run observation package name', obs)
    print(f'{len(runs)-len(args.interrupted)} completed, {len(args.interrupted)} interrupted; {len(obs)} inventory/observation rows')
