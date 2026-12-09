"""Time the projects' local Tauten checks. Run with the pinned CLI on PATH.

Usage: taskset -c 8-11 python3 local.py /path/to/disposable/checkouts
Writes CSV to stdout, progress to stderr. The directory must contain the
three clones below. Never run a publication command. GNU time around a
Docker client would not count its containers; these commands are native.
"""
import csv
import os
from pathlib import Path
import resource
import shlex
import shutil
import subprocess
import sys
import tempfile
import time

PINS = {
    'tauten': 'e0cd58bad07f7192db22670cc6560ae90c88be83',
    'strop': 'ef777130e9dd01459340cbc48e6faae5d98bce07',
    'gripsack': 'c4916bc4c1fd182f8df8cc4600d87c52401cd621',
}
CASES = {
    'tauten': [('check', 'cargo tauten check'),
               ('structure', 'cargo tauten check --structure-only'),
               ('package', 'cargo tauten check --package tauten-check-kernel'),
               ('plan', 'cargo tauten proofs --level ship --plan'),
               ('record', 'cargo tauten proofs --check-record --require-level full')],
    'strop': [('layers', '.github/scripts/tauten-structure.sh "$CLI"')],
    'gripsack': [('tier-checks', 'cargo tauten check --package gripsack-manifest --package gripsack-cli --package gripsack && cargo tauten check --structure-only --package gripsack-kernel --package gripsack-engine --package gripsack-host --package gripsack-fuzz'),
                 ('record', 'cargo tauten proofs --check-record --require-level full')],
}


def cpu():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def main(root):
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(('project', 'case', 'pair', 'target', 'wall_s', 'cpu_s', 'exit'))
    for project, cases in CASES.items():
        cwd = root / project
        head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=cwd, text=True).strip()
        if head != PINS[project] or subprocess.check_output(['git', 'status', '--porcelain'], cwd=cwd):
            sys.exit(f'{project}: need clean checkout at {PINS[project]}')
        for case, command in cases:
            for pair in range(1, 4):
                with tempfile.TemporaryDirectory() as target:
                    env = dict(os.environ, CARGO_BUILD_JOBS='4', CARGO_TARGET_DIR=target,
                               CLI=shutil.which('cargo-tauten') or '')
                    for state in ('cold', 'warm'):
                        # Keep failures and their diagnostics, not just fast successes.
                        log = root / f'{project}-{case}-{pair}-{state}.log'
                        with log.open('w') as out:
                            start = time.monotonic()
                            before = cpu()
                            result = subprocess.run(['sh', '-ec', command], cwd=cwd, env=env,
                                                    stdout=out, stderr=subprocess.STDOUT)
                            elapsed, used = time.monotonic() - start, cpu() - before
                        writer.writerow((project, case, pair, state, f'{elapsed:.3f}',
                                         f'{used:.3f}', result.returncode))
                        sys.stdout.flush()
                        print(shlex.join([project, case, state]), result.returncode, file=sys.stderr)


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve())
