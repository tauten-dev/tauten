"""Check the wrapper with inactive harnesses, or run the hand recipe in lite."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from test_image import run, require, tlc


def profile(cli):
    cmd = (cli, 'tauten', 'check', '--format', 'json')
    require(not run(*cmd).strip(), 'unexpected diagnostic in declared cfgs')
    manifest = Path('Cargo.toml')
    original = manifest.read_text()
    manifest.write_text(original.replace(', "queue_loom"', ''))
    warnings = [json.loads(line) for line in run(*cmd).splitlines() if line.startswith('{')]
    require(warnings and all(d['id'] == 'unexpected_cfgs' and d['severity'] == 'warning'
                             and 'queue_loom' in d['message'] for d in warnings),
            'removing a declared cfg should restore only its warnings')
    manifest.write_text(original.replace('queue_loom', 'bad),cfg(any('))
    run(*cmd, status=2, contains='invalid check-cfg name')


def recipes():
    kani = ['cargo', 'kani', '-p', 'harness', '--harness', 'fits', '--unwind', '2']
    run(*kani, contains='VERIFICATION:- SUCCESSFUL')
    fault = run(*kani, '--features', 'fault', status=1, contains='VERIFICATION:- FAILED')
    require('unwrap' in fault, 'fault did not reach the checked add')
    os.environ.update(RUSTFLAGS='--cfg loom', LOOM_MAX_PREEMPTIONS='2')
    loom = ['cargo', 'test', '--locked', '-p', 'queue', '--test', 'count']
    run(*loom, contains='test two_completions ... ok')
    run(*loom, '--features', 'fault', status=101, contains='lost completion')
    tlc()


if __name__ == '__main__':
    arg = sys.argv[1]
    cli_path = Path(arg).resolve()
    with tempfile.TemporaryDirectory() as tmp:
        shutil.copytree('fixtures/tool-cfg', tmp, dirs_exist_ok=True, ignore=shutil.ignore_patterns('target'))
        os.chdir(tmp)
        if arg == '--recipes':
            recipes()
        else:
            profile(cli_path)
