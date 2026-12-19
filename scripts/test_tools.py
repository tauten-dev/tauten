"""Black-box probes and Docker argument/serialization tests. No daemon required."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import tomllib
import unittest

CLI = Path(sys.argv.pop(1)).resolve()
PINS = {t['name']: t['version'] for t in tomllib.loads(Path('docker/tools.lock.toml').read_text())['tool']}
VERSION = tomllib.loads(Path('Cargo.toml').read_text())['workspace']['package']['version']


class Tools(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.env = dict(os.environ, XDG_RUNTIME_DIR=temp.name, PATH=temp.name + ':' + os.environ['PATH'])
        self.env.pop('TAUTEN_CPUS', None)
        self.env.pop('TAUTEN_PROOFS_TOOLCHAIN_ID', None)
        (self.root / 'Cargo.toml').write_text('[workspace]\n[workspace.metadata.tauten]\nimage="example:test"\nimage-lite="example:lite@sha256:' + 'a' * 64 + '"\n')
        self.fake('uptime', 'echo "load average: 0.01, 0.02, 0.03"')
        self.fake('nproc', 'echo 8')

    def fake(self, name, body):
        path = self.root / name
        path.write_text('#!/bin/sh\n' + body + '\n')
        path.chmod(0o755)

    def invoke(self, *args, code=0):
        p = subprocess.run([CLI, 'tauten', 'tools', *args], cwd=self.root, env=self.env,
                           capture_output=True, text=True, timeout=15)
        self.assertEqual(p.returncode, code, (p.stdout, p.stderr))
        return p

    def test_inventory(self):
        self.env['PATH'] = str(self.root)
        args = ['--require', 'mutants', '--format', 'json']
        self.invoke(*args, code=2)
        self.fake('rustc', 'echo rustc ' + PINS['rust'])
        self.fake('rustup', 'echo rustup ' + PINS['rustup'])
        self.fake('cargo-tauten', 'echo cargo-tauten ' + VERSION)
        for report, status, code in [(None, 'missing', 1), ('27.1.01', 'differs', 1),
                                     (PINS['cargo-mutants'], 'ok', 0)]:
            if report:
                self.fake('cargo', 'echo cargo-mutants ' + report)
            result = self.invoke(*args, code=code)
            rows = {row['tool']: row for row in map(json.loads, result.stdout.splitlines())}
            self.assertEqual(set(rows), {'rust', 'rustup', 'cargo-tauten', 'cargo-mutants'})
            self.assertEqual(rows['cargo-mutants']['status'], status)
            self.assertEqual(set(rows['rust']), {'tool', 'pinned', 'found', 'status'})

    def test_limits(self):
        self.fake('docker', 'printf "%s\\n" "$@"; exit 41')
        p = self.invoke('run', '--cpus', '9', '--offline', '--', 'echo', 'two words', code=41)
        for arg in ['--cpus=2', '--memory=8g', '--memory-swap=8g', '--pids-limit=1024',
                    '--cpu-shares=512', '--network=none', '--pull=never', 'CARGO_BUILD_JOBS=2',
                    f'{self.root}:/workspace:ro', 'example:test', 'two words', '19', 'ionice', '-c3']:
            self.assertIn(arg, p.stdout.splitlines())
        self.assertIn('tag can move', p.stderr)
        self.env['TAUTEN_CPUS'] = '1'
        p = self.invoke('run', '--lite', '--', 'true', code=41)
        self.assertIn('--cpus=1', p.stdout)
        self.assertIn('example:lite@sha256:', p.stdout)
        self.assertNotIn('tag can move', p.stderr)
        self.fake('uptime', 'echo "load average: 4.01, 0.0, 0.0"')
        self.assertIn('load exceeds', self.invoke('run', '--no-wait', '--', 'true', code=2).stderr)

    def test_unavailable(self):
        for status in [125, 127]:
            self.fake('docker', f'exit {status}')
            self.assertIn('Docker or image example:test', self.invoke('run', '--', 'true', code=2).stderr)

    def test_lock(self):
        self.fake('docker', 'touch started; while ! test -f finish; do sleep 0.05; done')
        first = subprocess.Popen([CLI, 'tauten', 'tools', 'run', '--', 'true'], env=self.env, cwd=self.root)
        try:
            for _ in range(100):
                if (self.root / 'started').exists():
                    break
                time.sleep(.05)
            self.assertTrue((self.root / 'started').exists())
            p = self.invoke('run', '--no-wait', '--', 'true', code=2)
            self.assertIn(f'pid {first.pid}', p.stderr)
        finally:
            (self.root / 'finish').touch()
            self.assertEqual(first.wait(timeout=10), 0)


if __name__ == '__main__':
    unittest.main()
