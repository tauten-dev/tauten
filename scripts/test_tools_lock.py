"""Offline pin drift gate (#151). --write-args only refreshes Docker defaults."""
import json
from pathlib import Path
import re
import sys
import tomllib
import unittest
from urllib.parse import unquote

import yaml


ROOT = Path(__file__).resolve().parents[1]
LOCK = ROOT / 'docker/tools.lock.toml'
DOCKER = ROOT / 'docker/Dockerfile'
CLI = 'crates/cargo-tauten'
TEMPLATE = CLI + '/templates/proofs'
TOOLS = tomllib.loads(LOCK.read_text())['tool']
PINS = {tool['name']: tool for tool in TOOLS}
FULL = 'ghcr.io/tauten-dev/tauten:'
TEMPLATE_IMAGE = FULL + '{{TAUTEN_VERSION}}'
RELEASE = tomllib.loads((ROOT / 'Cargo.toml').read_text())['workspace']['package']['version']


def version(name):
    return PINS[name]['version']


def defaults():
    for tool in TOOLS:
        name = tool['name'].upper().replace('-', '_')
        for field in ('version', 'url', 'sha256', 'cbmc', 'kissat'):
            if field in tool:
                yield f"ARG {name}_{field.upper()}={tool[field]}"


def write_args():
    before, tail = DOCKER.read_text().split('# BEGIN pins\n')
    _, after = tail.split('# END pins\n')
    DOCKER.write_text(before + '# BEGIN pins\n' + '\n'.join(defaults()) + '\n# END pins\n' + after)


class ToolLock(unittest.TestCase):
    def test_inventory(self):
        self.assertEqual(len(PINS), len(TOOLS), 'duplicate tool')
        self.assertEqual(set(PINS), set('ubuntu proofs-toolchain charon-nightly charon elan '
                                      'lean aeneas mathlib rust-image rustup rust cargo-deny '
                                      'cargo-mutants kani kani-verifier kani-nightly java tlc'.split()))
        self.assertEqual(version('kani-verifier'), version('kani'))
        for name, tool in PINS.items():
            with self.subTest(tool=name):
                self.assertRegex(tool['sha256'], r'^[0-9a-f]{64}$')
                for key in ('install', 'license', 'version', 'url'):
                    self.assertTrue(tool[key])
                if tool['install'] == 'image':
                    self.assertTrue(tool['url'].endswith(':' + version(name)))
                else:
                    self.assertTrue(tool['url'].startswith('https://'))
                    self.assertIn(version(name).removeprefix('nightly-'), unquote(tool['url']))
        self.assertTrue(version('rust-image').startswith(version('rust') + '-'))
        self.assertEqual(version('proofs-toolchain'),
                         f"lean-{version('lean')}-aeneas-{version('aeneas')[-7:]}-charon-{version('charon')[:7]}")
        self.assertEqual(LOCK.read_bytes(), (ROOT / CLI / 'tools.lock.toml').read_bytes())

    def check_dockerfile(self, text):
        args = [line for line in text.splitlines() if re.match(r'(?i)^\s*arg\s+.*=', line)]
        self.assertEqual(args, list(defaults()), 'run scripts/test_tools_lock.py --write-args')
        self.assertIn('FROM ${RUST_IMAGE_URL}@sha256:${RUST_IMAGE_SHA256} AS toolchain', text.splitlines())
        for line in text.splitlines():
            if re.match(r'(?i)^\s*add\s', line):
                self.assertRegex(line, r'^ADD --checksum=sha256:\$\{([A-Z0-9_]+)_SHA256\} \$\{\1_URL\} ')

    def test_dockerfile(self):
        text = DOCKER.read_text()
        self.check_dockerfile(text)
        for bad in (text.replace('ARG CARGO_DENY_VERSION=', 'ARG CARGO_DENY_VERSION=0.'),
                    text.replace('--checksum=sha256:${CARGO_DENY_SHA256} ', '')):
            with self.assertRaises(AssertionError):
                self.check_dockerfile(bad)

    def check_pin(self, path, text):
        image = PINS['proofs-toolchain']['url']
        tag = TEMPLATE_IMAGE if path.startswith(TEMPLATE) else 'tauten:local'
        if path == 'proofs/run.sh':
            tag = FULL + '$version'
        default = '${PROOFS_IMAGE:-' + tag + '}'
        if path.endswith('run.sh'):
            self.assertEqual(re.findall(r'^image=(.*)$', text, re.M), [f'"{default}"'])
        elif path == 'compose.yaml':
            services = yaml.safe_load(text)['services']
            for service in ('gate', 'mutants'):
                self.assertEqual(services[service]['image'], '${TAUTEN_LITE_IMAGE:-' + FULL + RELEASE + '-lite}')
        elif path.endswith('.yaml'):
            self.assertEqual(yaml.safe_load(text)['services']['proofs']['image'], default)
        elif path.endswith('proofs.yml'):
            self.assertEqual(yaml.safe_load(text)['env']['PROOFS_IMAGE'], tag)
            self.assertIn('scripts/rehearse-images --candidate full', text)
        elif path.endswith('README.md'):
            self.assertIn(f'`docker pull {tag}`', text)
        elif path.endswith('TRUST.md'):
            self.assertIn(f'## Toolchain (pinned; `{image}`)', text)
            if path == 'proofs/TRUST.md':
                self.assertIn(f"(stable {version('rust').removesuffix('.0')})", text)
                self.assertIn(f"`CARGO_MUTANTS_VERSION={version('cargo-mutants')}`", text)
            rows = text.split('## Toolchain ', 1)[1].split('\n\n', 2)[1].splitlines()[2:]
            pins = [row.split('|')[2].strip() for row in rows]
            expected = [
                f"Charon `{version('charon')[:7]}` on `{version('charon-nightly')}`",
                f"`{version('aeneas')}`", 'v' + version('lean'), '`lake-manifest.json`',
                '`propext`, `Classical.choice`, `Quot.sound`',
            ]
            if path == 'proofs/TRUST.md':
                expected += [f"`{version('kani')}` (CBMC `{PINS['kani']['cbmc']}`)", f"`{version('tlc')}`"]
            self.assertEqual(pins, expected)
        elif path.endswith('lean-toolchain'):
            self.assertEqual(text.strip(), 'leanprover/lean4:v' + version('lean'))
        elif path.endswith('lake-manifest.json'):
            self.assertEqual([p['rev'] for p in json.loads(text)['packages'] if p['name'] == 'mathlib'],
                             [version('mathlib')])
        else:
            self.assertEqual(tomllib.loads(text)['toolchain']['channel'], version('rust'))

    def test_consumers_and_planted_drift(self):
        cases = [('compose.proofs.yaml', 'tauten:local'), (TEMPLATE + '/compose.yaml', TEMPLATE_IMAGE),
                 ('compose.yaml', FULL + RELEASE), ('proofs/TRUST.md', version('kani')),
                 ('proofs/TRUST.md', version('tlc')), ('.github/workflows/proofs.yml', 'tauten:local'),
                 (TEMPLATE + '/README.md', TEMPLATE_IMAGE),
                 ('rust-toolchain.toml', version('rust')),
                 (CLI + '/templates/new/rust-toolchain.toml', version('rust'))]
        for directory in ['proofs', TEMPLATE]:
            cases.extend([(directory + '/run.sh', FULL),
                          (directory + '/lean-toolchain', version('lean')),
                          (directory + '/lake-manifest.json', version('mathlib')),
                          (directory + '/TRUST.md', version('charon-nightly'))])
        for path, pin in cases:
            with self.subTest(path=path):
                text = (ROOT / path).read_text()
                self.check_pin(path, text)
                with self.assertRaises(AssertionError):
                    self.check_pin(path, text.replace(pin, pin + '-changed'))


if __name__ == '__main__':
    if sys.argv[1:] == ['--write-args']:
        write_args()
    else:
        unittest.main()
