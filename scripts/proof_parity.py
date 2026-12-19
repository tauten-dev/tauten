"""One-time release rehearsal: compare complete evidence, then probe ship reuse."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def output(*argv):
    return subprocess.check_output(argv, text=True).strip()


def evidence(record):
    if record['level'] != 'full' or not record['claims']:
        raise ValueError('parity requires full records')
    claims = {}
    for claim in record['claims']:
        key = (claim['file'], claim['function'])
        mutants = {}
        for result in claim['mutant_results']:
            name = result['mutant']
            if result['source'] != 'observed' or name in mutants:
                raise ValueError((key, name, 'not observed exactly once'))
            mutants[name] = (result['status'], sorted(result.get('broken', [])),
                             sorted(result.get('direct', [])))
        if set(mutants) != set(claim['mutants']) or key in claims:
            raise ValueError((key, 'incomplete inventory'))
        claims[key] = (claim['outcome'], claim['badge'], sorted(claim['theorems']), mutants)
    return claims


def identity(image):
    return output('docker', 'image', 'inspect', '--format',
                  '{{index .Config.Labels "dev.tauten.proofs-toolchain"}}', image)


def check_plan(cli, image, expected):
    label = identity(image)
    plan = subprocess.check_output([cli, 'tauten', 'proofs', '--level', 'ship', '--plan'],
                                   env=dict(os.environ, TAUTEN_PROOFS_TOOLCHAIN_ID=label), text=True)
    runs = {line.split()[1] for line in plan.splitlines() if line.startswith('  run ')}
    if runs != expected:
        raise ValueError(f'{image} unexpected plan: {plan}')
    print(f'{image} ({label}): {len(runs)} mutants selected')


def main(cli, image):
    prior = evidence(json.loads(output('git', 'show', 'HEAD:proofs/claims.json')))
    record = json.loads(Path('proofs/claims.json').read_text())
    current = evidence(record)
    if current != prior:
        raise ValueError([k for k in prior.keys() | current.keys() if prior.get(k) != current.get(k)])
    base = identity(image)
    if not base or any(c['inputs']['tool:proofs-toolchain'] != base for c in record['claims']):
        raise ValueError('gate did not record the base')
    mutants = {m for c in record['claims'] for m in c['mutants']}
    print(f'parity: {len(current)} claims and {len(mutants)} mutants match the base')
    check_plan(cli, image, set())
    # Add one CLI-only layer to a stopped container. Neither control runs
    # untrusted code or changes a tag used by the proof gate.
    container = output('docker', 'create', '--cpus=1', '--memory=1g', image, 'true')
    variants = []
    try:
        with tempfile.TemporaryDirectory() as tmp:
            changed = Path(tmp) / 'cargo-tauten'
            changed.write_bytes(Path(cli).read_bytes() + b'\0')
            changed.chmod(0o755)
            subprocess.run(['docker', 'cp', changed, container + ':/usr/local/bin/cargo-tauten'], check=True)
        variants.append(output('docker', 'commit', container))
        check_plan(cli, variants[-1], set())
        variants.append(output('docker', 'commit', '--change',
                               'LABEL dev.tauten.proofs-toolchain=sha256:' + '0' * 64, container))
        check_plan(cli, variants[-1], mutants)
    finally:
        output('docker', 'rm', container)
        for variant in variants:
            output('docker', 'image', 'rm', variant)


if __name__ == '__main__':
    main(*sys.argv[1:])
