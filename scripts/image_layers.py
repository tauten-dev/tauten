"""Measure BuildKit's docker archive, not shared/virtual sizes from image ls."""
import gzip
import json
from pathlib import Path
import subprocess
import sys
import tarfile
import tomllib


def base_manifest(ref):
    return json.loads(subprocess.check_output(['docker', 'buildx', 'imagetools', 'inspect', '--raw', ref]))


def check_base(labels, layers):
    tools = tomllib.loads(Path('docker/tools.lock.toml').read_text())['tool']
    base = next(t for t in tools if t['name'] == 'proofs-toolchain')
    identity = 'sha256:' + base['sha256']
    index = base_manifest(base['url'] + '@' + identity)
    platform, = [m for m in index['manifests'] if m['platform']['os'] == 'linux'
                 and m['platform']['architecture'] == 'amd64']
    manifest = base_manifest(base['url'] + '@' + platform['digest'])
    check_prefix(identity, labels.get('dev.tauten.proofs-toolchain'),
                 [l['digest'] for l in manifest['layers']], [l['digest'] for l in layers])


def check_prefix(expected, label, base, layers):
    if not base or expected != label or layers[:len(base)] != base:
        raise ValueError('proof toolchain label or layer prefix does not match the locked base')


def inspect(path, full):
    with tarfile.open(path) as archive:
        def read(name):
            return json.load(archive.extractfile(name))

        def blob(desc):
            return 'blobs/' + desc['digest'].replace(':', '/')

        manifest, = read('index.json')['manifests']
        image = read(blob(manifest))
        layers = image['layers']
        if full:
            check_base(read(blob(image['config']))['config']['Labels'], layers)
        size = 0
        for layer in layers:
            if not layer['mediaType'].endswith('gzip'):
                raise ValueError('expected gzip for pull-size measurement')
            with gzip.GzipFile(fileobj=archive.extractfile(blob(layer))) as data:
                while chunk := data.read(1024 * 1024):
                    size += len(chunk)
        return {'unpacked_bytes': size, 'pull_bytes': sum(x['size'] for x in layers),
                'layers': [x['digest'] for x in layers]}


def compare(lite, changed, full):
    if lite[:-1] != changed[:-1] or lite[-1] == changed[-1]:
        raise ValueError('the binary change must affect exactly the final layer')
    if len(lite) <= 4 or len(full) <= 4 or lite[-4:] != full[-4:]:
        raise ValueError('full and lite do not share all four tool layers')


if __name__ == '__main__':
    if len(sys.argv) == 3:
        print(json.dumps(inspect(sys.argv[1], sys.argv[2] == 'full')))
    else:
        compare(*(json.loads(Path(p).read_text())['layers'] for p in sys.argv[1:]))
