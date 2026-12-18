"""Measure BuildKit's docker archive, not shared/virtual sizes from image ls."""
import gzip
import json
from pathlib import Path
import sys
import tarfile


def inspect(path):
    with tarfile.open(path) as archive:
        def read(name):
            return json.load(archive.extractfile(name))

        def blob(desc):
            return 'blobs/' + desc['digest'].replace(':', '/')

        manifest, = read('index.json')['manifests']
        layers = read(blob(manifest))['layers']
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
    if len(sys.argv) == 2:
        print(json.dumps(inspect(sys.argv[1])))
    else:
        compare(*(json.loads(Path(p).read_text())['layers'] for p in sys.argv[1:]))
