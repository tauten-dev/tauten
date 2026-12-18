"""Install a compiler from a private, checksum-pinned rustup dist tree.

rustup normally fetches the channel's checksum from the same server as the
channel. Supply both locally instead, so the root of trust is tools.lock.toml.
"""
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import tomllib

HOST = 'x86_64-unknown-linux-gnu'
MUSL = 'x86_64-unknown-linux-musl'


def fetch(root, url, checksum):
    prefix = 'https://static.rust-lang.org/'
    if not url.startswith(prefix + 'dist/') or '..' in url:
        raise ValueError(url)
    dest = root / url.removeprefix(prefix)
    dest.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(['curl', '--fail', '--location', '--retry', '3', '-o', dest, url], check=True)
    with dest.open('rb') as f:
        if hashlib.file_digest(f, 'sha256').hexdigest() != checksum:
            raise ValueError(f'wrong checksum for {url}')
    return dest


def install(channel, url, checksum):
    components = ['cargo', 'rustc', 'rust-std']
    args = ['rustup', 'toolchain', 'install', channel, '--profile', 'minimal', '--no-self-update']
    if channel.startswith('nightly-'):
        extras = ['rust-src', 'rustc-dev', 'llvm-tools-preview']
    else:
        extras = ['clippy-preview', 'rustfmt-preview']
        args.extend(['--target', MUSL])
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        manifest = fetch(root, url, checksum)
        manifest.with_suffix('.toml.sha256').write_text(f'{checksum}  {manifest.name}\n')
        packages = tomllib.loads(manifest.read_text())['pkg']
        for name in components + extras:
            targets = packages[name]['target']
            archives = [targets['*' if name == 'rust-src' else HOST]]
            if name == 'rust-std' and MUSL in args:
                archives.append(targets[MUSL])
            for archive in archives:
                fetch(root, archive['xz_url'], archive['xz_hash'])
        for extra in extras:
            args.extend(['--component', extra])
        subprocess.run(args, env=dict(os.environ, RUSTUP_DIST_SERVER=root.as_uri()), check=True)


if __name__ == '__main__':
    install(*sys.argv[1:])
