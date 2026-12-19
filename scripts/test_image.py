"""Run inside each candidate as the non-root owner of /workspace, offline."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import tomllib
import zipfile


def run(*argv, status=0, contains=None):
    proc = subprocess.run(argv, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          timeout=180)
    print('+', *argv, '\n', proc.stdout, flush=True)
    if proc.returncode != status or (contains and contains not in proc.stdout):
        raise SystemExit(f'{argv}: exit {proc.returncode}, expected {status} and {contains!r}')
    return proc.stdout


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def probe(version, *argv):
    output = run(*argv)
    require(re.search(r'(?<![\w.])' + re.escape(version) + r'(?![\w.])', output),
            f'{argv}: expected {version}')


def inventory(full):
    require(os.getuid() != 0 and os.getuid() == Path('/workspace').stat().st_uid,
            'expected the non-root checkout owner')
    lock = Path('/etc/tauten/tools.lock.toml').read_bytes()
    require(lock == Path('/workspace/docker/tools.lock.toml').read_bytes(), 'wrong image lock')
    tools = {t['name']: t for t in tomllib.loads(lock.decode())['tool']}
    v = {name: tool['version'] for name, tool in tools.items()}
    cli = tomllib.loads(Path('/workspace/Cargo.toml').read_text())['workspace']['package']['version']
    probe(cli, 'cargo', 'tauten', '--version')
    probe(v['cargo-mutants'], 'cargo', 'mutants', '--version')
    probe(v['cargo-deny'], 'cargo', 'deny', '--version')
    probe(v['rustup'], 'rustup', '--version')
    probe(v['rust'], 'rustc', '--version')
    run('cargo', 'clippy', '--version')
    run('rustfmt', '--version')
    probe(v['kani'], 'cargo', 'kani', '--version')
    kani = Path(os.environ['KANI_HOME']) / ('kani-' + v['kani'])
    probe(tools['kani']['cbmc'], kani / 'bin/cbmc', '--version')
    probe(tools['kani']['kissat'], kani / 'bin/kissat', '--version')
    require((kani / 'toolchain').resolve(strict=True).name == v['kani-nightly'] + '-x86_64-unknown-linux-gnu',
            'wrong Kani compiler')
    probe(v['java'], 'java', '-version')
    jar = Path(os.environ['TLA2TOOLS_JAR'])
    require(hashlib.sha256(jar.read_bytes()).hexdigest() == tools['tlc']['sha256'], 'wrong TLC jar')
    with zipfile.ZipFile(jar) as archive:
        manifest = archive.read('META-INF/MANIFEST.MF').decode().splitlines()
    require('X-Git-Tag: v' + v['tlc'] in manifest, 'wrong TLC release')
    if full:
        run('cargo', 'tauten', 'tools', '--format', 'json')
        probe(v['charon'], 'charon', 'version')
        probe(v['charon-nightly'], 'charon', 'toolchain-version')
        probe(v['aeneas'], 'aeneas', '-version')
        probe(v['lean'], 'lean', '--version')
        probe(v['lean'], 'lake', '--version')
        probe(v['elan'], 'elan', '--version')
        mathlib = '/work/proofs/.lake/packages/mathlib'
        probe(v['mathlib'], 'git', '-c', 'safe.directory=' + mathlib, '-C', mathlib, 'rev-parse', 'HEAD')
    else:
        for lane in ('bounded', 'mutants'):
            run('cargo', 'tauten', 'tools', '--require', lane)
        require(not Path('/opt/elan').exists(), 'lite contains proof tools')
    return v


def kani(stable):
    Path('Cargo.toml').write_text('[package]\nname="smoke"\nversion="0.1.0"\nedition="2024"\n')
    Path('src').mkdir()
    source = Path('src/lib.rs')
    source.write_text('''#[cfg(kani)]
#[kani::proof]
fn identity() {
    let n: u8 = kani::any();
    assert!(n.wrapping_add(0) == n);
}
''')
    Path('build.rs').write_text('''fn main() {
    let rustc = std::process::Command::new(std::env::var_os("RUSTC").unwrap())
        .arg("--version").output().unwrap();
    println!("cargo:warning=compiler: {}", String::from_utf8(rustc.stdout).unwrap());
}
''')
    run('cargo', 'build', '--offline', contains=f'compiler: rustc {stable} ')
    Path('build.rs').unlink()
    cmd = ['cargo', 'kani', '--harness', 'identity', '--unwind', '2']
    run(*cmd, contains='VERIFICATION:- SUCCESSFUL')
    source.write_text(source.read_text().replace('wrapping_add(0)', 'wrapping_add(1)'))
    failure = run(*cmd, status=1, contains='VERIFICATION:- FAILED')
    require('wrapping_add(1)' in failure, 'Kani failed for the wrong reason')


def tlc():
    Path('Smoke.tla').write_text(r'''---- MODULE Smoke ----
EXTENDS Naturals
VARIABLE n
Init == n = 0
Next == n' = (n + 1) % 2
Small == n < 2
Zero == n = 0
====
''')
    for inv, status, message in [('Small', 0, 'Model checking completed. No error has been found.'),
                                 ('Zero', 12, 'Invariant Zero is violated')]:
        cfg = inv + '.cfg'
        Path(cfg).write_text('INIT Init\nNEXT Next\nINVARIANT ' + inv + '\n')
        run('java', '-Xmx512m', '-cp', os.environ['TLA2TOOLS_JAR'], 'tlc2.TLC', '-workers', '1',
            '-config', cfg, 'Smoke', status=status, contains=message)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as work:
        os.chdir(work)
        pins = inventory(sys.argv[1] == 'full')
        kani(pins['rust'])
        tlc()
