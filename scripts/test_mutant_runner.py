"""Real cargo-mutants control: a cap-induced test abort is caught, not a timeout.

The uncapped negative control only *reserves* memory; it never touches it.
Thus an unwired runner misses the replacement without risking the machine.
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def check(binary):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / 'src').mkdir()
        (root / 'Cargo.toml').write_text('''[package]
name = "cap-control"
version = "0.1.0"
edition = "2024"
[package.metadata.tauten]
tier = "kernel"
mutant-test-gib = 1
''')
        (root / 'src/lib.rs').write_text('''pub fn small() -> bool { true }
#[cfg(test)] mod tests {
    #[test] fn reserve_only() {
        if !super::small() {
            std::hint::black_box(Vec::<u8>::with_capacity(2usize << 30));
        }
    }
}
''')
        subprocess.run(['cargo', 'generate-lockfile'], cwd=root, check=True)
        for cap, code, expected in [('1', 0, 'caught 1'), ('0', 1, 'missed 1')]:
            result = subprocess.run([binary, 'tauten', 'mutants', '--jobs', '1'], cwd=root,
                                    capture_output=True, text=True,
                                    env={**os.environ, 'TAUTEN_MUTANTS_TEST_GIB': cap,
                                         'CARGO_TARGET_DIR': str(root / 'target'), 'RUST_TEST_THREADS': '1'})
            if result.returncode != code or expected not in result.stderr:
                raise RuntimeError(f'cap={cap}: expected {code}, {expected}: {result.stderr}')


def selection(binary):
    # A tests-only change under a directory whose name is not the package
    # name. A diff scan misses it; a changed-crate scan must block.
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / 'Cargo.toml').write_text('[workspace]\nmembers=["lib"]\nresolver="3"\n')
        (root / 'lib/src').mkdir(parents=True)
        (root / 'lib/tests').mkdir()
        (root / 'lib/Cargo.toml').write_text('[package]\nname="control"\nversion="0.1.0"\nedition="2024"\n[package.metadata.tauten]\ntier="core"\n')
        (root / 'lib/src/lib.rs').write_text('pub fn switch() -> bool { true }\n')
        test = root / 'lib/tests/law.rs'
        test.write_text('#[test] fn law() { assert!(control::switch()); }\n')
        env = {**os.environ, 'CARGO_TARGET_DIR': str(root / 'target')}
        def command(*args):
            return subprocess.check_output(args, cwd=root, env=env)
        def run(code, *args):
            p = subprocess.run([binary, 'tauten', 'mutants', '--jobs', '1', *args],
                               env=env, cwd=root, text=True, capture_output=True)
            if p.returncode != code:
                raise AssertionError(f'{args}: expected {code}, got {p.returncode}: {p.stderr}')
            return p
        command('cargo', 'generate-lockfile')
        command('git', 'init', '-q'); command('git', 'add', '.')
        def commit():
            command('git', '-c', 'user.name=Fixture', '-c', 'user.email=fixture@example.invalid',
                    'commit', '-qam', 'test observation')
        commit()
        test.write_text('#[test] fn law() { let _ = control::switch(); }\n'); commit()
        (root / 'tests.diff').write_bytes(command('git', 'diff', 'HEAD^...HEAD'))
        assert 'not run (selected 0)' in run(0, '--in-diff', 'tests.diff').stderr
        result = run(1, '--changed', 'HEAD^', '--print-entries')
        entry = json.loads(result.stdout)
        assert (entry['crate'], entry['count'], entry['kind']) == ('control', 1, 'debt')
        assert 'other shard' in run(0, '--shard', '1/2').stderr
        run(1, '--shard', '0/2'); run(1, '--record')
        assert not (root / 'tauten-mutants.json').exists()
        run(0, '--record', '--allow-increase'); run(0)
        test.write_text('#[test] fn law() { assert!(control::switch()); }\n')
        assert 'stale entry' in run(1, '-p', 'control').stderr
        run(0, '--file', 'lib/src/lib.rs')  # a partial run may not prune
        run(0, '--record')
        assert json.loads((root / 'tauten-mutants.json').read_text())['entries'] == []
        assert 'not run (selected 0)' in run(2, '--file', 'absent.rs').stderr
        # Add an earlier package to the workspace: control now belongs to
        # shard 1. Adding -p to bisect that shard must not renumber it.
        (root / 'first/src').mkdir(parents=True)
        (root / 'first/Cargo.toml').write_text((root / 'lib/Cargo.toml').read_text().replace('control', 'aaa'))
        (root / 'first/src/lib.rs').write_text('pub fn value() -> bool { true }\n')
        (root / 'Cargo.toml').write_text('[workspace]\nmembers=["lib","first"]\nresolver="3"\n')
        command('cargo', 'generate-lockfile')
        assert 'control: ok' in run(0, '-p', 'control', '--shard', '1/2').stderr
        assert 'control: not run (other shard)' in run(0, '-p', 'control', '--shard', '0/2').stderr
        test.write_text('#[test] fn law() { panic!("broken baseline"); }\n')
        assert 'could not run' in run(2, '-p', 'control').stderr


if __name__ == '__main__':
    binary = Path(sys.argv[1]).resolve()
    check(binary)
    selection(binary)
