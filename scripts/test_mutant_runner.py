"""Real cargo-mutants control: a cap-induced test abort is caught, not a timeout.

The uncapped negative control only *reserves* memory; it never touches it.
Thus an unwired runner misses the replacement without risking the machine.
"""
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


if __name__ == '__main__':
    check(Path(sys.argv[1]).resolve())
