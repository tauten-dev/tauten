"""Exercise the qualification prefix only. No tag/publish commands or credentials.

Run with cargo-tauten 0.9.1 on PATH: python3 rehearse.py TAUTEN_CLONE GRIPSACK_CLONE
Each clone must contain the named commit. Use a Tauten pin with a committed
*full* record, so the record control can't pass for the wrong reason.
"""
from pathlib import Path
import subprocess
import sys
import tempfile


def run(cwd, *argv, status=0, contains=''):
    p = subprocess.run(argv, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if p.returncode != status or contains not in p.stdout:
        raise SystemExit(f'{argv}: unexpected exit {p.returncode}\n{p.stdout}')
    if contains:
        print(' ', ' '.join(argv), f'=> {status}:', next(line.strip() for line in p.stdout.splitlines() if contains in line))
    return p.stdout.strip()


def commit(repo, path, text):
    path.write_text(text)
    run(repo, 'git', 'add', path.name if path.parent == repo else str(path.relative_to(repo)))
    run(repo, 'git', '-c', 'user.name=Rehearsal', '-c', 'user.email=local@example.invalid',
        '-c', 'commit.gpgsign=false', 'commit', '-qm', 'disposable negative control')


def rehearse(root, source, pin, kind):
    print(kind, pin)
    record = ['cargo', 'tauten', 'proofs', '--check-record', '--require-level', 'full']
    check = ['cargo', 'tauten', 'check', '--structure-only']
    if kind == 'binary':
        # Scoped profile from the adopter; whole-workspace check is not green.
        check += ['--package', 'gripsack-manifest']
    for control in ('failing-check', 'other-record', 'other-sha'):
        repo = root / (kind + '-' + control)
        run(root, 'git', 'clone', '-q', '--local', '--no-checkout', str(source), str(repo))
        run(repo, 'git', 'checkout', '-q', '--detach', pin)
        run(repo, 'git', 'remote', 'remove', 'origin')
        # Positive preconditions. Neither a partial lint run nor this prefix
        # stands in for either project's full qualification.
        run(repo, *check)
        run(repo, *record, contains='level: ok')
        if control == 'failing-check':
            if kind == 'binary':
                path = repo / 'crates/gripsack-manifest/Cargo.toml'
                commit(repo, path, path.read_text().replace('allowed-deps = ["toml", "sha2"]', 'allowed-deps = ["toml"]'))
                argv, reason = check, 'error[TAU-T003]'
            else:
                path = repo / 'Cargo.toml'
                commit(repo, path, path.read_text().replace('overflow-checks = true', 'overflow-checks = false'))
                argv, reason = check, 'error[TAU-H001]'
        elif control == 'other-record':
            path = repo / 'proofs/gate.sh'
            commit(repo, path, path.read_text() + '\n# changed gate control\n')
            argv, reason = record, 'fresh: '
        else:
            path = repo / 'README.md'
            commit(repo, path, path.read_text() + '\n')
            run(repo, *record, contains='level: ok')  # unchanged bound inputs
            argv, reason = ['test', run(repo, 'git', 'rev-parse', 'HEAD'), '=', pin], ''
        # Put a harmless marker in the exact position submission would have.
        marker = root / (repo.name + '.would-publish')
        script = 'marker=$1; shift; "$@" && touch "$marker"'
        out = subprocess.run(['sh', '-c', script, 'sh', str(marker), *argv], cwd=repo,
                             capture_output=True, text=True)
        text = out.stdout + out.stderr
        if (out.returncode != 1 or marker.exists() or reason not in text or
                (control == 'other-record' and 'fresh: ok' in text)):
            raise SystemExit(f'{control}: wrong refusal {out.returncode}: {text}')
        detail = next((s.strip() for s in text.splitlines() if reason and reason in s), 'candidate SHA differs')
        print(f'  {control}: exit 1; marker absent; {detail}')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        rehearse(Path(tmp), Path(sys.argv[1]).resolve(), 'c2e9f774bf2ea7edc9ba33bb8895e46b574287d9', 'crates')
        rehearse(Path(tmp), Path(sys.argv[2]).resolve(), 'c4916bc4c1fd182f8df8cc4600d87c52401cd621', 'binary')
