"""Time existing Linux qualification commands in a disposable clone only.

Usage: taskset -c 12-15 python3 adopter-compose.py strop|gripsack CLONE NEW_RESULTS
One private builder per pair (never prune the host builder), actual build-time
checks included. Image downloads are charged to cold runs. No publication.
"""
import csv
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import time


def run(argv, **kw):
    return subprocess.run(argv, check=True, text=True, **kw)


def cpu():
    t = resource.getrusage(resource.RUSAGE_CHILDREN)
    return t.ru_utime + t.ru_stime


def main(project, clone, results):
    pins = {'strop': '9718bd1e1e66224156ebdeee25382039046f87b8',
            'gripsack': 'c4916bc4c1fd182f8df8cc4600d87c52401cd621'}
    if project not in pins or len(os.sched_getaffinity(0)) != 4:
        sys.exit('need one of the two projects and an explicit four-CPU affinity')
    os.chdir(clone)
    if (run(['git', 'rev-parse', 'HEAD'], capture_output=True).stdout.strip() != pins[project]
            or run(['git', 'status', '--porcelain'], capture_output=True).stdout):
        sys.exit('wrong pin or dirty clone')
    results.mkdir()
    pilot = Path('.ci/pilot.json')
    if project == 'gripsack':
        stages = [(row['id'], row['argv']) for row in json.loads(pilot.read_text())['gates']]
    else:
        stages = [('qualify', ['sh', '.github/scripts/release-local.sh', 'qualify', '0.81.0'])]
    affinity = sorted(os.sched_getaffinity(0))
    if affinity[-1] - affinity[0] != 3:
        sys.exit('use four consecutive CPUs (also used for the BuildKit worker)')
    cpus = f'{affinity[0]}-{affinity[-1]}'
    with (results / 'times.csv').open('w') as file:
        writer = csv.writer(file, lineterminator='\n')
        writer.writerow(('project', 'stage', 'pair', 'cache', 'wall_s', 'build_and_container_cpu_s', 'host_child_cpu_s', 'exit'))
        for pair in range(1, 4):
            name = f'tau135{project}{os.getpid()}p{pair}'
            group = name + '.slice'
            base = Path('docker-compose.yml').resolve()
            compose = ['docker', 'compose']
            services = run(compose + ['-f', str(base), '--profile', '*', 'config', '--services'], capture_output=True).stdout.split()
            overlay = results / f'caps-{pair}.json'
            overlay.write_text(json.dumps({'services': {s: {'cpuset': cpus, 'mem_limit': '6g',
                                             'cgroup_parent': group} for s in services}}))
            env = dict(os.environ, BUILDX_BUILDER=name, COMPOSE_PROJECT_NAME=name,
                       COMPOSE_FILE=f'{base}:{overlay}', BUILDKIT_PROGRESS='plain',
                       GH_REPO={'strop': 'stropdev/strop', 'gripsack': 'gripsack-dev/gripsack'}[project])
            run(['docker', 'buildx', 'create', '--name', name, '--driver', 'docker-container',
                 '--driver-opt', f'cpuset-cpus={cpus}',
                 '--driver-opt', 'memory=6g', '--driver-opt', 'default-load=true'])
            try:
                run(['docker', 'buildx', 'inspect', '--bootstrap', name])
                # With Docker's systemd driver the BuildKit container has its
                # own scope. Read the whole scope (including build steps), not
                # just its init process. Keep the services' slice alive even
                # when individual --rm containers disappear.
                cid = run(['docker', 'inspect', '--format', '{{.Id}}', f'buildx_buildkit_{name}0'], capture_output=True).stdout.strip()
                root = Path('/sys/fs/cgroup')
                stats = (root / 'system.slice' / f'docker-{cid}.scope' / 'cpu.stat', root / group / 'cpu.stat')
                run(['docker', 'run', '-d', '--rm', '--name', name, '--cgroup-parent', group,
                     '--memory=32m', '--cpuset-cpus', cpus, 'tauten-tools:local', 'sleep', 'infinity'])
                def usage():
                    return sum(int(dict(line.split() for line in stat.read_text().splitlines())['usage_usec']) for stat in stats)
                for state in ('cold', 'warm'):
                    for stage, argv in stages:
                        before, host, start = usage(), cpu(), time.monotonic()
                        log = results / f'{pair}-{state}-{stage}.log'
                        with log.open('w') as stream:
                            proc = subprocess.run(argv, env=env, stdout=stream, stderr=subprocess.STDOUT)
                        writer.writerow((project, stage, pair, state, f'{time.monotonic()-start:.3f}',
                                         f'{(usage()-before)/1e6:.3f}', f'{cpu()-host:.3f}', proc.returncode))
                        file.flush()
                        if proc.returncode:
                            sys.exit(f'{stage} failed; see {log}; no qualification')
            finally:
                try:
                    run(compose + ['--profile', '*', 'down', '-v', '--rmi', 'local'], env=env)
                finally:
                    subprocess.run(['docker', 'rm', '-f', name], capture_output=True)
                    run(['docker', 'buildx', 'rm', name])


if __name__ == '__main__':
    main(sys.argv[1], Path(sys.argv[2]).resolve(), Path(sys.argv[3]).resolve())
