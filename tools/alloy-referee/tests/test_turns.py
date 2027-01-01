#!/usr/bin/env python3
"""Tests of sharing one capped slice: limits that are set once, turns, solves that end without a result,
and the reader's own slice.  A stub stands in for Alloy; no model is solved.

Usage: test_turns.py [--only NAME] [--out DIR]

Everything runs in slices of this process's own (alloytestPID...), never in alloy-capped.slice.  What
needs a systemd user manager or Alloy's JAR is skipped, with a note, where there is none.
Outputs go to a temporary directory under $TMPDIR, or under tests/out when it is not set.
"""
import argparse
import contextlib
import fcntl
import glob
import io
import json
import os
import resource
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.dont_write_bytecode = True
sys.path[:0] = [ROOT, HERE]
import reader  # noqa: E402
import referee  # noqa: E402
from run_tests import CAPPED, capped, expect, failures, script  # noqa: E402

SLICE = f"alloytest{os.getpid()}"
RUN = os.path.join(os.environ.get("XDG_RUNTIME_DIR") or f"/run/user/{os.getuid()}", "alloy-capped")
MODEL = "sig A {}\nfact F {\nsome A\nA = A\n}\nassert T { some A }\ncheck T for 2 expect 0\n" \
        "assert U { some A or no A }\ncheck U for 2 expect 0\n"

# `work NAME SECONDS` notes its start and end in $LOG; `exec` answers like Alloy: every run is SAT, every check
# UNSAT unless its file has a clause replaced by `(no none)`; $0.say can change that for files of one name:
# a word, a number of seconds to take, or {"log", "exit", "drop"}: other progress lines, status, no receipt
# entries, or "receipt": what it says instead.
STUB = r'''#!/usr/bin/env python3
import json, os, re, signal, subprocess, sys, time
log = open(os.environ["LOG"], "a", buffering=1) if "LOG" in os.environ else None
cgroup = open("/proc/self/cgroup").read().split("::")[-1].strip()
if sys.argv[1] == "version":
    print(os.environ.get("STUB_VERSION", "stub"))
elif sys.argv[1] == "work":
    print(f"start {sys.argv[2]} {time.time()}", file=log)
    time.sleep(float(sys.argv[3]))
    print(f"end {sys.argv[2]} {time.time()}", file=log)
elif sys.argv[1] == "limits":
    print(open(f"/sys/fs/cgroup{os.path.dirname(cgroup)}/memory.max").read().strip(),
          open(f"/sys/fs/cgroup{os.path.dirname(cgroup)}/cpu.max").read().strip())
elif sys.argv[1] == "hold":
    b = bytearray(b"x") * (int(sys.argv[2]) << 20)
    print("held", flush=True)
    sys.stdin.read()
elif sys.argv[1] == "locks":
    fds = [os.readlink(f"/proc/self/fd/{n}") for n in os.listdir("/proc/self/fd") if os.path.exists(f"/proc/self/fd/{n}")]
    print(sorted(os.path.basename(x).split(".")[0] for x in fds if "/alloy-capped/" in x))
elif sys.argv[1] == "family":  # a solver in a child, and a launcher that would outlive it
    subprocess.run([sys.executable, "-c", "b = bytearray(b'x') * (400 << 20)"])
    print("survived")
elif sys.argv[1] == "exec":
    path, out = sys.argv[-1], sys.argv[sys.argv.index("-o") + 1]
    name, text = os.path.basename(path), open(path).read()
    print(name, os.getpid(), file=log)
    try:
        say = json.load(open(sys.argv[0] + ".say"))
    except OSError:
        say = {}
    odd = {}
    for start, todo in say.items():
        if name.startswith(start) and todo:
            what = todo.pop(0)
            json.dump(say, open(sys.argv[0] + ".say", "w"))
            if what == "kill":
                os.kill(os.getpid(), signal.SIGKILL)
            elif what == "hog":
                b = bytearray(b"x") * (400 << 20)
            elif what == "crash":
                sys.exit("something broke")
            elif what == "exit137":
                sys.exit(137)
            elif isinstance(what, dict):
                odd = what
            else:
                time.sleep(what)
    os.makedirs(out)
    flip = "(no none)" in text
    res = {c: {"solution": [1] if kind == "run" or flip else []}
           for c, kind in re.findall(r"^(referee_cmd_\d+): (run|check)", text, re.M)}
    lines = "".join(f"{n:02}. check {c}            0       {'SAT' if r['solution'] else 'UNSAT'}\n" for n, (c, r) in enumerate(res.items()))
    print(odd.get("log", lines), end="")
    for c in odd.get("drop", ()):
        del res[c]
    json.dump(odd.get("receipt", {"commands": res}), open(os.path.join(out, "receipt.json"), "w"))
    sys.exit(odd.get("exit", 0))
'''


callers = []


def start(stub, *args, **env):
    full = {k: v for k, v in os.environ.items() if not k.startswith("ALLOY")}
    full.update(ALLOY_BIN=stub, **env)
    p = subprocess.Popen([CAPPED, *args], env=full, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE, text=True, start_new_session=True)
    callers.append(p)
    return p


def shim(out, answers, rest=f'exec {shutil.which("systemctl")} "$@"'):
    """A PATH whose `systemctl show` gives these answers, {property: value}, and does `rest` otherwise."""
    cases = "".join(f'*"-p {k} "*) echo "{v}" ;; ' for k, v in answers.items())
    script(os.path.join(out, "bin", "systemctl"),
           f'#!/bin/sh\ncase "$*" in {cases}*) {rest} ;; esac\n')
    return os.path.join(out, "bin") + os.pathsep + os.environ["PATH"]


def finish(p, stdin=None):
    so, se = p.communicate(stdin, timeout=60)
    return p.returncode, so, se


def until(what, seconds=20):
    end = time.time() + seconds
    while time.time() < end:
        if what():
            return True
        time.sleep(0.05)
    return False


def log_lines(path):
    try:
        with open(path) as f:
            return [line.split() for line in f]
    except OSError:
        return []


def started(log):
    return [x[1] for x in log_lines(log) if x[0] == "start"]


# ---------------------------------------------------------------- limits


def test_limits(out, stub, slice_):
    env = {"ALLOY_BIN": stub, "ALLOY_SLICE": slice_}
    # several first callers at once, each with a limit of its own: one limit, and the others are told
    sizes = [128, 160, 192, 224, 256]
    got = [finish(p) for p in [start(stub, "limits", ALLOY_SLICE=slice_, ALLOY_MEM_MAX=f"{n}M", ALLOY_CPU_QUOTA="100%")
                               for n in sizes]]
    seen = {so for _, so, _ in got}
    expect("limits", "first callers at once see one limit", (len(seen), {code for code, _, _ in got}), (1, {0}))
    first = int(seen.pop().split()[0]) >> 20
    expect("limits", "every other one is told", ["ALLOY_MEM_MAX" in se and "is ignored" in se for _, _, se in got],
           [n != first for n in sizes])
    # later callers
    now = f"{first << 20} 100000 100000\n"
    expect("limits", "a caller without a setting is not told", capped("limits", **env), (0, now, ""))
    expect("limits", "nor one with the same", capped("limits", ALLOY_MEM_MAX=f"{first}M", ALLOY_CPU_QUOTA="100%", **env), (0, now, ""))
    for name, value in (("ALLOY_MEM_MAX", "1G"), ("ALLOY_CPU_QUOTA", "150%"), ("ALLOY_RUNS_MAX", "7")):
        code, so, se = capped("limits", **{name: value}, **env)
        expect("limits", f"{name} of a later caller", (code, so, f"{name}={value} is ignored" in se, "--limits" in se),
               (0, now, True, True))
    # the documented way
    code, so, se = capped("--limits", ALLOY_MEM_MAX="320M", ALLOY_RUNS_MAX="3", **env)
    expect("limits", "changed for all", (code, "memory 320M" in so, "3 runs at once" in so, se), (0, True, True, ""))
    expect("limits", "and it lasts", capped("limits", **env), (0, f"{320 << 20} 100000 100000\n", ""))
    p = start(stub, "hold", "200", ALLOY_SLICE=slice_)
    p.stdout.readline()
    code, so, se = capped("--limits", ALLOY_MEM_MAX="128M", **env)
    expect("limits", "not below what is in use", (code, "nothing was changed" in se), (1, True))
    expect("limits", "the run lives on", finish(p, "")[0], 0)
    expect("limits", "unchanged", capped("limits", **env)[1], f"{320 << 20} 100000 100000\n")
    expect("limits", "below, once it is free", capped("--limits", ALLOY_MEM_MAX="128M", **env)[0], 0)
    # the number of runs at once follows the limit, if nobody set it
    os.remove(os.path.join(RUN, slice_ + ".slice", "runs"))
    for gb, runs in ((1, 1), (5, 1), (9, 1), (12, 2), (16, 3), (24, 4)):
        so = capped("--limits", PATH=shim(out, {"MemoryMax": gb << 30}), **env)[1]
        expect("limits", f"runs at once in {gb} GB", f" {runs} runs at once" in so, True)
    # the lock on all this is held for an instant; Alloy inherits none but its turn
    for role, path, want in (("", os.environ["PATH"], ["turn"]), ("reader", os.environ["PATH"], []),
                             ("", shim(out, {"MemoryMax": ""}, "exit 1"), [])):
        code, so, se = capped("locks", ALLOY_CAPPED_ROLE=role, PATH=path, **env)
        expect("limits", f"locks of a run, role '{role}'", (code, so), (0, f"{want}\n"))
    expect("limits", "the last one ran without a cap", "cap is not in force" in se, True)
    lock = os.path.join(RUN, slice_ + ".slice", "lock")
    with open(lock, "a") as f:
        fcntl.flock(f, fcntl.LOCK_EX)  # as a caller that was suspended at the wrong instant
        for args in (["limits"], ["--limits"]):
            began = time.time()
            code, _, se = capped(*args, ALLOY_CAPPED_WAIT="2", **env)
            expect("limits", f"{args[0]}: a lock that stays", (code, "was not free within 2s" in se, time.time() - began < 10), (75, True, True))
    os.chmod(lock, 0)
    if not os.access(lock, os.W_OK):  # else this is root
        code, so, se = capped("limits", **env)
        expect("limits", "a lock that cannot be opened", (code, so, "cannot open" in se), (2, "", True))
    os.chmod(lock, 0o644)
    # a run is killed as a whole
    expect("limits", "no launcher outlives its solver", capped("family", **env)[:2], (-signal.SIGKILL, ""))


# ---------------------------------------------------------------- turns


def test_turns(out, stub, slice_):
    log = os.path.join(out, "log")
    env = {"ALLOY_SLICE": slice_, "LOG": log}
    capped("--limits", ALLOY_SLICE=slice_, ALLOY_MEM_MAX="512M", ALLOY_RUNS_MAX="2")
    ps = []
    for i in range(7):
        ps.append(start(stub, "work", str(i), "1.5", **env))
        time.sleep(0.15)
    expect("turns", "a version does not wait", capped("version", ALLOY_BIN=stub, ALLOY_SLICE=slice_, ALLOY_CAPPED_WAIT="0")[:2],
           (0, "stub\n"))
    so = capped("--limits", ALLOY_SLICE=slice_)[1]
    expect("turns", "--limits counts", "2 running, 5 waiting" in so, True)
    res = [finish(p) for p in ps]
    expect("turns", "all ran", [code for code, _, _ in res], [0] * 7)
    events = sorted((float(t), 1 if what == "start" else -1) for what, _, t in log_lines(log))
    running, most = 0, 0
    for _, step in events:
        running += step
        most = max(most, running)
    expect("turns", "at most two at once", most, 2)
    expect("turns", "the wait is printed", ["waiting for a turn" in se and "has its turn after" in se for _, _, se in res],
           [False] * 2 + [True] * 5)

    # order of arrival. One turn, so that the order in the log is that of the turns, and each caller starts when the
    # one before has its ticket. The first ends when a later one would be the next to look, were there no order.
    capped("--limits", ALLOY_SLICE=slice_, ALLOY_RUNS_MAX="1")
    os.remove(log)

    def tickets():
        with open(os.path.join(RUN, slice_ + ".slice", "tickets")) as f:
            return int(f.read() or 0)

    ps = [start(stub, "work", "0", "2.5", **env)]
    until(lambda: started(log))
    for i in range(1, 7):
        drawn = tickets()
        ps.append(start(stub, "work", str(i), "0.1", **env))
        until(lambda: tickets() > drawn)
        time.sleep(0.15)
    expect("turns", "all of them ran", [finish(p)[0] for p in ps], [0] * 7)
    expect("turns", "in the order of arrival", started(log), list("0123456"))

    # a caller that gives up, one that is killed while it waits, one that is killed while it runs
    os.remove(log)
    holder = start(stub, "work", "holder", "50", **env)
    until(lambda: started(log))
    began = time.time()
    code, _, se = capped("work", "never", "0", ALLOY_BIN=stub, ALLOY_CAPPED_WAIT="2", **env)
    expect("turns", "a bounded wait", (code, "Alloy was not started" in se, 2 <= time.time() - began < 6), (75, True, True))
    dead = start(stub, "work", "dead", "0", **env)
    time.sleep(0.7)
    held = []
    for _ in range(50):  # what the children of a waiting wrapper have open
        for pid in subprocess.run(["pgrep", "-P", str(dead.pid)], capture_output=True, text=True).stdout.split():
            with contextlib.suppress(OSError):
                if open(f"/proc/{pid}/comm").read().strip() == "sleep":
                    held.append([x for x in map(os.readlink, glob.glob(f"/proc/{pid}/fd/*")) if "ticket" in x])
        time.sleep(0.05)
    expect("turns", "no child holds the ticket", (len(held) > 0, [x for x in held if x]), (True, []))
    last = start(stub, "work", "last", "0", **env)
    time.sleep(0.7)
    os.kill(dead.pid, signal.SIGKILL)  # the wrapper alone, its children live on
    os.kill(holder.pid, signal.SIGKILL)
    expect("turns", "killed callers block nobody", (finish(last)[0], started(log)), (0, ["holder", "last"]))
    # a caller that is suspended in the queue is passed, and takes its turn when it goes on
    holder2 = start(stub, "work", "holder2", "3", **env)
    until(lambda: "holder2" in started(log))
    asleep = start(stub, "work", "asleep", "0", **env)
    time.sleep(0.7)
    behind = start(stub, "work", "behind", "0", **env)
    time.sleep(0.7)
    os.killpg(asleep.pid, signal.SIGSTOP)
    expect("turns", "a suspended caller is passed", (finish(behind)[0], started(log)[-1], asleep.poll()), (0, "behind", None))
    os.killpg(asleep.pid, signal.SIGCONT)
    expect("turns", "and goes on later", (finish(asleep)[0], started(log)[-1], finish(holder2)[0]), (0, "asleep", 0))
    for p in (dead, holder):
        with contextlib.suppress(ProcessLookupError):
            os.killpg(p.pid, signal.SIGKILL)
        finish(p)


def test_pressure(out, stub, slice_):
    """The slice's memory.pressure is a file of this test, through a stand-in for `systemctl show`."""
    log, cgroup = os.path.join(out, "log"), os.path.join(out, "cgroup")
    os.makedirs(cgroup)

    def press(percent):
        with open(os.path.join(cgroup, "memory.pressure"), "w") as f:
            f.write(f"some avg10=99.00 avg60=0.00 avg300=0.00 total=5\nfull avg10={percent} avg60=0.00 avg300=0.00 total=5\n")

    env = {"ALLOY_SLICE": slice_, "LOG": log, "PATH": shim(out, {"ControlGroup": f"/../../..{cgroup}"})}
    capped("--limits", ALLOY_SLICE=slice_, ALLOY_MEM_MAX="512M", ALLOY_RUNS_MAX="3")
    press("80.12")
    first = start(stub, "work", "first", "4", **env)
    expect("pressure", "a run alone does not wait for it", until(lambda: started(log) == ["first"], 3), True)
    second = start(stub, "work", "second", "3", **env)
    time.sleep(1.5)
    expect("pressure", "the next one waits though turns are free", started(log), ["first"])
    press("9.99")
    expect("pressure", "until it falls", until(lambda: started(log) == ["first", "second"], 2.4), True)
    press("80.12")
    third = start(stub, "work", "third", "0", **env)
    res = [finish(p) for p in (first, second, third)]
    expect("pressure", "or until nothing runs", [code for code, _, _ in res], [0, 0, 0])
    expect("pressure", "what is printed", ["stalled on memory 80% of the time" in se for _, _, se in res], [False, True, True])
    ends = {(a, b): float(t) for a, b, t in log_lines(log)}
    expect("pressure", "third came after both", ends["start", "third"] > max(ends["end", "first"], ends["end", "second"]), True)


# ---------------------------------------------------------------- solves without a result


def say(stub, what):
    with open(stub + ".say", "w") as f:
        json.dump(what, f)


def cached(r):
    with open(r.cache_path) as f:
        return [json.loads(line)["r"] for line in f.readlines()[1:]]


def new_runner(out, alloy, timeout=20.0, log=lambda msg: None):
    d = tempfile.mkdtemp(dir=out)
    return referee.Runner(alloy, "test", d, timeout, "", 3, log)


def line(name, result, kind="check", n=0):
    return f"{n:02}. {kind} {name}            0    1/1     {result}\n"


def test_evidence(out, stub, _):
    """A verdict needs a normal exit, a receipt entry and the command's own progress line, all in agreement."""
    me, other, check = "referee_cmd_0", "referee_cmd_7", [("check { no none }", ())]
    full = line(me, "UNSAT")
    for name, odd, want in (
            ("all three", {}, "UNSAT"),
            ("with backspaces, as Alloy prints them", {"log": f"00. check {me}            0\b\b\b\b\b    1/1     UNSAT\n"}, "UNSAT"),
            ("among other output", {"log": f"Picked up JAVA_TOOL_OPTIONS: -Xmx1g\n{full}c last restart\n"}, "UNSAT"),
            ("no line", {"log": ""}, "aborted"),
            ("out of memory, exit 0", {"log": f"00. check {me}        java.lang.OutOfMemoryError: Java heap space\n"}, "aborted"),
            ("a line for another command", {"log": line(other, "UNSAT")}, "aborted"),
            ("a line for a longer name", {"log": line(me + "1", "UNSAT")}, "aborted"),
            ("a line cut before the result", {"log": full[:-6]}, "aborted"),
            ("a line cut in the result", {"log": full[:-2]}, "aborted"),
            ("a line cut short, then another command's", {"log": f"00. check {me}\n" + line(other, "UNSAT", n=1)}, "aborted"),
            ("another word before the result", {"log": f"00. check {me}   0  error UNSAT\n"}, "aborted"),
            ("a file instead of a result", {"log": f"00. check {me}          {me}.cnf\n"}, "aborted"),
            ("the other result", {"log": line(me, "SAT")}, "aborted"),
            ("both results", {"log": line(me, "SAT") + full}, "aborted"),
            ("no entry in the receipt", {"drop": [me]}, "aborted"),
            ("a receipt of another shape", {"receipt": []}, "aborted"), ("no commands in it", {"receipt": {}}, "aborted"),
            ("exit 1", {"exit": 1}, "aborted"),
            ("exit 1, a compile error after solving", {"exit": 1, "log": full + "Type error in x\n at y\n"}, "aborted"),
            ("exit 1, a compile error", {"exit": 1, "log": "Type error in x\n at y\n"}, "uncompilable"),
            ("exit 0, a compile error", {"log": "Type error in x\n at y\n"}, "aborted")):
        say(stub, {"a": [odd]})
        r = new_runner(out, stub)
        expect("evidence", name, (r.run("a", "", check)[0]["r"], cached(r)), (want, [] if want == "aborted" else [want]))
    # in a batch, what has no result is solved again on its own
    say(stub, {"a": [{"log": full}]})
    r = new_runner(out, stub)
    res = r.run("a", "", check + [("run {}", ())])
    expect("evidence", "one of a batch", ([x["r"] for x in res], r.launched), (["UNSAT", "SAT"], 2))


def test_cache(out, stub, _):
    """A cached result without a sign of the rule that accepted it is no result."""
    cmds = [("run {}", ()), ("check { no none }", ())]  # the stub says SAT and UNSAT

    def again(path, body="", solver=None, lines=None):
        """(results, Alloy runs, what the log says of old results) in a new directory with this cache."""
        d = tempfile.mkdtemp(dir=out)
        with open(path) as f, open(os.path.join(d, "cache.jsonl"), "w") as g:
            g.write(f.read() if lines is None else "".join(lines))
        log = []
        r = referee.Runner(stub, "test", d, 1.0, "", 3, log.append, solver)
        return [x["r"] for x in r.run("a", body, cmds)], r.launched, any("not used" in x for x in log), r

    # written by the referee of 2.x before the progress line was asked for, with a stand-in for Alloy: with
    # the solver CNF, which solves nothing, and with the usual one; the last entry is a timeout
    old = os.path.join(HERE, "caches", "before-evidence.jsonl")
    with open(old) as f:
        said = [json.loads(x)["r"] for x in f.readlines()[1:]]
    expect("cache", "the old file", said, ["UNSAT", "UNSAT", "SAT", "UNSAT", "timeout"])
    for solver in ("CNF", None):
        *got, r = again(old, solver=solver)
        expect("cache", f"old, solver {solver}", got, [["SAT", "UNSAT"], 1, True])
        keys = [r.key("", c, e) for c, e in cmds]
        with open(old) as f:
            held = f.read()
        expect("cache", f"old, solver {solver}: it does hold these commands", [k in held for k in keys], [True, True])
    res = r.run("slow", "", [("run { some univ }", ())])[0]["r"]
    expect("cache", "an old timeout", (res, r.launched), ("SAT", 2))
    # a new one is read back, and only with its rule
    r = new_runner(out, stub)
    r.run("a", "", cmds)
    say(stub, {"b": [{"exit": 1, "log": "Type error in x\n at y\n"}]})
    r.run("b", "", [("run { bad }", ())])
    say(stub, {})
    with open(r.cache_path) as f:
        head, *entries = f.readlines()
    expect("cache", "a new one", again(r.cache_path)[:3], (["SAT", "UNSAT"], 0, False))
    for what, change in (("no rule", lambda e: e.pop("rule")), ("an older rule", lambda e: e.update(rule=referee.RULE - 1)),
                         ("a result that is never cached", lambda e: e.update(r="killed"))):
        for n in range(3):
            e = json.loads(entries[n])
            change(e)
            lines = [head] + entries[:n] + [json.dumps(e) + "\n"] + entries[n + 1:]
            *got, r = again(r.cache_path, lines=lines)
            r.run("b", "", [("run { bad }", ())])
            expect("cache", f"{what}, {json.loads(entries[n])['r']}", (got[0], r.launched, got[2]), (["SAT", "UNSAT"], 1, True))


def test_no_result(out, stub, _):
    """Without alloy-capped: what the runner makes of each way to end."""
    solve, check = [("run {}", ())], "check { no none }"
    for what, want, runs, counts in (
            (["kill"], "SAT", 2, {"killed": 1, "rerun_to_an_end": 1}), (["kill"] * 9, "killed", 3, {"killed": 3}),
            (["exit137"] * 9, "killed", 3, {"killed": 3}), (["crash"], "aborted", 1, {"aborted": 1}),
            ([30], "timeout", 1, {"timeout": 1}), ([], "SAT", 1, {})):
        say(stub, {"a": list(what)})
        r = new_runner(out, stub, 1.0 if want == "timeout" else 20.0)
        res = r.run("a", "", solve)[0]
        name = f"{what[:1]} x {len(what)}"
        expect("no-result", name, (res["r"], r.launched, {k: n for k, n in r.counts.items() if n}), (want, runs, counts))
        expect("no-result", f"{name}, signal named", "killed by SIGKILL" in res["msg"], want == "killed")
        expect("no-result", f"{name}, unfinished", [u["result"] for u in r.unfinished.values()], [] if want == "SAT" else [want])
        expect("no-result", f"{name}, cache", cached(r), [want] if want in ("SAT", "timeout") else [])
    # a batch is split, and each of its commands comes to its end
    say(stub, {"a": ["kill"]})
    r = new_runner(out, stub)
    expect("no-result", "a killed batch", ([x["r"] for x in r.run("a", "", solve + [(check, ())])], r.counts["rerun_to_an_end"],
                                           r.unfinished), (["SAT", "UNSAT"], 2, {}))
    # a timeout in a stalled slice is no fact about the solve
    real, total = referee.cgroup_number, iter([0, 900_000, 0, 0])
    try:
        referee.cgroup_number = lambda cgroup, file, field: next(total) if file == "memory.pressure" else 0
        for stalled in (True, False):
            say(stub, {"a": [30]})
            r = new_runner(out, stub, 1.0)
            r.turn = lambda state, r=r: setattr(r, "slice", "x") or "running"
            res = r.run("a", "", solve)[0]
            expect("no-result", f"timeout, stalled: {stalled}", (res["r"], "stalled on memory" in res["msg"], cached(r)),
                   ("timeout", stalled, [] if stalled else ["timeout"]))
    finally:
        referee.cgroup_number = real
    again = referee.Runner(stub, "test", os.path.dirname(r.cache_path), 1.0, "", 3, lambda msg: None)
    res = again.run("a", "", solve)[0]
    expect("no-result", "a cached timeout is no result either", (res["r"], "raise --timeout" in res["msg"], again.launched, again.counts["timeout"],
                                                                 len(again.unfinished)), ("timeout", True, 0, 1, 1))
    r.slice = None
    # an unexpected error is no finding
    real, err = referee.find_alloy, io.StringIO()
    try:
        referee.find_alloy = lambda arg: 1 // 0
        with contextlib.redirect_stderr(err):
            code = referee.main([os.path.join(out, "x.als"), "--out", os.path.join(out, "x")])
    finally:
        referee.find_alloy = real
    expect("no-result", "an unexpected error", (code, "ZeroDivisionError" in err.getvalue()), (2, True))
    # stopping does not run killed solves again
    say(stub, {"a": [30]})
    r, seen = new_runner(out, stub), []

    def solve_it():
        try:
            seen.append(r.run("a", "", solve))
        except referee.ToolError as e:
            seen.append(str(e))

    t = threading.Thread(target=solve_it)
    t.start()
    until(lambda: r.procs)
    r.kill_all()
    t.join(10)
    expect("no-result", "stopped", (seen, r.launched, cached(r)), (["stopped"], 1, []))


@contextlib.contextmanager
def environ(**env):
    before = dict(os.environ)
    os.environ.update(env)
    try:
        yield
    finally:
        os.environ.clear()
        os.environ.update(before)


def test_shared(out, stub, slice_):
    """The runner behind the real alloy-capped."""
    solve, log = [("run {}", ())], os.path.join(out, "log")
    capped("--limits", ALLOY_SLICE=slice_, ALLOY_MEM_MAX="128M", ALLOY_RUNS_MAX="1")
    with environ(ALLOY_SLICE=slice_, ALLOY_BIN=stub, LOG=log):
        # out of memory: the kernel's kill is named, counted and not cached
        say(stub, {"a": ["hog"] * 9})
        r = new_runner(out, CAPPED)
        res = r.run("a", "", solve)[0]
        expect("shared", "out of memory", (res["r"], "killed by SIGKILL; out-of-memory kills" in res["msg"], cached(r)),
               ("killed", True, []))
        expect("shared", "kills of the slice", r.slice_kills() >= 3, True)
        expect("shared", "but not those before the run", new_runner(out, CAPPED).slice_kills(), 0)
        # the wait for a turn is not part of the time limit
        say(stub, {})
        holder = start(stub, "work", "holder", "5", ALLOY_SLICE=slice_, LOG=log)
        until(lambda: started(log))
        r, began = new_runner(out, CAPPED, 2.0), time.time()
        res = r.run("a", "", solve)[0]
        expect("shared", "waiting is not solving", (res["r"], time.time() - began > 3), ("SAT", True))
        finish(holder)
        # but the limit does hold once the turn has come
        say(stub, {"a": [30]})
        began = time.time()
        expect("shared", "timeout", (r.run("a", "x", solve)[0]["r"], time.time() - began < 10), ("timeout", True))
        # no turn
        holder = start(stub, "work", "holder", "50", ALLOY_SLICE=slice_, LOG=log)
        until(lambda: started(log).count("holder") == 2)
        with environ(ALLOY_CAPPED_WAIT="1"):
            r = new_runner(out, CAPPED)
            res = r.run("a", "", solve + [("run { some univ }", ())])
        expect("shared", "no turn", ([x["r"] for x in res], "no turn in" in res[0]["msg"], r.launched, cached(r)),
               (["not-started"] * 2, True, 1, []))
        os.killpg(holder.pid, signal.SIGKILL)
        finish(holder)
        # a setting that is ignored shows in the referee's log
        lines = []
        with environ(ALLOY_MEM_MAX="1G"):
            new_runner(out, CAPPED, log=lines.append)
        expect("shared", "the referee passes the warning on", any("ALLOY_MEM_MAX=1G is ignored" in x for x in lines), True)


def test_report(out, stub, _):
    """The whole referee: exit status, report.json, report.md and the last lines."""
    jar = reader.find_jar()
    with reader.Reader() as r:
        version = r.read(script(os.path.join(out, "m.als"), MODEL))["alloy"]["bundle_version"]
    d = os.path.join(out, "run")

    def go():
        p = subprocess.run([sys.executable, os.path.join(ROOT, "referee.py"), os.path.join(out, "m.als"), "--out", d, "--alloy", stub,
                            "--quiet", "--skip-core"], capture_output=True, text=True,
                           env={**os.environ, "ALLOY_JAR": jar, "STUB_VERSION": version})
        with open(os.path.join(d, "report.json")) as f, open(os.path.join(d, "report.md")) as g:
            return p.returncode, json.load(f), g.read(), p.stderr

    # F#1 is critical through check T; check U on the same mutant is killed every time
    say(stub, {"del-F_1.als": ["kill"], **{f"del-F_1.part{n}": ["kill"] for n in (2, 3, 4)}, "del-F_2": ["kill"]})
    code, rep, md, err = go()
    n = rep["no_result"]
    expect("report", "a killed solve", (code, n["killed"], n["rerun_to_an_end"], [u["result"] for u in n["unfinished"]]),
           (3, 7, 3, ["killed"]))
    expect("report", "though nothing else is open", (rep["clauses"][0]["status"], rep["inconclusive"]), ("critical", []))
    expect("report", "where it is said", ("7 killed, 3 rerun to an end. Still without a result: 1." in md,
                                          "killed by SIGKILL" in md, "7 killed" in err), (True, True, True))
    say(stub, {})
    code, rep, md, err = go()
    expect("report", "the next run solves what was killed", (code == 3, rep["no_result"]["unfinished"], "without a result" in md + err),
           (False, [], False))
    # a file that cannot be written (a size limit stands in for a full disk) is no finding
    def small():
        resource.setrlimit(resource.RLIMIT_FSIZE, (2000, 2000))

    p = subprocess.run([sys.executable, os.path.join(ROOT, "referee.py"), os.path.join(out, "m.als"), "--out", d + "3", "--alloy", stub,
                        "--quiet"], capture_output=True, text=True, preexec_fn=small,
                       env={**os.environ, "ALLOY_JAR": jar, "STUB_VERSION": version})
    expect("report", "disk full", (p.returncode, "the run is not complete" in p.stderr, "Traceback" in p.stderr, p.stdout), (3, True, False, ""))
    with open(os.path.join(d, "cache.jsonl"), "w"):
        pass  # as a full disk leaves it
    expect("report", "goes on with an empty cache", go()[0] in (0, 1), True)
    # ended from outside, it takes its solve along
    say(stub, {"base": [50]})
    log = os.path.join(out, "log")
    p = subprocess.Popen([sys.executable, os.path.join(ROOT, "referee.py"), os.path.join(out, "m.als"), "--out", d + "2",
                          "--alloy", stub, "--quiet"], stderr=subprocess.DEVNULL,
                         env={**os.environ, "ALLOY_JAR": jar, "STUB_VERSION": version, "LOG": log})
    until(lambda: log_lines(log))
    solve = log_lines(log)[0][1]
    p.terminate()
    expect("report", "terminated", (p.wait(20), until(lambda: not os.path.exists(f"/proc/{solve}"), 3)), (2, True))


# ---------------------------------------------------------------- the reader


def test_reader(out, stub, _):
    model, slice_ = script(os.path.join(out, "m.als"), MODEL), SLICE + "r"
    with reader.Reader(idle=1) as r:
        doc = r.read(model)
        pid = r.proc.pid
        with open(f"/proc/{pid}/cgroup") as f:
            where = f.read()
        if "scope" in where and SLICE in where:
            expect("reader", "its own slice, not inside that of the solves",
                   (f"/{slice_}_readers.slice/" in where, f"/{slice_}.slice/" in where), (True, False))
        expect("reader", "ends when idle", until(lambda: r.proc is None, 4) and not os.path.exists(f"/proc/{pid}"), True)
        expect("reader", "and starts again", r.read(model) == doc, True)
        os.kill(r.proc.pid, signal.SIGKILL)
        expect("reader", "a killed reader is replaced", r.read(model) == doc, True)
        end = time.time() + 2.5
        pid = r.proc.pid
        while time.time() < end:
            r.read(model)
            time.sleep(0.2)
        expect("reader", "a busy one stays", r.proc.pid, pid)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--only")
    ap.add_argument("--out", help="parent of the scratch directory")
    args = ap.parse_args()
    base = os.path.abspath(args.out or os.environ.get("TMPDIR") or os.path.join(HERE, "out"))
    os.makedirs(base, exist_ok=True)
    os.environ["ALLOY_SLICE"] = SLICE + "r"
    try:
        jar = reader.find_jar()
    except reader.ReaderError:
        jar = None
    with tempfile.TemporaryDirectory(dir=base) as out:
        stub = script(os.path.join(out, "probe", "alloy"), STUB)
        systemd = capped("version", ALLOY_BIN=stub, ALLOY_SLICE=SLICE + "p", ALLOY_MEM_MAX="128M", ALLOY_CAPPED_STRICT="1")[0] == 0
        used = [SLICE + "p", SLICE + "r", SLICE + "r_readers"]
        try:
            for name, test, possible in (
                    ("limits", test_limits, systemd), ("turns", test_turns, systemd), ("pressure", test_pressure, systemd),
                    ("evidence", test_evidence, True), ("cache", test_cache, True), ("no-result", test_no_result, True), ("shared", test_shared, systemd), ("report", test_report, jar),
                    ("reader", test_reader, jar)):
                if args.only and args.only != name:
                    continue
                if not possible:
                    print(f"{name}: skipped (no {'Alloy JAR' if systemd else 'systemd user slice'} here)", flush=True)
                    continue
                d, before = os.path.join(out, name), len(failures)
                slice_ = SLICE + name.replace("-", "")
                used += [slice_, slice_ + "_readers"]
                test(d, script(os.path.join(d, "stub", "alloy"), STUB), slice_)
                print(f"{name}: {'FAIL' if len(failures) > before else 'ok'}", flush=True)
        finally:
            for p in callers:  # a failed test may leave some that wait
                if p.poll() is None:
                    os.killpg(p.pid, signal.SIGKILL)
            for s in used if shutil.which("systemctl") else ():
                for verb in ("stop", "revert"):
                    subprocess.run(["systemctl", "--user", verb, s + ".slice"], capture_output=True)
                shutil.rmtree(os.path.join(RUN, s + ".slice"), ignore_errors=True)
    for f in failures:
        print("FAIL " + f)
    print(f"{len(failures)} failure(s)")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
