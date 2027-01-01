#!/usr/bin/env python3
"""alloy-referee: measure whether an Alloy 6 model's `check` commands test anything.

The referee reads one .als file through Alloy's own parser (reader.py, tree.py), generates every
mutant itself, checks that Alloy reads each as it was meant (treecheck.py) and runs the Alloy CLI
on them.  It trusts nothing the model's author supplies besides the model text.  See README.md.

Exit codes: 0 clean, 1 findings, 2 tool or parse error, 3 something inconclusive.
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import contextlib
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import threading
import time
import traceback

import reader
import tree
import treecheck

VERSION = "4"  # of the report, and of the caches and --allow files that this version accepts
RULE = 2  # by which a result is accepted (verdicts()); in every cache entry. Raise it when the rule gets stricter
TRUE, FALSE = "(no none)", "(some none)"
SUF = "__frz"  # suffix of frozen (assert-side) copies of predicates and functions
# What a solve that gave no result is called: it ran out of time, a signal or the memory watchdog ended it, it
# got no turn in alloy-capped and never started, or it ended by itself without a result.
INCONCLUSIVE = ("timeout", "killed", "not-started", "aborted")
CACHED = ("SAT", "UNSAT", "uncompilable", "timeout")
RERUNS = 2  # of a solve that a signal from outside ended, each on its own and with a turn of its own
STALLED = 0.1  # of its time: a timeout in a slice that stood still longer than this is not cached


class ToolError(Exception):
    pass


def pad(old, new):
    """Replacement text that keeps the line count of the span it replaces."""
    return new + "\n" * old.count("\n")


class Mutant(str):
    """The model with edits: the text, and for the tree check what was edited, as (unit, new text).
    A unit is ("clause", id), ("top", paragraph, index), ("inside", paragraph) or ("erase", paragraph)."""

    units = ()


# --------------------------------------------------------------------------- inventory


class Inventory:
    """What reading a model yields, as plain data: strings, numbers, lists and sets of names, and
    character offsets into `text`.  The runner, every measurement and the report read only this.

    text            the model
    prefix, opened  directory of the module name; open path -> text of every locally opened module
    clauses         id, para, pkind, name, a, b (offsets), lines, context, text, canon, refs, kind, role, wrapper
    bodies          blocks with clauses: para, pkind, name, line, inside (offsets between the braces),
                    erase (offsets the no-facts run removes, None for a predicate), tops; each top is a
                    formula of the block: idx, a, b, leaves (clause ids), statements
    cmds            index, id, kind, name, label, scope, expect, line, temporal, direct and reach (names),
                    plain (the command).  A check also has shared, frozen and extra, formula,
                    frozen_formula and formula_extra, side_text, canons and conjuncts
    mech, unclear, with_clauses   predicate names: the facts reach it; the facts may use it other than
                    positively; it has clauses
    """

    FIELDS = ("text", "prefix", "opened", "clauses", "bodies", "cmds", "mech", "unclear", "with_clauses",
              "has_transition", "has_facts")

    def __init__(self, **fields):
        for k in self.FIELDS:
            setattr(self, k, fields.pop(k))
        assert not fields, sorted(fields)
        self.tree = None  # the tree.Reading it came from
        self.by_id = {cl["id"]: cl for cl in self.clauses}

    def leaves(self, top):
        return [self.by_id[i] for i in top["leaves"]]

    def mutate(self, repl):
        """The model with these replacements: [(start, end, new text, unit or None)]."""
        out, pos = [], 0
        for a, b, new, _ in sorted(repl, key=lambda r: (r[0], -r[1])):
            if a < pos:
                continue  # nested inside an earlier replacement
            out.append(self.text[pos:a])
            out.append(pad(self.text[a:b], new))
            pos = b
        out.append(self.text[pos:])
        m = Mutant("".join(out))
        m.units = [(unit, new) for _, _, new, unit in repl if unit]
        return m

    def no_facts_repl(self):
        return [(*bd["erase"], "", ("erase", bd["para"])) for bd in self.bodies if bd["erase"]]

    def with_clause(self, cl, new):
        return self.mutate([(cl["a"], cl["b"], new, ("clause", cl["id"]))])


# --------------------------------------------------------------------------- environment

CAPPED = os.path.join(os.path.dirname(os.path.abspath(__file__)), "alloy-capped")


def find_alloy(arg):
    """(path, where it came from) of the Alloy CLI, or (None, '')."""
    if arg:
        return arg, "--alloy"
    if os.environ.get("ALLOY"):
        return os.environ["ALLOY"], "$ALLOY"
    if os.access(CAPPED, os.X_OK):
        return CAPPED, "next to referee.py"
    found = shutil.which("alloy")
    return (found, "PATH") if found else (None, "")


def group_rss(pid):
    """Resident bytes of every process in the session that pid leads: a launcher may be a script
    that waits for the JVM.  0 without /proc."""
    total = 0
    try:
        pids = [d for d in os.listdir("/proc") if d.isdigit()]
    except OSError:
        return 0
    for d in pids:
        try:
            with open(f"/proc/{d}/stat") as f:
                v = f.read().rpartition(")")[2].split()  # from field 3 on: state ppid pgrp session ...
            if int(v[3]) == pid:
                total += int(v[21]) * os.sysconf("SC_PAGE_SIZE")
        except (OSError, ValueError, IndexError):
            pass  # the process ended meanwhile
    return total


def ram_mount(path):
    """'MOUNT (TYPE)' if path is on a RAM-backed filesystem, else None (also without /proc/mounts)."""
    path, best, kind = os.path.realpath(path), "", ""
    try:
        with open("/proc/mounts") as f:
            mounts = [line.split()[1:3] for line in f]
    except OSError:
        return None
    for mnt, fs in mounts:
        mnt = re.sub(r"\\([0-7]{3})", lambda m: chr(int(m.group(1), 8)), mnt)
        if (path == mnt or path.startswith(mnt.rstrip("/") + "/")) and len(mnt) >= len(best):
            best, kind = mnt, fs  # the longest mount point; of equal ones the last mounted
    return f"{best} ({kind})" if kind in ("tmpfs", "ramfs") else None


def cgroup_number(cgroup, file, field):
    """A number in a file of a cgroup, such as oom_kill in memory.events; None if it cannot be read."""
    try:
        with open(f"/sys/fs/cgroup{cgroup}/{file}") as f:
            return int(re.search(rf"^{field}\b.*?(\d+)$", f.read(), re.M).group(1))
    except (OSError, AttributeError):
        return None


def verdicts(receipt, log):
    """{command: SAT or UNSAT} of the commands that Alloy solved to the end: its receipt lists the command and
    its progress log has the line that it prints after solving, with the same result.  The receipt alone is no
    evidence: it also lists, without a solution and so like an UNSAT one, a command that was not solved."""
    lines = PROGRESS_RE.findall(log)
    listed = {k: "SAT" if v.get("solution") else "UNSAT" for k, v in receipt["commands"].items()}
    return {k: v for k, v in listed.items() if {r for name, r in lines if name == k} == {v}}


def ended_by(returncode):
    """Name of the signal that ended a process, as subprocess or a shell reports it; None if it exited."""
    n = -returncode if returncode < 0 else returncode - 128
    try:
        return signal.Signals(n).name if returncode else None
    except ValueError:
        return None


# --------------------------------------------------------------------------- runner

COMPILE_RE = re.compile(r"((?:Syntax|Type) error[^\n]*\n\s*[^\n]*)")
# `01. check NAME    0    1/1    SAT`, all on one line and with no other word in it
PROGRESS_RE = re.compile(r"^[ \t]*\d+\.[ \t]+(?:run|check)[ \t]+(\S+)[ \t][^A-Za-z\n]*(SAT|UNSAT)[ \t]*$", re.M)


class Runner:
    """Runs Alloy on generated files; caches one result per (model text, opened files, command).

    Results are SAT, UNSAT, uncompilable or one of INCONCLUSIVE.  Only what a process that exited
    normally says twice, in its receipt and its progress log, counts as a result; anything else is inconclusive.  A solve that a
    signal from outside ended (out of memory in the shared slice) is run again.  `unfinished` has the
    solves that gave no result in the end, `counts` every time that happened.

    Memory: JAVA_TOOL_OPTIONS=-Xmx is set for launchers that honour it, and a run whose
    processes together pass heap + 1 GB resident is killed, and not run again.  Some launchers discard the
    variable, so the watchdog is the limit that always holds (where /proc exists).
    """

    def __init__(self, alloy, origin, outdir, timeout, prefix, heap_gb, log, solver=None, opened_sha=""):
        self.alloy, self.timeout, self.log, self.solver = alloy, timeout, log, solver
        self.dir = os.path.join(outdir, "mutants", prefix) if prefix else os.path.join(outdir, "mutants")
        os.makedirs(self.dir, exist_ok=True)
        self.nice = shutil.which("nice")
        self.env = dict(os.environ)
        self.env["JAVA_TOOL_OPTIONS"] = (self.env.get("JAVA_TOOL_OPTIONS", "") + f" -Xmx{int(heap_gb * 1024)}m").strip()
        self.cache_path = os.path.join(outdir, "cache.jsonl")
        self.cache, self.lock, self.procs = {}, threading.Lock(), set()
        self.launched, self.stopping = 0, False
        self.account = threading.Lock()  # of the next two
        self.unfinished = {}  # key -> {"solve", "result", "msg"}
        self.counts = dict.fromkeys(INCONCLUSIVE + ("rerun_to_an_end",), 0)
        self.slice, self.kills_before = None, 0  # cgroup of the shared slice, as alloy-capped tells it
        self.check = None  # called with each generated file before Alloy solves it
        head, unproven = json.dumps({"cache": VERSION}) + "\n", 0
        if not os.path.exists(self.cache_path) or os.path.getsize(self.cache_path) < len(head):  # cut short: disk full
            with open(self.cache_path, "w") as f:
                f.write(head)
        else:
            with open(self.cache_path) as f:
                if f.readline() != head:
                    raise ToolError(f"{self.cache_path} was written by another version of this tool, which generated other "
                                    f"files for the same model (this is version {VERSION}); delete it or use another --out")
                for line in f:
                    try:
                        e = json.loads(line)
                        if e.get("rule") == RULE and e["r"] in CACHED:
                            self.cache[e["k"]] = e
                        else:
                            unproven += 1
                    except (ValueError, KeyError, AttributeError):
                        pass  # a line cut short by an interrupted run
        if unproven:
            log(f"{unproven} results in {self.cache_path} are from before this version asked for the solver's progress line; "
                "they are not used, and what is needed of them is solved again")
        self.rss_limit = int((heap_gb + 1) * 2 ** 30)
        state = os.path.join(self.dir, "version.state")
        try:
            out = subprocess.run([alloy, "version"], capture_output=True, text=True, timeout=600,
                                 env={**self.env, "ALLOY_CAPPED_STATE": state})
        except (OSError, subprocess.SubprocessError) as e:
            raise ToolError(f"cannot run Alloy at {alloy!r}: {e}")
        if not out.stdout.strip():
            raise ToolError(f"cannot run Alloy at {alloy!r}: no version printed, exit {out.returncode}; "
                            + out.stderr.strip()[-300:])
        self.turn(state)
        with contextlib.suppress(OSError):
            os.remove(state)
        self.version = out.stdout.strip().splitlines()[0]
        self.salt = "\0".join([self.version] + [x for x in (opened_sha, solver and f"solver {solver}") if x])
        if os.path.basename(os.path.realpath(alloy)) != "alloy-capped":
            cap = "not run through alloy-capped, so no cgroup cap is set here"
        elif "cap is not in force" in out.stderr:
            cap = "WARNING: the cgroup memory cap is not in force (no systemd user slice)"
        else:
            cap = "cgroup cap in force"
        log(f"Alloy: {alloy} ({origin}); {cap}")
        for line in out.stderr.splitlines():
            if line.startswith("alloy-capped: warning:") and "cap is not in force" not in line:
                log(line)
        xmx = "Picked up JAVA_TOOL_OPTIONS" in out.stderr + out.stdout
        watch = os.path.exists(f"/proc/{os.getpid()}/stat")
        log(("JVM heap limited to %gg through JAVA_TOOL_OPTIONS" % heap_gb if xmx else
             "this Alloy launcher discards JAVA_TOOL_OPTIONS, so -Xmx is not applied")
            + ("; an Alloy run above %g GB resident is killed and counted as inconclusive" % (heap_gb + 1)
               if watch else "; no /proc here, so resident memory is not watched"))
        if not xmx and not watch:
            log("WARNING: no memory limit is in force")

    def key(self, body, cmd, extra):
        return hashlib.sha256("\0".join([self.salt, body, "\n".join(extra), cmd]).encode()).hexdigest()[:40]

    def run(self, tag, body, cmds):
        """cmds: [(command text, extra paragraphs)] -> [{'r': result, 'msg': detail}]"""
        keys = [self.key(body, c, e) for c, e in cmds]
        res, pend, kills = [None] * len(cmds), [], dict.fromkeys(range(len(cmds)), 0)
        for i, k in enumerate(keys):
            hit = self.cache.get(k)
            if hit and (hit["r"] != "timeout" or hit["t"] >= self.timeout):
                res[i] = {"r": hit["r"], "msg": hit.get("msg", "")}
                if hit["r"] == "timeout" and k not in self.unfinished:
                    self.count(k, tag, cmds[i][0], res[i])
            else:
                pend.append(i)
        tag = re.sub(r"[^A-Za-z0-9_.-]", "_", tag)
        queue, part = ([pend] if pend else []), 0
        while queue:
            batch = queue.pop(0)
            extras = list(dict.fromkeys(ch for i in batch for ch in cmds[i][1]))
            text = body + "\n\n" + "\n\n".join(extras) + "\n\n" + "".join(
                f"referee_cmd_{i}: {cmds[i][0]}\n" for i in batch)
            path = os.path.join(self.dir, tag + (f".part{part}" if part else "") + ".als")
            part += 1
            with open(path, "w") as f:
                f.write(text)
            if self.check:
                self.check(path, getattr(body, "units", ()), extras, [(f"referee_cmd_{i}", cmds[i][0]) for i in batch])
            status, got, msg, transient = self._exec(path)
            if status == "killed" and transient and len(batch) == 1 and kills[batch[0]] < RERUNS:
                kills[batch[0]] += 1
                self.count(keys[batch[0]], tag, cmds[batch[0]][0], {"r": status, "msg": msg})
                queue.append(batch)
                continue
            if status == "ok":
                done = [(i, {"r": got[f"referee_cmd_{i}"], "msg": ""}) for i in batch if f"referee_cmd_{i}" in got]
                missing = [i for i in batch if f"referee_cmd_{i}" not in got]
                if len(batch) > 1:
                    queue += [[i] for i in missing]
                else:
                    done += [(i, {"r": "aborted", "msg": "Alloy exited normally, but its receipt and progress log do not "
                                                         "both give a result"}) for i in missing]
            elif status == "uncompilable":
                done = [(i, {"r": "uncompilable", "msg": msg}) for i in batch]
            elif len(batch) > 1 and status != "not-started":
                for i in batch if status == "killed" else ():
                    self.count(keys[i], tag, cmds[i][0], {"r": status, "msg": msg})
                queue += [[i] for i in batch]  # one slow or crashing command: retry each on its own
                continue
            else:
                done = [(i, {"r": status, "msg": msg}) for i in batch]
            with self.lock:
                with open(self.cache_path, "a") as f:
                    for i, r in done:
                        res[i] = r
                        self.count(keys[i], tag, cmds[i][0], r)
                        if r["r"] in INCONCLUSIVE and (r["r"] != "timeout" or transient):
                            continue  # never cached: a rerun tries again
                        e = {"k": keys[i], "r": r["r"], "t": self.timeout, "rule": RULE}
                        if r["msg"]:
                            e["msg"] = r["msg"]
                        self.cache[keys[i]] = e
                        f.write(json.dumps(e, sort_keys=True) + "\n")
        return res

    def count(self, key, tag, cmd, r):
        """Keep account of the solves that gave no result; one that gives a result later is struck off."""
        with self.account:
            if r["r"] in INCONCLUSIVE:
                self.counts[r["r"]] += 1
                self.unfinished[key] = {"solve": f"{tag}: {cmd}", "result": r["r"], "msg": r["msg"]}
            elif self.unfinished.pop(key, None):
                self.counts["rerun_to_an_end"] += 1

    def slice_kills(self):
        """Processes that the kernel killed for lack of memory in the shared slice since this run began."""
        now = cgroup_number(self.slice, "memory.events", "oom_kill") if self.slice else None
        return max(0, (now or 0) - self.kills_before)

    def turn(self, state):
        """What alloy-capped says in its state file: "waiting", "running" or, without it, ""."""
        try:
            with open(state) as f:
                word, _, cgroup = f.read().strip().partition(" ")
        except OSError:
            return ""
        with self.lock:
            if cgroup and not self.slice:
                self.slice = cgroup
                self.kills_before = cgroup_number(cgroup, "memory.events", "oom_kill") or 0
        return word

    def _exec(self, path):
        """(status, {command: result}, message, transient): transient if it says nothing about the solve itself,
        because a signal from outside or a stalled slice was the reason."""
        out, logp, state = path[:-4] + ".out", path[:-4] + ".log", path[:-4] + ".state"
        receipt = os.path.join(out, "receipt.json")
        shutil.rmtree(out, ignore_errors=True)
        argv = ([self.nice, "-n", "10"] if self.nice else []) + [self.alloy, "exec", "-f", "-t", "none"]
        argv += (["-s", self.solver] if self.solver else []) + ["-c", "referee_cmd_*", "-o", out, path]
        t0 = last = time.time()
        word, waited, stall0 = "", 0, None
        with self.lock:
            if self.stopping:
                raise ToolError("stopped")
            with contextlib.suppress(OSError):
                os.remove(state)
            with open(logp, "w") as lf:
                proc = subprocess.Popen(argv, stdout=lf, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL,
                                        start_new_session=True, env={**self.env, "ALLOY_CAPPED_STATE": state})
            self.procs.add(proc)
            self.launched += 1
        stamp, timed_out, too_big, said, stall = None, False, False, False, 0
        try:
            while proc.poll() is None:
                time.sleep(0.2)
                if word != "running":
                    word, before = self.turn(state) or word, word
                    if word:  # the time limit starts with the turn, not with the wait for it
                        waited = time.time() - t0
                        last = time.time()
                    if word == "waiting" == before and waited > 5 and not said:
                        said = True
                        self.log(f"alloy {os.path.basename(path)}: waiting for a turn in the shared slice")
                    if word == "running" and self.slice:
                        stall0 = cgroup_number(self.slice, "memory.pressure", "full")
                try:
                    st = os.stat(receipt)
                    now = (st.st_mtime_ns, st.st_size)
                except OSError:
                    now = None
                if now != stamp:  # the receipt grows as commands finish: each command gets a full budget
                    stamp, last = now, time.time()
                if time.time() - last > self.timeout and not timed_out:
                    timed_out = True
                    if stall0 is not None:  # microseconds in which every task of the slice waited for memory
                        stall1 = cgroup_number(self.slice, "memory.pressure", "full") or stall0
                        stall = (stall1 - stall0) / 1e6 / (time.time() - t0 - waited)
                    self._kill(proc)
                if not timed_out and group_rss(proc.pid) > self.rss_limit:
                    too_big = True
                    self._kill(proc)
            proc.wait()
        finally:
            if proc.poll() is None:  # interrupted
                self._kill(proc)
            with self.lock:
                self.procs.discard(proc)
        if self.stopping:
            raise ToolError("stopped")
        word = self.turn(state) or word
        by = ended_by(proc.returncode)
        got, status, msg, transient = {}, "aborted", "", False
        with open(logp) as f:
            err = f.read()
        if too_big:
            status, msg = "killed", f"tool error: killed by SIGKILL: resident memory above {self.rss_limit / 2 ** 30:g} GB"
        elif timed_out:
            status, msg = "timeout", f"no result within {self.timeout:g}s"
            if stall > STALLED:
                transient = True
                msg += f"; the shared slice was stalled on memory for {stall:.0%} of it"
            else:
                msg += "; cached: raise --timeout to try again"
        elif word == "waiting":
            lines = [x for x in err.splitlines() if x.startswith("alloy-capped: error:")][-1:]
            status, msg = "not-started", " ".join(lines) or f"alloy-capped ended while it waited, exit {proc.returncode}"
        elif by:
            status, msg, transient = "killed", f"tool error: killed by {by}", True
            if kills := self.slice_kills():
                msg += f"; out-of-memory kills in the shared slice since this run began: {kills}"
        elif proc.returncode == 0:
            try:
                with open(receipt) as f:
                    got = verdicts(json.load(f), err)
                status = "ok"
            except (OSError, ValueError, KeyError, AttributeError, TypeError) as e:
                msg = f"unreadable receipt: {e}"
        else:
            m = COMPILE_RE.search(err)
            if m and not PROGRESS_RE.search(err):  # Alloy reads the whole file before it solves anything
                status = "uncompilable"
                msg = " ".join(m.group(1).replace(os.path.dirname(path) + os.sep, "").split())
            else:
                tail = [x for x in err.strip().splitlines() if "JAVA_TOOL_OPTIONS" not in x][-1:]
                msg = f"alloy exited {proc.returncode}: " + " ".join(tail)[:200]
        shutil.rmtree(out, ignore_errors=True)
        if status in ("ok", "uncompilable"):
            os.remove(logp)
        with contextlib.suppress(OSError):
            os.remove(state)
        self.log(f"alloy {os.path.basename(path)}: {status} in {time.time() - t0 - waited:.1f}s"
                 + (f" after {waited:.0f}s of waiting for a turn" if waited > 5 else "")
                 + (f" ({msg})" if status in INCONCLUSIVE and msg else ""))
        return status, got, msg, transient

    def _kill(self, proc):
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            pass

    def kill_all(self):
        with self.lock:
            self.stopping = True
            procs = list(self.procs)
        for p in procs:
            self._kill(p)


# --------------------------------------------------------------------------- referee


class Referee:
    def __init__(self, m, args, runner, model_path, allow):
        """`m`: the Inventory of the model."""
        self.m, self.args, self.runner, self.model_path, self.allow = m, args, runner, model_path, allow
        self.pool = cf.ThreadPoolExecutor(max_workers=args.jobs)
        self.phases, self.inconclusive, self.stale = [], set(), []
        self.accepted = {}
        self.selfcheck = {"status": "skipped", "differences": []}
        self.vacuity = {}
        self.checks = [c for c in m.cmds if c["kind"] == "check"]
        self.selected = self.checks
        if args.only_assert:
            self.selected = [c for c in self.checks if args.only_assert in (c["name"], c["label"], c["id"])]
            if not self.selected:
                raise ToolError(f"--only-assert {args.only_assert}: no such check command")
        self.active, self.unsound = [], []
        self.unclear_paras = {bd["para"] for bd in m.bodies if bd["name"] in m.unclear}
        self.clause_filter = re.compile(args.only_clause) if args.only_clause else None
        for c in self.checks:
            for cj in c["conjuncts"]:
                cj.update(base="not-run", no_facts="not-run", core=None, flags=[])
        for cl in m.clauses:
            cl["status"] = cl["role"] if cl["role"] in ("unused", "run-only") else "pending"
            cl["kills"] = {}

    def vac_cmd(self, c):
        return f"run {{}} {c['scope']}".strip()

    def conjs(self, c):
        """The conjuncts analysed on their own; a single conjunct is the whole assert."""
        return c["conjuncts"] if len(c["conjuncts"]) > 1 and not self.args.skip_conjuncts else []

    # ---- phase 1: base

    def phase_base(self):
        m = self.m
        todo = [c for c in m.cmds if c["kind"] == "run"] + self.selected
        scopes = sorted({self.vac_cmd(c) for c in self.selected})
        res = self.runner.run("base", m.text, [(c["plain"], ()) for c in todo] + [(s, ()) for s in scopes])
        bad = [r for r in res if r["r"] == "uncompilable"]
        if bad:
            raise ToolError(f"the model does not compile: {bad[0]['msg']}")
        for c, r in zip(todo, res):
            c["base"] = r["r"]
            if r["r"] in INCONCLUSIVE:
                self.inconclusive.add(f"base {c['id']}: {r['msg']}")
        self.vacuity = {s: r["r"] for s, r in zip(scopes, res[len(todo):])}
        self.inconclusive |= {f"vacuity {s}" for s, r in self.vacuity.items() if r in INCONCLUSIVE}
        for c in m.cmds:
            c.setdefault("base", "not-run")
            c["issues"] = []
            if re.search(r"\bfor\s+0\b|\b0\s+[A-Za-z_]", c["scope"]):
                c["issues"].append("scope is 0 for some signature")
            r = c["base"]
            if c["expect"] is not None and r in ("SAT", "UNSAT") and (r == "SAT") != (c["expect"] == 1):
                c["issues"].append(f"expect {c['expect']} but result is {r}")
            elif c["kind"] == "run" and r == "UNSAT":
                c["issues"].append("run is UNSAT")
            elif c["kind"] == "check" and r == "SAT" and c["expect"] is None:
                c["issues"].append("check has a counterexample in the base model")
        self.active = [c for c in self.selected if c["base"] == "UNSAT"]
        for c in self.active:
            c["no_facts"], c["core"] = "pending", None
        self.phases.append("base")

    # ---- phase 2: no facts, self-check

    def phase_nofacts(self):
        m = self.m
        body = m.mutate(m.no_facts_repl())
        res = self.runner.run("no-facts", body, [(c["plain"], ()) for c in self.active])
        for c, r in zip(self.active, res):
            c["no_facts"] = r["r"]
            if r["r"] in INCONCLUSIVE:
                self.inconclusive.add(f"no-facts {c['id']}")
        self.phases.append("no-facts")

    def phase_selfcheck(self):
        """The frozen copy of an assert must say what the assert says: it holds in the unchanged model.
        (That each file is the one that was meant is the tree check, before each run.)"""
        if self.args.skip_selfcheck or not self.m.clauses:
            return
        todo = [c for c in self.active if c["shared"]]
        res = self.runner.run("selfcheck-frozen", self.m.text, [(c["frozen"], c["extra"]) for c in todo])
        diff = [f"{c['id']}: base UNSAT, frozen copy {r['r']}" + (f" ({r['msg']})" if r["msg"] else "")
                for c, r in zip(todo, res) if r["r"] not in ("UNSAT",) + INCONCLUSIVE]
        if any(r["r"] in INCONCLUSIVE for r in res):
            self.inconclusive.add("self-check")
        self.selfcheck = {"status": "failed" if diff else "ok", "differences": diff}
        self.phases.append("selfcheck")

    def require_trust(self):
        """Stop before the long phases when the clauses are not what the model says."""
        if self.selfcheck["status"] == "failed" or self.unsound:
            self.write()
            raise ToolError("self-check failed, results are not trustworthy: "
                            + "; ".join(self.selfcheck["differences"] + self.unsound))

    # ---- assert conjuncts

    def phase_conjuncts(self):
        """Each conjunct of each assert as its own check: in the model, and with no facts."""
        m, cjs = self.m, [cj for c in self.active for cj in self.conjs(c)]
        if not cjs:
            return
        cmds = [(cj["plain"], ()) for cj in cjs]
        base = self.runner.run("conjuncts", m.text, cmds)
        nof = self.runner.run("conjuncts-no-facts", m.mutate(m.no_facts_repl()), cmds)
        for cj, r, f in zip(cjs, base, nof):
            cj["base"], cj["no_facts"] = r["r"], f["r"]
            if r["r"] in INCONCLUSIVE or f["r"] in INCONCLUSIVE:
                self.inconclusive.add(f"conjunct {cj['id']}")
            if r["r"] in ("SAT", "uncompilable"):  # the assert holds, so each conjunct must
                self.unsound.append(f"conjunct {cj['id']} is {r['r']} in the base model {r['msg']}".strip())
        self.phases.append("conjuncts")

    def conjunct_core(self, item):
        """Core of one conjunct, reduced further from the core of its assert (which suffices for it)."""
        c, cj = item
        st = {"gone": list(c["_core"]["gone"]), "kept": {}, "steps": 0, "inconclusive": False,
              "cand": c["_core"]["cand"], "level": "paragraph"}
        cj["_core"] = st
        if not self.still_holds(cj, st, st["gone"]):
            self.core_paragraphs(cj)  # not expected: start again from the full model
        self.core_clauses(cj)

    def phase_conjunct_cores(self):
        todo = [(c, cj) for c in self.active if c.get("_core") and c["_core"]["level"] == "clause"
                for cj in self.conjs(c) if cj["base"] == "UNSAT"]
        list(self.pool.map(self.conjunct_core, todo))
        if todo:
            self.phases.append("conjunct-cores")

    # ---- dead clauses that a core keeps

    def redundancy(self, item):
        """A dead clause in a core is deletable alone but not together with clauses the core
        dropped.  Find a smallest such set of dropped clauses, each step checked by the solver."""
        c, cl = item
        m, st = self.m, c["_core"]
        units = []  # (clause ids, start, end, unit) of everything the core removed, at its granularity
        for bd in st["cand"]:
            for top in bd["tops"]:
                if ("para", bd["para"]) in st["gone"] or ("top", bd["para"], top["idx"]) in st["gone"]:
                    units.append((top["leaves"], top["a"], top["b"], ("top", bd["para"], top["idx"])))
                else:
                    units += [([x["id"]], x["a"], x["b"], ("clause", x["id"])) for x in m.leaves(top)
                              if ("leaf", bd["para"], top["idx"], x["id"]) in st["gone"]]
        cmd = (c["frozen"], c["extra"]) if c["shared"] else (c["plain"], ())

        def flips(us):
            body = m.mutate([(a, b, TRUE, u) for _, a, b, u in us] + [(cl["a"], cl["b"], TRUE, ("clause", cl["id"]))])
            tag = f"pair-{cl['id']}-{hashlib.sha256((c['id'] + body).encode()).hexdigest()[:10]}"
            r = self.runner.run(tag, body, [cmd])[0]["r"]
            if r in INCONCLUSIVE:
                self.inconclusive.add(f"redundancy of {cl['id']}")
            return r == "SAT"

        keep = list(units)

        def restore(us):
            rest = [u for u in keep if u not in us]
            if flips(rest):
                keep[:] = rest
                return True
            return False

        if flips(units):
            self.reduce(units, restore)
            cl.setdefault("redundant", {})[c["id"]] = [i for ids, _, _, _ in keep for i in ids]
        else:
            cl.setdefault("redundant", {})[c["id"]] = None  # kept for another reason (vacuity, timeout)

    def phase_redundancy(self):
        dead = {cl["id"]: cl for cl in self.m.clauses if cl["status"] == "dead"}
        todo = [(c, dead[x["id"]]) for c in self.active if c.get("core") and c["core"]["clauses"]
                for x in c["core"]["clauses"] if x["id"] in dead]
        list(self.pool.map(self.redundancy, todo))
        if todo:
            self.phases.append("redundancy")

    # ---- minimal sufficient core

    # What a core leaves out is a list of units, st["gone"]: ("para", P) a whole paragraph,
    # ("top", P, i) a top-level formula of P, ("leaf", P, i, id) one clause.

    def core_text(self, gone, false=(), facts=True):
        """The model with the units in `gone` made true, except those in `false`, made false;
        without any fact if not `facts`."""
        m, repl, gone = self.m, [], set(gone)

        def put(u, a, b, unit, true=TRUE):
            if u in gone:
                repl.append((a, b, FALSE if u in false else true, unit))
            return u in gone

        if not facts:
            repl += m.no_facts_repl()
        for bd in m.bodies:
            if not facts and bd["pkind"] != "pred":
                continue
            if put(("para", bd["para"]), *bd["inside"], ("inside", bd["para"]), ""):
                continue
            for top in bd["tops"]:
                unit = ("top", bd["para"], top["idx"])
                if not put(unit, top["a"], top["b"], unit):
                    for cl in m.leaves(top):
                        put(("leaf", bd["para"], top["idx"], cl["id"]), cl["a"], cl["b"], ("clause", cl["id"]))
        return m.mutate(repl)

    def core_run(self, c, st, body, vacuity):
        cmds = [(c["frozen"], c["extra"]) if c["shared"] else (c["plain"], ())]
        cmds += [(self.vac_cmd(c), ())] if vacuity else []
        tag = f"core-{c['id']}-{hashlib.sha256(body.encode()).hexdigest()[:10]}"
        res = self.runner.run(tag, body, cmds)
        st["steps"] += 1
        if any(r["r"] in INCONCLUSIVE + ("uncompilable",) for r in res):
            st["inconclusive"] = True
        return [r["r"] for r in res]

    def still_holds(self, c, st, gone):
        """With these units made true: does the assert hold, and has the model an instance?"""
        return self.core_run(c, st, self.core_text(gone), True) == ["UNSAT", "SAT"]

    def unclear(self, units):
        """Units whose falsification could flip the assert.  Not those the facts use positively
        only: making these false just removes behaviours."""
        return [u for u in units if u[1] in self.unclear_paras]

    def false_flips(self, c, st, gone, false):
        return self.core_run(c, st, self.core_text(gone, false), False) != ["UNSAT"]

    def core_attempt(self, c, st, units):
        """Leave units out of the core.  Accepted when the assert still holds and the model still
        has an instance with them made true, and the assert also holds with each of them made
        false: deleting a clause under a negation or `<=>` can strengthen the model, so that the
        assert survives although it depends on the clause.  All such units left out so far are
        also made false together, since under `<=> (P or Q)` a true P hides what Q does."""
        inside = {("leaf",) + u[1:] for u in units if u[0] == "top"}
        gone = [u for u in st["gone"] if u[:3] not in inside] + units
        leaves = self.unit_leaves(units[0]) if len(units) == 1 and units[0][0] != "para" else []
        alone = leaves[0] if len(leaves) == 1 else None
        st["kept"].pop(alone, None)
        if not self.still_holds(c, st, gone):
            return False
        together = self.unclear(gone)
        tries = [[u] for u in self.unclear(units)] + ([together] if together else [])
        if any(self.false_flips(c, st, gone, t) for k, t in enumerate(tries) if t not in tries[:k]):
            if alone:
                st["kept"][alone] = "falsify-flips"
            return False
        st["gone"] = gone
        return True

    def unit_leaves(self, u):
        tops = next(bd["tops"] for bd in self.m.bodies if bd["para"] == u[1])
        return [u[3]] if u[0] == "leaf" else [
            i for t in tops if u[0] == "para" or t["idx"] == u[2] for i in t["leaves"]]

    def settle(self, c, st):
        """A unit was tested while later ones were still in the model.  Test each again in the
        final core and put back what now matters."""
        while True:
            left_out = self.unclear(st["gone"])
            bad = next((u for u in left_out if self.false_flips(c, st, st["gone"], [u])), None)
            if bad is None and len(left_out) > 1 and self.false_flips(c, st, st["gone"], left_out):
                bad = left_out[-1]
            if bad is None:
                return
            st["gone"].remove(bad)
            st["kept"].update({i: "falsify-flips" for i in self.unit_leaves(bad)})
            while st["gone"] and not self.still_holds(c, st, st["gone"]):
                st["gone"].pop()  # its deletion had strengthened the model: undo later removals

    def reduce(self, units, attempt):
        if not units or attempt(units):
            return
        if len(units) > 1:
            mid = len(units) // 2
            self.reduce(units[:mid], attempt)
            self.reduce(units[mid:], attempt)

    def core_paragraphs(self, c):
        m = self.m
        cand = [bd for bd in m.bodies if bd["tops"] and (bd["pkind"] != "pred" or bd["name"] in m.mech)]
        st = {"gone": [], "kept": {}, "steps": 0, "inconclusive": False, "cand": cand, "level": "paragraph"}

        def attempt(units):
            return self.core_attempt(c, st, units)

        self.reduce([("para", bd["para"]) for bd in cand if bd["pkind"] != "pred"], attempt)
        self.reduce([("para", bd["para"]) for bd in cand if bd["pkind"] == "pred"], attempt)
        c["_core"] = st
        self.core_publish(c)

    def critical_hint(self, c, cl):
        k = cl["kills"].get(c["id"], {})
        return (k.get("mechanism_only") if "mechanism_only" in k else k.get("delete")) == "SAT"

    def core_clauses(self, c):
        m, st = self.m, c["_core"]
        tops = [(bd, top) for bd in st["cand"] if ("para", bd["para"]) not in st["gone"] for top in bd["tops"]]
        by_id = {cl["id"]: cl for _, top in tops for cl in m.leaves(top)}

        def attempt(units):  # a clause whose single deletion flips the assert stays in the core
            if any(self.critical_hint(c, by_id[i]) for u in units for i in self.unit_leaves(u)):
                return False
            return self.core_attempt(c, st, units)

        self.reduce([("top", bd["para"], top["idx"]) for bd, top in tops], attempt)
        self.reduce([("leaf", bd["para"], top["idx"], i) for bd, top in tops
                     if ("top", bd["para"], top["idx"]) not in st["gone"] and len(top["leaves"]) > 1
                     for i in top["leaves"]], attempt)
        self.settle(c, st)
        st["level"] = "clause"
        self.core_publish(c)

    def core_publish(self, c):
        m, st = self.m, c["_core"]
        left = [bd for bd in st["cand"] if ("para", bd["para"]) not in st["gone"]]
        core = {"level": st["level"], "frozen_assert": bool(c["shared"]), "solver_steps": st["steps"],
                "inconclusive": st["inconclusive"], "paragraphs": [bd["para"] for bd in left], "clauses": None}
        if st["level"] == "clause":
            core["clauses"] = []
            for bd in left:
                for top in bd["tops"]:
                    if ("top", bd["para"], top["idx"]) in st["gone"]:
                        continue
                    for cl in m.leaves(top):
                        if ("leaf", bd["para"], top["idx"], cl["id"]) in st["gone"]:
                            continue
                        if cl["name"] in c["reach"]:
                            how = "shared-pred"
                        elif f" {cl['text']} " in c["side_text"]:
                            how = "verbatim"
                        elif cl["canon"] in c["canons"]:
                            how = "alpha-equivalent"
                        elif set(cl["refs"]) & c["direct"] & m.with_clauses:
                            how = "calls-assert-pred"
                        else:
                            how = "no"
                        core["clauses"].append({"id": cl["id"], "kind": cl["kind"], "restates": how,
                                                "wrapper": cl["wrapper"], "statement": f"{cl['para']}@{top['idx']}"})
                        if cl["id"] in st["kept"]:
                            core["clauses"][-1]["kept"] = st["kept"][cl["id"]]
            # size: clauses, the smallest pieces the tool deletes, however they are nested; a clause
            # that only calls a predicate is plumbing for that predicate's clauses and is not counted
            core["size"] = sum(1 for x in core["clauses"] if not x["wrapper"])
        c["core"] = core

    # ---- does the assert imply its core?

    def semantic(self, c):
        """The core implies the assert.  If the assert alone, with no fact, also implies every
        fact statement of the core, the two say the same thing, in whatever words."""
        m, st, gone = self.m, c["_core"], set(c["_core"]["gone"])
        parts, pieces, untestable = [], [], 0  # (clause ids, closed formula); which statement it is, without which clauses
        for bd in st["cand"]:
            if bd["pkind"] == "pred" or ("para", bd["para"]) in gone:
                continue
            for top in bd["tops"]:
                if ("top", bd["para"], top["idx"]) in gone:
                    continue
                if top["statements"] is None:
                    untestable += 1
                    continue
                left_out = {i for i in top["leaves"] if ("leaf", bd["para"], top["idx"], i) in gone}
                for k, stm in enumerate(top["statements"]):
                    ids = [i for _, i in stm["words"] if i]
                    if stm["single"] and ids[0] in left_out:
                        continue
                    parts.append(([i for i in ids if i not in left_out],
                                  " ".join(TRUE if i in left_out else t for t, i in stm["words"])))
                    pieces.append(((bd["para"], top["idx"], k), left_out & set(ids)))
        if not parts and not untestable:
            return
        form, extra = (c["frozen_formula"], c["formula_extra"]) if c["shared"] else (c["formula"], ())
        cmds = [(f"check {{ ({form}) implies ({t}) }} {c['scope']}".strip(), extra) for _, t in parts]
        for (cmd, _), (piece, without) in zip(cmds, pieces):
            m.tree.intend_implied(cmd, c["id"], piece, without, bool(c["shared"]))
        res = self.runner.run(f"implied-{c['id']}", self.core_text(gone, facts=False), cmds) if parts else []
        if any(r["r"] in INCONCLUSIVE for r in res):
            self.inconclusive.add(f"does {c['id']} imply its core")
        tested = [r["r"] for r in res if r["r"] in ("SAT", "UNSAT")]
        c["core"]["semantic"] = {"statements": len(parts) + untestable, "testable": len(tested),
                                 "implied": tested.count("UNSAT"),
                                 "implied_clauses": [i for (ids, _), r in zip(parts, res) if r["r"] == "UNSAT"
                                                     for i in ids]}

    def phase_semantic(self):
        todo = [x for c in self.active for x in [c] + self.conjs(c)
                if x.get("_core") and x["core"]["level"] == "clause"]
        list(self.pool.map(self.semantic, todo))
        if todo:
            self.phases.append("semantic")

    # ---- kill matrix

    def relevant(self, cl):
        """(check, side) pairs whose formula the clause can influence."""
        out = []
        for c in self.active:
            mech = cl["pkind"] != "pred" or cl["name"] in self.m.mech
            mine = cl["name"] in c["reach"]
            if mech or mine:
                out.append((c, "both" if mech and mine else "mechanism" if mech else "assert"))
        return out

    def kill_one(self, cl):
        m, rel = self.m, self.relevant(cl)
        if not rel:
            cl["status"] = "not-relevant"
            return
        cmds, slots = [], []
        for c, side in rel:
            cl["kills"][c["id"]] = {"side": side}
            cmds.append((c["plain"], ()))
            slots.append((c, "delete"))
            if side == "both":  # also delete it on the mechanism side only, the assert held fixed
                cmds.append((c["frozen"], c["extra"]))
                slots.append((c, "mechanism_only"))
        res = self.runner.run(f"del-{cl['id']}", m.with_clause(cl, TRUE), cmds)
        for (c, slot), r in zip(slots, res):
            cl["kills"][c["id"]][slot] = r["r"]
        if any(r["r"] == "uncompilable" for r in res):
            cl["status"], cl["message"] = "uncompilable", next(r["msg"] for r in res if r["r"] == "uncompilable")
            return
        flipped = any(r["r"] == "SAT" for r in res)
        unsure = any(r["r"] in INCONCLUSIVE for r in res)
        if flipped:
            cl["status"] = "critical" if cl["role"] == "mechanism" else "premise"
            return
        # No flip: falsify the clause, to tell a clause under a negation (mechanism side) or a
        # checked obligation (assert side) from text that nothing depends on.
        fres = self.runner.run(f"false-{cl['id']}", m.with_clause(cl, FALSE),
                               [(c["plain"], ()) for c, _ in rel])
        for (c, _), r in zip(rel, fres):
            cl["kills"][c["id"]]["falsify"] = r["r"]
        fflip = any(r["r"] == "SAT" for r in fres)
        unsure = unsure or any(r["r"] in INCONCLUSIVE + ("uncompilable",) for r in fres)
        if cl["role"] == "mechanism":
            cl["status"] = "negative-position" if fflip else "inconclusive" if unsure else "dead"
        else:
            cl["status"] = "obligation" if fflip else "inconclusive" if unsure else "inert"

    def phase_kill(self):
        todo = [cl for cl in self.m.clauses if cl["status"] == "pending"]
        for cl in todo:
            if self.clause_filter and not self.clause_filter.search(cl["id"]):
                cl["status"] = "skipped"
            elif not self.active:
                cl["status"] = "not-relevant"
        todo = [cl for cl in todo if cl["status"] == "pending"]
        for n, _ in enumerate(self.pool.map(self.kill_one, todo), 1):
            if n % 10 == 0:
                self.write()
        self.inconclusive |= {f"clause {cl['id']}" for cl in todo if cl["status"] == "inconclusive"}
        self.phases.append("kill-matrix")

    # ---- verdicts and report

    def implies_core(self, core):
        t = core.get("semantic")
        return bool(t and t["implied"] == t["testable"] == t["statements"])

    def finish_checks(self):
        m = self.m
        for c in self.active:
            flags, notes = [], []
            if c["no_facts"] == "UNSAT":
                flags.append("holds-without-facts")
            if self.vacuity.get(self.vac_cmd(c)) == "UNSAT":
                flags.append("vacuous-scope")
            core = c.get("core")
            if core:
                if core["inconclusive"]:
                    notes.append("core-inconclusive")
                    self.inconclusive.add(f"core {c['id']}")
                cls = core["clauses"] and [x for x in core["clauses"] if not x["wrapper"]]
                if cls is None:
                    if not core["paragraphs"]:
                        flags.append("core-empty")
                elif not cls:
                    flags.append("core-empty")
                else:
                    if core["size"] <= self.args.max_core:
                        flags.append(f"core-size<={self.args.max_core}")
                    same = sum(1 for x in cls if x["restates"] != "no")
                    if same == len(cls):
                        flags.append("core-restates-assert")
                    elif same:
                        flags.append(f"core-partly-restates-assert: {same} of {len(cls)} clauses")
                    if self.implies_core(core):
                        flags.append("assert-implies-core")
                    if c["temporal"] and m.has_transition and not any(x["kind"] == "transition" for x in cls):
                        flags.append("core-has-no-transition-clause")
            for cj in self.conjs(c):
                cj["flags"] = ["conjunct-holds-without-facts"] if cj["no_facts"] == "UNSAT" else []
                core = cj["core"]
                if core and core["clauses"] is not None:
                    if core["inconclusive"]:
                        self.inconclusive.add(f"core {cj['id']}")
                    cls = [x for x in core["clauses"] if not x["wrapper"]]
                    if core["size"] <= self.args.max_core:
                        cj["flags"].append(f"conjunct-core-size<={self.args.max_core}")
                    if cls and all(x["restates"] != "no" for x in cls):
                        cj["flags"].append("conjunct-core-restates-assert")
                    if self.implies_core(core):
                        cj["flags"].append("conjunct-implies-core")
            if c["reach"] & m.mech:
                notes.append("shared-vocabulary")
            c["flags"], c["notes"] = flags, notes
            c["critical"] = [cl["id"] for cl in m.clauses
                             if any(v == "SAT" for k, v in cl["kills"].get(c["id"], {}).items()
                                    if k in ("delete", "mechanism_only"))]

    def allowed(self, match):
        """The reason of the first --allow entry that matches; remembers that the entry was used."""
        e = next((e for e in self.allow if match(e)), None)
        if e:
            e["used"] = True
        return e

    def accept(self, kind, what, match):
        """True if an --allow entry covers the finding, which then goes to that entry's section."""
        e = self.allowed(match)
        if e:
            self.accepted[kind if kind != "clauses" or "id" in e else "patterns"].append(
                {"what": what, "entry": e["label"], "reason": e["reason"]})
        return e

    def findings(self):
        m, out = self.m, []
        self.accepted = {"clauses": [], "patterns": [], "flags": []}
        for e in self.allow:
            e["used"] = False

        def text_ok(e, text):
            return e["text"] is None or e["text"] == squeeze(text)

        for cl in m.clauses:
            if cl["status"] not in ("dead", "inert", "uncompilable"):
                continue
            e = self.accept("clauses", cl["id"], lambda e: (e.get("id") == cl["id"] and text_ok(e, cl["text"]))
                            or ("re" in e and e["re"].fullmatch(cl["text"])))
            if e:
                cl["allowed"] = e["reason"]
            elif cl["status"] == "uncompilable":
                out.append(f"unmeasured clause {cl['id']} (line {cl['lines'][0]}): its mutant does not compile")
            else:
                out.append(f"dead clause {cl['id']} (line {cl['lines'][0]})")
        roles = {cl["para"]: cl["role"] for cl in m.clauses if cl["role"] in ("unused", "run-only")}
        for bd in m.bodies:
            if bd["para"] in roles and not self.accept("clauses", bd["para"], lambda e: e.get("id") == bd["para"]):
                out.append(f"{roles[bd['para']]} predicate {bd['para']} (line {bd['line']})")
        flags = []
        for c in self.active:
            for f in c.get("flags", []):
                if not self.accept("flags", f"{c['id']}: {f}", lambda e: e.get("assert") in (c["id"], c["name"])
                                   and "conjunct" not in e and e["flag"] == f.split(":")[0]):
                    flags.append(f"assert {c['id']}: {f}")
            for cj in self.conjs(c):
                for f in cj["flags"]:
                    if not self.accept("flags", f"{cj['id']}: {f}", lambda e: e.get("assert") in (c["id"], c["name"])
                                       and e.get("conjunct") == cj["n"] and e["flag"] == f
                                       and text_ok(e, cj["text"])):
                        flags.append(f"assert {c['id']}: conjunct {cj['n']} "
                                     f"(lines {cj['lines'][0]}-{cj['lines'][1]}): {f}")
        self.stale = [e["label"] for e in self.allow if not e["used"] and self.judged(e)]
        out += [f"stale allow entry {k}" for k in self.stale] + flags
        for c in m.cmds:
            out += [f"command {c['id']}: {i}" for i in c.get("issues", [])]
        return out

    def judged(self, e):
        """Is this unused --allow entry stale, or was what it covers not measured in this run?"""
        if "flag" in e:
            if not {e["assert"]} & {x for c in self.checks for x in (c["id"], c["name"])}:
                return True
            mine = [c for c in self.selected if e["assert"] in (c["id"], c["name"])]
            return bool(mine and "done" in self.phases and not self.inconclusive) and not (
                self.args.skip_core or self.args.skip_semantic or self.args.skip_conjuncts)
        hits = [cl for cl in self.m.clauses if cl["id"] == e.get("id") or ("re" in e and e["re"].fullmatch(cl["text"]))]
        return "kill-matrix" in self.phases and not any(cl["status"] in ("skipped", "inconclusive") for cl in hits)

    def report(self):
        m, a = self.m, self.args
        self.finish_checks()
        findings = self.findings()
        by = lambda s: [cl["id"] for cl in m.clauses if cl["status"] == s]  # noqa: E731
        return {
            "tool": "alloy-referee", "version": VERSION, "alloy": self.runner.version,
            "model": os.path.basename(self.model_path),
            "model_sha256": model_sha(m.text, m.opened), "opened": sorted(m.opened),
            "options": {"only_assert": a.only_assert, "only_clause": a.only_clause, "skip_core": a.skip_core,
                        "skip_kill": a.skip_kill, "skip_conjuncts": a.skip_conjuncts, "max_core": a.max_core,
                        "timeout": a.timeout, "solver": a.solver, "skip_semantic": a.skip_semantic},
            "core_size_unit": "clauses",
            "phases_done": list(self.phases),
            "commands": [{k: c.get(k) for k in ("index", "id", "kind", "name", "label", "scope", "expect",
                                               "line", "base", "issues")} for c in m.cmds],
            "vacuity": self.vacuity,
            "selfcheck": self.selfcheck,
            "parser": {"schema": m.tree.doc["schema"], **m.tree.doc["alloy"],
                       "unresolved_names": len(m.tree.doc["unresolved"])},
            "tree_check": "ok",  # a file that fails it ends the run
            "asserts": [{
                "id": c["id"], "line": c["line"], "base": c["base"], "no_facts": c.get("no_facts"),
                "temporal": c["temporal"],
                "vocabulary": {"direct": sorted(c["direct"]), "transitive": sorted(c["reach"]),
                               "shared_with_facts": sorted(c["reach"] & m.mech),
                               "shared_direct": sorted(c["direct"] & m.mech)},
                "core": c.get("core"), "critical_clauses": c.get("critical", []),
                "flags": c.get("flags", []), "notes": c.get("notes", []),
                "conjuncts": [{k: cj[k] for k in ("id", "n", "lines", "text", "base", "no_facts", "core", "flags")}
                              for cj in self.conjs(c)],
            } for c in self.selected],
            "clauses": [{k: cl.get(k) for k in ("id", "para", "pkind", "lines", "context", "text", "kind",
                                               "role", "refs", "status", "kills", "allowed", "message",
                                               "redundant")
                         if cl.get(k) is not None} for cl in m.clauses],
            "dead_clauses": by("dead"), "inert_assert_side_clauses": by("inert"),
            "negative_position_clauses": by("negative-position"),
            "unused_clauses": by("unused"), "run_only_clauses": by("run-only"),
            "uncompilable_clauses": by("uncompilable"), "inconclusive": sorted(self.inconclusive),
            "no_result": {**self.runner.counts, "unfinished": sorted(self.runner.unfinished.values(),
                                                                     key=lambda u: (u["solve"], u["result"]))},
            "stale_allow_entries": self.stale, "allowed": self.accepted,
            "has_facts": m.has_facts, "has_transition_clauses": m.has_transition,
            "findings": findings,
        }

    def write(self):
        rep, out = self.report(), self.args.out
        tmp = os.path.join(out, "report.json.tmp")
        with open(tmp, "w") as f:
            json.dump(rep, f, indent=1, sort_keys=True)
            f.write("\n")
        os.replace(tmp, os.path.join(out, "report.json"))
        with open(os.path.join(out, "report.md"), "w") as f:
            f.write(markdown(rep))
        return rep

    def run(self):
        a = self.args
        self.phase_base()
        self.write()
        self.phase_nofacts()
        self.phase_selfcheck()
        self.require_trust()
        self.phase_conjuncts()
        self.require_trust()
        self.write()
        if not a.skip_core:
            list(self.pool.map(self.core_paragraphs, self.active))
            self.phases.append("core-paragraphs")
            self.write()
        if not a.skip_kill:
            self.phase_kill()
            self.write()
        if not a.skip_core:
            list(self.pool.map(self.core_clauses, self.active))
            self.phases.append("core")
            self.phase_redundancy()
            self.write()
            self.phase_conjunct_cores()
            if not a.skip_semantic:
                self.write()
                self.phase_semantic()
        self.phases.append("done")
        rep = self.write()
        return (3 if rep["inconclusive"] or rep["no_result"]["unfinished"] else 1 if rep["findings"] else 0), rep


def markdown(rep):
    cl = {c["id"]: c for c in rep["clauses"]}

    def implied(core):
        """`implied/testable`, and the number of statements when some could not be tested."""
        t = (core or {}).get("semantic")
        return "-" if not t else f"{t['implied']}/{t['testable']}" + (
            f" of {t['statements']}" if t["testable"] != t["statements"] else "")

    L = [f"# alloy-referee: {rep['model']}", "",
         f"Phases done: {', '.join(rep['phases_done'])}. Clauses: {len(rep['clauses'])}. "
         f"Findings: {len(rep['findings'])}. Inconclusive: {len(rep['inconclusive'])}. "
         f"Self-check: {rep['selfcheck']['status']}.", ""]
    L += ["## Asserts", "", "| check | base | no facts | core (clauses) | transition in core | restating | implied back "
          "| critical | flags |", "|---|---|---|---|---|---|---|---|---|"]
    for a in rep["asserts"]:
        core = a["core"]
        if not core:
            size = tr = rs = "-"
        elif core["clauses"] is None:
            size, tr, rs = f"{len(core['paragraphs'])} paragraphs", "-", "-"
        else:
            cs = core["clauses"]
            size = str(core["size"])
            tr = str(sum(1 for x in cs if x["kind"] == "transition"))
            rs = str(sum(1 for x in cs if x["restates"] != "no"))
        L.append(f"| {a['id']} | {a['base']} | {a['no_facts'] or '-'} | {size} | {tr} | {rs} | {implied(core)} | "
                 f"{len(a['critical_clauses'])} | {', '.join(a['flags'] + a['notes']) or '-'} |")

    def listing(title, ids, note=""):
        if not ids:
            return
        L.extend(["", f"## {title}", ""] + ([note, ""] if note else []))
        for i in ids:
            c = cl[i]
            ln = c["lines"]
            span = f"L{ln[0]}" if ln[0] == ln[1] else f"L{ln[0]}-{ln[1]}"
            text = c["text"] if len(c["text"]) <= 110 else c["text"][:107] + "..."
            mark = f" [allowed: {c['allowed']}]" if c.get("allowed") else ""
            msg = f" ({c['message']})" if c.get("message") else ""
            for chk, partners in sorted((c.get("redundant") or {}).items()):
                msg += (f" (redundant: in the core of {chk}; deletable alone, not together with "
                        + ", ".join(f"`{x}`" for x in partners) + ")" if partners
                        else f" (in the core of {chk} for a reason other than redundancy)")
            L.append(f"- `{i}` {span}{mark}: `{text}`{msg}")

    listing("Dead clauses", rep["dead_clauses"], "Neither deleting nor falsifying the clause flips an assert.")
    listing("Inert assert-side clauses", rep["inert_assert_side_clauses"],
            "Only asserts use the predicate, and neither deleting nor falsifying the clause changes them.")
    listing("Negative-position clauses", rep["negative_position_clauses"],
            "Deleting flips nothing, falsifying does: the clause is used under a negation.")
    listing("Unused predicate clauses", rep["unused_clauses"])
    listing("Run-only clauses", rep["run_only_clauses"])
    listing("Uncompilable mutants", rep["uncompilable_clauses"])
    def core_line(name, core):
        marks = lambda x: ", ".join(([] if x["restates"] == "no" else [x["restates"]])  # noqa: E731
                                    + (["wrapper"] if x["wrapper"] else [])
                                    + ([f"kept: {x['kept']}"] if x.get("kept") else []))
        return (f"- **{name}**" + (" (assert frozen)" if core["frozen_assert"] else "") + ": " + (
            ", ".join(f"`{x['id']}`" + (f" ({marks(x)})" if marks(x) else "") for x in core["clauses"]) or "empty"))

    cjs = [(a, cj) for a in rep["asserts"] for cj in a["conjuncts"]]
    if cjs:
        L += ["", "## Assert conjuncts", "", "| conjunct | lines | base | no facts | core (clauses) | restating | implied back | flags |",
              "|---|---|---|---|---|---|---|---|"]
        for a, cj in cjs:
            core = cj["core"]
            real = [x for x in core["clauses"] if not x["wrapper"]] if core and core["clauses"] is not None else None
            L.append(f"| {cj['id']} | {cj['lines'][0]}-{cj['lines'][1]} | {cj['base']} | {cj['no_facts']} | "
                     f"{'-' if real is None else core['size']} | "
                     f"{'-' if real is None else sum(1 for x in real if x['restates'] != 'no')} | {implied(core)} | "
                     f"{', '.join(cj['flags']) or '-'} |")
    cores = [a for a in rep["asserts"] if a["core"] and a["core"]["clauses"] is not None]
    if cores:
        L += ["", "## Cores", "", "The clauses the assert was found to need. The size counts them without wrappers, each "
              "clause being the smallest piece the tool deletes, not a top-level formula.", ""]
        if any("kept" in x for a in cores for r in [a] + a["conjuncts"] if r["core"]
               for x in r["core"]["clauses"] or []):
            L += ["`kept: falsify-flips`: the assert survives deleting the clause, but only because that strengthens "
                  "the model: some left-out clause stands under a negation, `<=>` or a guard, and making it false "
                  "instead flips the assert.", ""]
        for a in cores:
            L.append(core_line(a["id"], a["core"]))
            L += ["  " + core_line(cj["id"], cj["core"]) for cj in a["conjuncts"]
                  if cj["core"] and cj["core"]["clauses"] is not None]
    L += ["", "## No-facts diagnostic", ""]
    stay = [a["id"] for a in rep["asserts"] if a["no_facts"] == "UNSAT"]
    L.append(("The model has no facts. " if not rep["has_facts"] else "")
             + (f"Asserts that hold with every fact removed: {', '.join(stay)}." if stay
                else "No assert holds with every fact removed."))
    L += ["", "## Commands", ""]
    L += [f"- {c['kind']} `{c['id']}` L{c['line']}: {c['base']}"
          + (f", expect {c['expect']}" if c["expect"] is not None else "")
          + "".join(f" **{i}**" for i in c["issues"] or []) for c in rep["commands"]]
    vac = [s for s, r in rep["vacuity"].items() if r == "UNSAT"]
    if vac:
        L += ["", "The facts are unsatisfiable, so every check is vacuous, at: " + "; ".join(vac)]
    if rep["selfcheck"]["differences"]:
        L += ["", "## Self-check FAILED", ""] + [f"- {d}" for d in rep["selfcheck"]["differences"]]
    if rep["inconclusive"]:
        L += ["", "## Inconclusive", ""] + [f"- {x}" for x in rep["inconclusive"]]
    counts = [f"{n} {k.replace('_', ' ')}" for k, n in rep["no_result"].items() if k != "unfinished" and n]
    if counts:
        left = rep["no_result"]["unfinished"]
        L += ["", "## Solves without a result", "", f"{', '.join(counts)}. Still without a result: {len(left)}."]
        L += [""] * bool(left) + [f"- {u['result']}: `{u['solve']}` ({u['msg']})" for u in left]
    for key, title in (("clauses", "Allowed clauses and predicates"), ("patterns", "Clauses allowed by pattern"),
                       ("flags", "Allowed assert flags")):
        if rep["allowed"][key]:
            L += ["", f"## {title}", ""] + [
                f"- {x['what']}: {x['reason']}" + (f" (pattern `{x['entry']}`)" if key == "patterns" else "")
                for x in rep["allowed"][key]]
    if rep["stale_allow_entries"]:
        L += ["", "## Stale allow entries", ""] + [f"- `{x}`" for x in rep["stale_allow_entries"]]
    return "\n".join(L) + "\n"


# --------------------------------------------------------------------------- main


def write_opens(opened, dst_root):
    """Put the opened modules next to the mutants, keeping their relative paths."""
    for name, text in opened.items():
        dst = os.path.join(dst_root, name + ".als")
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        with open(dst, "w") as f:
            f.write(text)


def opened_sha(opened):
    """Hash of the opened modules; empty without any."""
    return hashlib.sha256(json.dumps(sorted(opened.items())).encode()).hexdigest() if opened else ""


def model_sha(text, opened):
    """Of the model file alone when it opens no local module."""
    return hashlib.sha256((text + opened_sha(opened)).encode()).hexdigest()


def read_model(path, r):
    """The Inventory of a model and the local modules it opens, read through the reader.Reader r."""
    try:
        doc = r.read(path)
        if "error" in doc:
            e = doc["error"]
            raise ToolError(f"{path}: {e['kind']} error in {e['file']}, line {e['line']}: {e['message'].strip()}")
        reading = tree.Reading(doc, os.path.dirname(os.path.realpath(path)), SUF)
        m = Inventory(**reading.fields())
        m.tree = reading
        return m
    except (OSError, tree.TreeError) as e:
        raise ToolError(f"{path}: {e}")


def tree_check(m, r):
    """A function for Runner.check: reads each generated file back and compares its tree with the
    intended one (treecheck.py).  A difference is an error of this tool."""
    checker, lock = treecheck.Checker(m.tree), threading.Lock()

    def check(path, edits, copies, commands):
        with lock:
            t0 = time.time()
            try:
                checker.check(r.read(path), edits, copies, commands)
            except tree.TreeError as e:
                raise ToolError(f"tree check failed, Alloy reads the generated file {path} differently from what was meant: {e}")
            check.seconds += time.time() - t0

    check.seconds, check.checker = 0.0, checker
    return check


ALLOW_KEYS = ({"id", "reason", "text"}, {"pattern", "reason"}, {"assert", "flag", "reason", "conjunct", "text"})


def squeeze(text):
    return "".join(text.split())


def load_allow(path):
    """Entries of three kinds: {id[, text]}, {pattern}, {assert, flag[, conjunct[, text]]}, each with a reason."""
    if not path:
        return []
    try:
        with open(path) as f:
            data = json.load(f)
        if isinstance(data, dict):
            if set(data) != {"version", "allow"} or str(data["version"]) != VERSION:
                raise ValueError(f'expected {{"version": {VERSION}, "allow": [...]}}')
            data = data["allow"]
        elif moved := [e for e in data if isinstance(e, dict) and "text" not in e
                       and ("#" in str(e.get("id")) or "conjunct" in e)]:
            raise ValueError(f"a list without a version is from version 3 or older, and since version 4 clauses can be finer and "
                             f"numbered differently. These entries could cover another clause now: {json.dumps(moved)}. Check them "
                             f'and give each its "text", or write the file as {{"version": {VERSION}, "allow": [...]}}')
        for e in data:
            if not isinstance(e, dict) or not str(e.get("reason") or "").strip():
                raise ValueError(f"every entry needs a non-empty 'reason': {e!r}")
            first = [k for k in ("id", "pattern", "assert") if str(e.get(k) or "").strip()]
            if len(first) != 1 or not any(first[0] in ks and set(e) <= ks for ks in ALLOW_KEYS):
                raise ValueError(f"an entry names one 'id', one 'pattern', or an 'assert' and its 'flag': {e!r}")
            e["label"] = str(e[first[0]])
            e["text"] = None if e.get("text") is None else squeeze(str(e["text"]))
            if first == ["pattern"]:
                e["re"] = re.compile(e["pattern"])
                if e["re"].fullmatch("") or e["re"].fullmatch("no such clause"):
                    raise ValueError(f"the pattern matches any text: {e!r}")
            if first == ["assert"]:
                if not str(e.get("flag") or "").strip():
                    raise ValueError(f"an 'assert' entry needs a 'flag': {e!r}")
                e["label"] += (f"/{e['conjunct']}" if "conjunct" in e else "") + f": {e['flag']}"
        return data
    except (OSError, ValueError, TypeError, re.error) as e:
        raise ToolError(f"--allow {path}: {e}")


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("model")
    ap.add_argument("--out", required=True, help="output directory (report.json, report.md, mutants/, cache.jsonl)")
    ap.add_argument("--allow-tmpfs", action="store_true", help="accept an --out on a RAM-backed filesystem")
    ap.add_argument("--alloy", help="Alloy CLI; default $ALLOY, then alloy-capped next to this file, then PATH")
    ap.add_argument("--jobs", type=int, default=1, help="parallel Alloy processes (default 1)")
    ap.add_argument("--force", action="store_true", help="allow --jobs above a quarter of the cores or above 4")
    ap.add_argument("--solver", metavar="NAME", help="SAT solver, as listed by `alloy solvers` (default: Alloy's own)")
    ap.add_argument("--heap-gb", type=float, default=3, help="JVM heap limit per Alloy process (default 3)")
    ap.add_argument("--timeout", type=float, default=300, help="seconds per command; a timeout is inconclusive")
    ap.add_argument("--only-assert", metavar="NAME")
    ap.add_argument("--only-clause", metavar="REGEX", help="restrict the kill matrix to matching clause ids")
    ap.add_argument("--skip-core", action="store_true")
    ap.add_argument("--skip-kill", action="store_true", help="skip the kill matrix")
    ap.add_argument("--skip-selfcheck", action="store_true")
    ap.add_argument("--skip-conjuncts", action="store_true", help="skip the per-conjunct analysis of asserts")
    ap.add_argument("--skip-semantic", action="store_true", help="skip the test whether an assert implies its core")
    ap.add_argument("--max-core", type=int, default=3, help="flag cores of at most this many clauses")
    ap.add_argument("--allow", metavar="FILE", help="JSON list of accepted findings, each with a reason; see README.md")
    ap.add_argument("--quiet", action="store_true")
    args = ap.parse_args(argv)
    runner = parser = None
    # ended by `kill` or `timeout`, it must not leave runs behind that hold or wait for a turn
    signal.signal(signal.SIGTERM, signal.default_int_handler)

    def log(msg):
        if not args.quiet:
            print(f"[referee] {msg}", file=sys.stderr, flush=True)

    try:
        cores = os.cpu_count() or 1
        ceiling = min(4, max(1, cores // 4))
        if args.jobs < 1 or (args.jobs > ceiling and not args.force):
            raise ToolError(f"--jobs {args.jobs} is not in 1..{ceiling} (a quarter of {cores} cores, at most 4); "
                            "pass --force for more")
        try:
            load = os.getloadavg()[0]
            log(f"1-minute load average {load:.1f} on {cores} cores"
                + ("; WARNING: the machine is overloaded, expect slow runs and timeouts" if load > cores else ""))
        except OSError:
            pass
        ram = None if args.allow_tmpfs else ram_mount(args.out)
        if ram:
            raise ToolError(f"--out {args.out} is on {ram}, which is held in memory; use a directory on disk "
                            "or pass --allow-tmpfs")
        alloy, origin = find_alloy(args.alloy)
        if not alloy:
            raise ToolError("no Alloy CLI: pass --alloy, set $ALLOY or put `alloy` on PATH")
        parser = reader.Reader(alloy=alloy)
        m = read_model(args.model, parser)
        allow = load_allow(args.allow)
        os.makedirs(args.out, exist_ok=True)
        runner = Runner(alloy, origin, args.out, args.timeout, m.prefix, args.heap_gb, log, args.solver,
                        opened_sha(m.opened))
        runner.check = tree_check(m, parser)
        write_opens(m.opened, os.path.join(args.out, "mutants"))
        log(f"{len(m.cmds)} commands, {len(m.clauses)} clauses in {len(m.bodies)} blocks")
        code, rep = Referee(m, args, runner, args.model, allow).run()
        log(f"{runner.check.checker.count} generated files read back in {runner.check.seconds:.1f}s, each as it was meant")
        log(f"{runner.launched} Alloy runs; {len(rep['findings'])} findings, "
            f"{len(rep['inconclusive'])} inconclusive; report in {os.path.join(args.out, 'report.md')}")
        counts = [f"{n} {k.replace('_', ' ')}" for k, n in runner.counts.items() if n]
        if counts:  # also with --quiet
            print(f"alloy-referee: solves without a result: {', '.join(counts)}; still without one: {len(runner.unfinished)}",
                  file=sys.stderr)
        if kills := runner.slice_kills():
            print(f"alloy-referee: {kills} processes in the shared slice were killed for lack of memory during this run",
                  file=sys.stderr)
        for x in rep["findings"]:
            print(x)
        return code
    except (ToolError, reader.ReaderError) as e:
        print(f"alloy-referee: error: {e}", file=sys.stderr)
        return 2
    except OSError as e:  # a full disk, most likely; what was solved is in the cache
        print(f"alloy-referee: error: {e}; the run is not complete, run it again when that is mended", file=sys.stderr)
        return 3
    except Exception:  # Python would exit with 1, which means findings
        traceback.print_exc()
        return 2
    except KeyboardInterrupt:
        print("alloy-referee: interrupted; run again to resume from the cache", file=sys.stderr)
        return 2
    finally:
        if runner:
            runner.kill_all()
        if parser:
            parser.close()


if __name__ == "__main__":
    sys.exit(main())
