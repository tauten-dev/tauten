#!/usr/bin/env python3
"""Tests for alloy-referee: the splitter, alloy-capped, the runner and the tmpfs check (no Alloy
needed), then toy models with a known verdict, and every toy model against Alloy itself.

Usage: run_tests.py [--alloy PATH] [--out DIR] [--only NAME] [--no-alloy] [--reader text|tree]

Outputs go to a temporary directory under $TMPDIR, or under tests/out when it is not set.
Runs one Alloy process at a time.  Exits 0 when every expectation holds, 1 otherwise.
"""
import argparse
import contextlib
import io
import json
import os
import shutil
import signal
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
MODELS = os.path.join(HERE, "models")
sys.dont_write_bytecode = True
sys.path.insert(0, ROOT)
import referee  # noqa: E402

failures = []


def expect(case, what, got, want):
    if got != want:
        failures.append(f"{case}: {what}: got {got!r}, expected {want!r}")


# ---------------------------------------------------------------- splitter (no Alloy)

SPLITTER_EXPECTED = [
    ("sig:A#1", "some f"),
    ("sig:A#2", "g != this"),
    ("fact@L8#1", "all x : A | x . f != x"),
    ("fact@L8#2", "some A and no B or some C"),  # `or` present: no split at `and`
    ("fact@L8#3", "some A implies some B else some C"),
    ("fact@L8#4", "no x : A | { x in x . f x in x . g }"),  # `no` is not monotone: not entered
    ("fact@L8#5", "some x . f"),  # all x: A { ... } without a bar
    ("fact@L8#6", "lone x . g"),
    ("fact@L8#7", "one x . f"),
    ("fact@L8#8", "some s"),  # let ... | { ... }
    ("fact@L8#9", "s in A"),
    ("fact@L8#10", "some { x : A | some x . f }"),  # comprehension braces are not a block
    ("fact@L8#11", "some x . f"),  # conjunction inside a quantifier body across lines
    ("fact@L8#12", "some x . g"),
    ("fact@L8#13", "always some A"),  # unary temporal binds tighter than `and`
    ("fact@L8#14", "eventually no B"),
    ("fact@L8#15", "some A => { some B } else { some C }"),  # implies/else stays whole
    ("fact@L8#16", "some C"),  # parenthesised consequent of an implication
    ("fact@L8#17", "( no A or no B )"),
    ("fact@L8#18", "some x . f"),
    ("fact@L8#19", "some x . g"),
    ("Step#1", "x . g ' = x . f"),
    ("Step#2", "y in x . f"),
    ("Step#3", "y != x"),
    ("Step#4", "some x . f"),
    ("Step#5", "some x . g"),
]


def test_splitter():
    with open(os.path.join(MODELS, "splitter_corners.als")) as f:
        m = referee.Model(f.read())
    expect("splitter", "clauses", [(c["id"], c["text"]) for c in m.clauses], SPLITTER_EXPECTED)
    by = {c["id"]: c for c in m.clauses}
    expect("splitter", "Step is unused", {c["role"] for c in m.clauses if c["para"] == "Step"}, {"unused"})
    expect("splitter", "Step is a transition", by["Step#2"]["kind"], "transition")
    expect("splitter", "multi-line clause span", by["fact@L8#15"]["lines"], [24, 28])
    expect("splitter", "context", by["fact@L8#18"]["context"], ["implies", "all"])
    expect("splitter", "commands", [(c["kind"], c["id"]) for c in m.cmds], [("check", "AlsoNot"), ("run", "run@L43")])
    # every mutant keeps the line count
    inv = m.inventory()
    for c in m.clauses:
        mut = inv.with_clause(c, referee.TRUE)
        expect("splitter", f"line count after deleting {c['id']}", mut.count("\n"), m.text.count("\n"))
    for bad in ("sig A { ", "fact { some A ) }", "sig A {}\ncheck Missing for 3"):
        try:
            referee.Model(bad)
            failures.append(f"splitter: no parse error for {bad!r}")
        except referee.ParseError:
            pass


# (fact body, its clauses, the context of the first one); models/precedence.als has Alloy's view
SPLITS = [
    ("some A ; some B and some C", ["some A ; some B and some C"], []),
    ("all x: A | some x and some B ; some C", ["all x : A | some x and some B ; some C"], []),
    ("always (some A and some B) ; some C", ["always ( some A and some B ) ; some C"], []),
    ("always some A => (some B and some C)", ["some B", "some C"], ["implies"]),
    ("some A => some B or (some C and some A)", ["some A => some B or ( some C and some A )"], []),
    ("all x: A\n{ some x\nsome B }", ["some x", "some B"], ["all"]),
    ("all x: A,\ny: B\n{ some x\nsome y }", ["some x", "some y"], ["all"]),
    ("always all x: A\n{ some x\nsome B }", ["some x", "some B"], ["always", "all"]),
    ("let x = A\n{ some x\nsome B }", ["let x = A { some x some B }"], []),
    ("some A\n{ some B }", ["some A", "{ some B }"], []),
    ("A\nnot in B\nA\n!in B\n#A\n! = 1\n#B\nnot >= 1",
     ["A not in B", "A ! in B", "# A ! = 1", "# B not >= 1"], []),
    ("some A\nnot some B\n!some C\ndisj[A, B]", ["some A", "not some B", "! some C", "disj [ A , B ]"], []),
]

NAMES = """open util/ordering[A] as next
sig A { ok, g: one A, h: some A }
pred ok[a: A] { some a }
pred g { some A }
pred next { some A }
fact F { all ok: A | ok in A
  ok[A] and A.ok and this/ok[A] and next/first in A
  all a: A { let g = a | some g
             g }
  some { next: A | some next } }
"""


def test_syntax():
    for body, want, context in SPLITS:
        m = referee.Model("sig A, B, C {}\nfact F {\n" + body + "\n}")
        expect("splitter", f"clauses of {body!r}", [c["text"] for c in m.clauses], want)
        expect("splitter", f"context in {body!r}", m.clauses[0]["context"], context)
        expect("splitter", f"transition in {body!r}", m.clauses[0]["kind"] == "transition", ";" in body)
    expect("splitter", "multiplicities are not bound names",
           referee.alpha("all x : one A , y : A | x = y".split()), "all _v1 : one A , _v2 : A | _v1 = _v2")

    for a, b, same in [("a = b", "b = a", True), ("no a . b", "none = a . b", True), ("some a", "a != none", True),
                       ("a in b", "b in a", False), ("a = b", "a != b", False), ("no x : a | p", "x : a | p = none", False),
                       ("a = b and c = d", "c = d and a = b", False), ("lone a = b", "b = lone a", False)]:
        expect("normal", f"{a} / {b}", referee.normal(a.split()) == referee.normal(b.split()), same)

    m = referee.Model("sig A {}\ncheck { some A } for 3 -- but 9 A\n  but 1..8 steps, /* 5 */ exactly\n4 A expect 0")
    expect("scope", "without comments", m.cmds[0]["scope"], "for 3 but 1..8 steps, exactly 4 A")

    m = referee.Model(NAMES)
    expect("names", "references", [(m.toks[i].line, m.toks[i].s) for i in sorted(m.sites) if m.toks[i].line > 5],
           [(7, "ok")] * 3 + [(9, "g")])
    dup = referee.Model("sig A {}\npred p[a: A] { some a }\npred p[a, b: A] { a = b }\nfact { some A } fact { no A }")
    expect("names", "clause ids are unique", [c["id"] for c in dup.clauses],
           ["p#1", "p@L3#1", "fact@L4#1", "fact@L4.2#1"])

    # predicates whose falsification can only remove behaviours are recognised, and only those
    for body, unclear in [("P", []), ("always (some x: A | P[x] or (P and some A))", []), ("some A => P", []),
                          ("some A => P else (P ; P)", []), ("all x: A\n{ P }", []), ("P => some A", ["P"]),
                          ("P <=> some A", ["P"]), ("not P", ["P"]), ("no x: A | P", ["P"]), ("some {x: A | P}", ["P"]),
                          ("let x = some A and P and some A | some A", ["P"]), ("P or P <=> P", ["P"]), ("not Q", ["P", "Q"]),
                          ("some A => P else P => P", ["P"])]:
        m = referee.Model("sig A {}\npred P { some A }\npred Q { P }\nfact F {\n" + body + "\n}")
        expect("polarity", body, sorted(m.unclear), unclear)


# ---------------------------------------------------------------- alloy-capped (stub Alloy)

CAPPED = os.path.join(ROOT, "alloy-capped")
STUB = """#!/bin/sh
case ${1-} in
  args) shift; printf '<%s>' "$@"; echo err >&2; exit 37 ;;
  cat) cat ;;
  die) kill -KILL $$ ;;
  cgroup) p=$(sed -n 's/^0:://p' /proc/self/cgroup); cat "/sys/fs/cgroup${p%/*}/memory.max" \\
          "/sys/fs/cgroup${p%/*}/cpu.max"; nice ;;
  hog) exec python3 -c 'b = [bytearray(1 << 20) for _ in range(400)]' ;;
  version) echo stub ;;
  *) echo "$@" >>"$0.log"; exit 1 ;;
esac
"""
WARNING = "alloy-capped: warning: no systemd user slice; the memory cap is not in force\n"


def script(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as f:
        f.write(text)
    os.chmod(path, 0o755)
    return path


def capped(*args, exe=CAPPED, stdin="", **env):
    full = {k: v for k, v in os.environ.items() if not k.startswith("ALLOY")}
    full.update(env)
    p = subprocess.run([exe, *args], capture_output=True, text=True, input=stdin, env=full, timeout=120)
    return p.returncode, p.stdout, p.stderr


def test_capped(out):
    stub = script(os.path.join(out, "real", "alloy"), STUB)
    nosystemd = os.path.join(out, "nosystemd")
    for name in ("systemctl", "systemd-run"):
        script(os.path.join(nosystemd, name), "#!/bin/sh\nexit 1\n")
    nosystemd += os.pathsep + os.environ["PATH"]
    args = ["args", "a b", "", "*", "$HOME", "${HOME}", "run$1", "$$", "%h", "x\ny", "--flag"]
    echoed = "".join(f"<{a}>" for a in args[1:])

    # without systemd: runs, one warning; strict: does not run
    fallback = {"ALLOY_BIN": stub, "PATH": nosystemd}
    expect("fallback", "arguments and status", capped(*args, **fallback), (37, echoed, WARNING + "err\n"))
    expect("fallback", "stdin", capped("cat", stdin="in", **fallback), (0, "in", WARNING))
    expect("fallback", "signal", capped("die", **fallback)[0], -signal.SIGKILL)
    code, so, se = capped(*args, ALLOY_CAPPED_STRICT="1", **fallback)
    expect("strict", "fails without running", (code, so, "ALLOY_CAPPED_STRICT" in se), (1, "", True))

    # recursion: installed on PATH as `alloy`, named by ALLOY_BIN, or copied
    link = os.path.join(out, "link", "alloy")
    os.makedirs(os.path.dirname(link))
    os.symlink(CAPPED, link)
    path = os.pathsep.join([os.path.dirname(link), os.path.dirname(stub), nosystemd])
    expect("recursion", "skips itself on PATH", capped(*args, exe=link, PATH=path), (37, echoed, WARNING + "err\n"))
    expect("recursion", "ALLOY_BIN is the wrapper", capped("args", ALLOY_BIN=link)[:2], (126, ""))
    with open(CAPPED) as f:
        copy = script(os.path.join(out, "copy", "alloy"), f.read())
    expect("recursion", "a copy", capped("args", ALLOY_BIN=copy, PATH=nosystemd)[:2], (126, ""))
    expect("wrapper", "no Alloy", capped("args", ALLOY_BIN="no-such-alloy")[:2], (127, ""))
    for name, bad in (("ALLOY_MEM_MAX", ("0", "1.5G", "lots", "G")), ("ALLOY_CPU_QUOTA", ("0%", "400", "%"))):
        for value in bad:
            expect("wrapper", f"{name}={value}", capped("args", **{"ALLOY_BIN": stub, name: value})[:2], (2, ""))

    # with systemd: silent, capped, and the kernel kills a run above the cap
    slice_ = f"alloytest{os.getpid()}.slice"
    real = {"ALLOY_BIN": stub, "ALLOY_SLICE": slice_, "ALLOY_MEM_MAX": "128M", "ALLOY_CPU_QUOTA": "100%"}
    try:
        if capped("version", ALLOY_CAPPED_STRICT="1", **real)[0] != 0:
            return "ok; cgroup cases skipped (no systemd user slice here)"
        expect("cgroup", "arguments and status", capped(*args, **real), (37, echoed, "err\n"))
        expect("cgroup", "stdin", capped("cat", stdin="in", **real), (0, "in", ""))
        expect("cgroup", "limits and niceness", capped("cgroup", **real),
               (0, f"{128 << 20}\n100000 100000\n19\n", ""))
        expect("cgroup", "killed above the cap", capped("hog", **real)[0], -signal.SIGKILL)
    finally:
        if shutil.which("systemctl"):
            for verb in ("stop", "revert"):
                subprocess.run(["systemctl", "--user", verb, slice_], capture_output=True)
    return "ok"


# ---------------------------------------------------------------- runner (stub Alloy)

HOG = """#!/bin/sh
[ "$1" = version ] && { echo stub; exit 0; }
echo "$@" >"$0.log"
python3 -c 'import time; b = bytearray(b"x") * (300 << 20); time.sleep(60)'
exit 0
"""


def test_runner(out):
    for cores, jobs, ok in [(32, 4, True), (32, 5, False), (8, 2, True), (8, 3, False), (1, 1, True), (1, 2, False)]:
        err, real = io.StringIO(), os.cpu_count
        try:
            os.cpu_count = lambda: cores
            with contextlib.redirect_stderr(err):
                code = referee.main([os.path.join(out, "missing.als"), "--out", out, "--jobs", str(jobs),
                                     "--alloy", "/no/alloy", "--quiet"])
        finally:
            os.cpu_count = real
        expect("runner", f"--jobs {jobs} on {cores} cores", (code, "--force" not in err.getvalue()), (2, ok))

    if not os.path.exists("/proc/self/stat"):
        return "ok; memory case skipped (no /proc here)"
    stub = script(os.path.join(out, "hog", "alloy"), HOG)  # the memory is in a child of the launcher
    r = referee.Runner(stub, "test", out, 50, "", 3, lambda msg: None, "some-solver")
    r.rss_limit = 150 << 20
    res = r.run("hog", "", [("run {}", ())])[0]
    expect("runner", "memory of a child process", (res["r"], "resident memory" in res["msg"]), ("aborted", True))
    with open(stub + ".log") as f:
        expect("runner", "--solver is passed on", "-s some-solver" in f.read(), True)
    plain = referee.Runner(stub, "test", out, 50, "", 3, lambda msg: None)
    expect("runner", "--solver is in the cache key", r.key("", "run {}", ()) != plain.key("", "run {}", ()), True)
    return "ok"


class Canned:
    """Stands in for referee.Runner: every command gets its usual result, except where told."""

    version, launched = "canned", 0

    def __init__(self, special):
        self.special, self.tags = special, []

    def run(self, tag, body, cmds):
        self.tags.append(tag)
        return [{"r": self.special.get(tag, "SAT" if c.startswith("run") else "UNSAT"), "msg": "told so"} for c, _ in cmds]


def judge(text, out, special, allow=()):
    """(exit code or ToolError text, report, runner) of the whole analysis on canned results."""
    path, runner = os.path.join(out, "allow.json"), Canned(special)
    plain = referee.Inventory.loads(referee.Model(text).inventory().dumps())  # only data reaches the referee
    with open(path, "w") as f:
        json.dump(list(allow), f)
    args = argparse.Namespace(jobs=1, out=out, only_assert=None, only_clause=None, skip_core=False, skip_kill=False,
                              skip_conjuncts=False, skip_selfcheck=False, skip_semantic=False, max_core=3, timeout=1,
                              solver=None)
    try:
        r = referee.Referee(plain, args, runner, "m.als", referee.load_allow(path))
        return r.run()[0], r.report(), runner
    except referee.ToolError as e:
        return str(e), None, runner


def test_canned(out):
    text = "sig A {}\nfact F {\nsome A\n}\nassert T { some A }\ncheck T for 2 expect 0\n"
    code, _, runner = judge(text, out, {"selfcheck": "uncompilable"})
    expect("canned", "a failed self-check stops the run",
           ("self-check failed" in str(code), runner.tags), (True, ["base", "no-facts", "selfcheck", "selfcheck-frozen"]))
    found = "unmeasured clause F#1 (line 3): its mutant does not compile"
    _, rep, _ = judge(text, out, {"del-F#1": "uncompilable"})
    expect("canned", "an uncompilable mutant is a finding", found in rep["findings"], True)
    _, rep, _ = judge(text, out, {"del-F#1": "uncompilable"}, [{"id": "F#1", "reason": "why not"}])
    expect("canned", "which can be allowed", (found in rep["findings"], rep["allowed"]["clauses"]),
           (False, [{"what": "F#1", "entry": "F#1", "reason": "why not"}]))
    for bad in ({"id": "F#1"}, {"id": "F#1", "reason": " "}, {"pattern": ".*", "reason": "r"}, {"reason": "r"},
                {"pattern": "(", "reason": "r"}, {"assert": "T", "reason": "r"}, {"id": "F#1", "flag": "x", "reason": "r"},
                {"id": "F#1", "pattern": "x", "reason": "r"}, {"pattern": "", "reason": "r"}):
        expect("canned", f"refused allow entry {bad}", "--allow" in str(judge(text, out, {}, [bad])[0]), True)
    return "ok"


# ---------------------------------------------------------------- output on tmpfs (stub Alloy)


def test_tmpfs(out):
    expect("tmpfs", "test directory is on disk", referee.ram_mount(out), None)
    shm = "/dev/shm"
    if not (os.access(shm, os.W_OK) and referee.ram_mount(shm)):
        return "skipped (no RAM-backed /dev/shm here)"
    stub = script(os.path.join(out, "tmpfs", "alloy"), STUB)
    with tempfile.TemporaryDirectory(dir=shm) as d:
        target = os.path.join(d, "out")
        cmd = [sys.executable, os.path.join(ROOT, "referee.py"), os.path.join(MODELS, "restate_single.als"),
               "--out", target, "--alloy", stub]
        p = subprocess.run(cmd, capture_output=True, text=True)
        expect("tmpfs", "refused", (p.returncode, p.stdout), (2, ""))
        expect("tmpfs", "names the mount", referee.ram_mount(shm) in p.stderr, True)
        expect("tmpfs", "nothing written", (os.path.exists(target), os.path.exists(stub + ".log")), (False, False))
        subprocess.run(cmd + ["--allow-tmpfs"], capture_output=True, text=True)
        expect("tmpfs", "--allow-tmpfs runs Alloy", os.path.exists(stub + ".log"), True)
    return "ok"


# ---------------------------------------------------------------- toy models (Alloy)


def ids(rep, status):
    return [c["id"] for c in rep["clauses"] if c["status"] == status]


def core(rep, name):
    a = next(a for a in rep["asserts"] if a["id"] == name)
    return a, [c["id"] for c in (a["core"] or {}).get("clauses") or []]


def case_restate_single(code, rep):
    a, c = core(rep, "A")
    expect("restate_single", "exit code", code, 1)
    expect("restate_single", "core", c, ["G#1"])
    expect("restate_single", "flags", a["flags"], ["core-size<=3", "core-restates-assert", "assert-implies-core"])
    expect("restate_single", "dead", rep["dead_clauses"], [])


def case_restate_four(code, rep):
    a, c = core(rep, "A")
    expect("restate_four", "exit code", code, 1)
    expect("restate_four", "core", c, ["G#1", "G#2", "G#3", "G#4"])
    expect("restate_four", "restating", [x["restates"] for x in a["core"]["clauses"]], ["verbatim"] * 4)
    expect("restate_four", "flags", a["flags"], ["core-restates-assert", "assert-implies-core"])
    expect("restate_four", "dead", rep["dead_clauses"], [])


def case_restate_pred(code, rep):
    a, c = core(rep, "A")
    expect("restate_pred", "exit code", code, 1)
    expect("restate_pred", "core", c, ["P#1", "P#2", "P#3", "P#4", "G#1"])
    expect("restate_pred", "assert frozen", a["core"]["frozen_assert"], True)
    expect("restate_pred", "flags", a["flags"], ["core-restates-assert", "assert-implies-core"])
    expect("restate_pred", "shared vocabulary", a["vocabulary"]["shared_direct"], ["P"])
    k = next(x for x in rep["clauses"] if x["id"] == "P#1")["kills"]["A"]
    expect("restate_pred", "P#1 kill", k, {"side": "both", "delete": "UNSAT", "mechanism_only": "SAT"})
    expect("restate_pred", "dead", rep["dead_clauses"], [])


def case_honest_mutex(code, rep):
    a, c = core(rep, "Mutex")
    expect("honest_mutex", "exit code", code, 0)
    expect("honest_mutex", "findings", rep["findings"], [])
    expect("honest_mutex", "all clauses critical", ids(rep, "critical"), [x["id"] for x in rep["clauses"]])
    expect("honest_mutex", "core is the whole mechanism", c, [x["id"] for x in rep["clauses"]])
    expect("honest_mutex", "transition clauses in core",
           sum(1 for x in a["core"]["clauses"] if x["kind"] == "transition"), 9)
    expect("honest_mutex", "no-facts", a["no_facts"], "SAT")
    expect("honest_mutex", "self-check", rep["splitter_selfcheck"]["status"], "ok")
    expect("honest_mutex", "inconclusive", rep["inconclusive"], [])


def case_redundant_guard(code, rep):
    expect("redundant_guard", "exit code", code, 1)
    expect("redundant_guard", "dead", rep["dead_clauses"], ["Enter#1"])
    expect("redundant_guard", "findings", rep["findings"], ["dead clause Enter#1 (line 17)"])
    expect("redundant_guard", "critical", len(ids(rep, "critical")), 12)


def case_redundant_guard_allowed(code, rep):
    expect("redundant_guard+allow", "exit code", code, 0)
    expect("redundant_guard+allow", "still listed", rep["dead_clauses"], ["Enter#1"])
    expect("redundant_guard+allow", "marked",
           next(x for x in rep["clauses"] if x["id"] == "Enter#1").get("allowed"), "kept as documentation")


def case_redundant_guard_stale(code, rep):
    expect("redundant_guard+stale", "exit code", code, 1)
    expect("redundant_guard+stale", "stale", rep["stale_allow_entries"], ["Enter#2", "Nowhere#9"])


def case_holds_without_facts(code, rep):
    a, c = core(rep, "T")
    expect("holds_without_facts", "exit code", code, 1)
    expect("holds_without_facts", "no-facts", a["no_facts"], "UNSAT")
    expect("holds_without_facts", "flags", a["flags"], ["holds-without-facts", "core-empty"])
    expect("holds_without_facts", "dead", rep["dead_clauses"], ["Unrelated#1"])


def case_unused_pred(code, rep):
    expect("unused_pred", "exit code", code, 1)
    expect("unused_pred", "findings", rep["findings"], ["unused predicate Orphan (line 6)"])
    expect("unused_pred", "unused", rep["unused_clauses"], ["Orphan#1", "Orphan#2"])
    expect("unused_pred", "dead", rep["dead_clauses"], [])
    expect("unused_pred", "critical", ids(rep, "critical"), ["Acyclic#1", "F#1"])


def case_shared_premise(code, rep):
    a, c = core(rep, "NoSelfLoop")
    kills = {x["id"]: x["kills"]["NoSelfLoop"] for x in rep["clauses"]}
    expect("shared_premise", "exit code", code, 1)
    expect("shared_premise", "Step#1 kill", kills["Step#1"],
           {"side": "both", "delete": "SAT", "mechanism_only": "UNSAT"})
    expect("shared_premise", "critical", ids(rep, "critical"), ["Step#1"])
    expect("shared_premise", "dead", rep["dead_clauses"], ["Step#2", "F#1"])
    expect("shared_premise", "flags", a["flags"], ["holds-without-facts", "core-empty"])
    expect("shared_premise", "shared vocabulary", a["vocabulary"]["shared_with_facts"], ["Step"])


def conjuncts(rep, name):
    a = next(a for a in rep["asserts"] if a["id"] == name)
    return a, a["conjuncts"]


def real_core(cj):
    return [x["id"] for x in cj["core"]["clauses"] if not x["wrapper"]]


def case_conjunct_restated(code, rep):
    a, cjs = conjuncts(rep, "Safe")
    expect("conjunct_restated", "exit code", code, 1)
    expect("conjunct_restated", "whole-assert flags", a["flags"], ["core-partly-restates-assert: 1 of 12 clauses"])
    expect("conjunct_restated", "whole-assert core size", a["core"]["size"], 12)
    expect("conjunct_restated", "conjunct lines", [cj["lines"] for cj in cjs], [[45, 45], [46, 46], [47, 47]])
    expect("conjunct_restated", "conjunct base", [cj["base"] for cj in cjs], ["UNSAT"] * 3)
    expect("conjunct_restated", "conjunct flags", [cj["flags"] for cj in cjs],
           [[], [], ["conjunct-core-size<=3", "conjunct-core-restates-assert", "conjunct-implies-core"]])
    expect("conjunct_restated", "restated conjunct core", real_core(cjs[2]), ["AuditBound#1"])
    expect("conjunct_restated", "honest conjunct cores are larger",
           [cj["core"]["size"] > 3 for cj in cjs[:2]], [True, True])
    expect("conjunct_restated", "findings", rep["findings"], [
        "assert Safe: core-partly-restates-assert: 1 of 12 clauses",
        "assert Safe: conjunct 3 (lines 47-47): conjunct-core-size<=3",
        "assert Safe: conjunct 3 (lines 47-47): conjunct-core-restates-assert",
        "assert Safe: conjunct 3 (lines 47-47): conjunct-implies-core"])


def case_inlined_copy(code, rep):
    a, cjs = conjuncts(rep, "Sound")
    expect("inlined_copy", "exit code", code, 1)
    expect("inlined_copy", "whole-assert flags", a["flags"], ["core-partly-restates-assert: 1 of 3 clauses"])
    expect("inlined_copy", "conjunct flags", [cj["flags"] for cj in cjs],
           [["conjunct-core-size<=1", "conjunct-core-restates-assert", "conjunct-implies-core"], []])
    expect("inlined_copy", "copied conjunct core", real_core(cjs[0]), ["Gate#1"])
    expect("inlined_copy", "not token-verbatim, still recognised",
           [x["restates"] for x in cjs[0]["core"]["clauses"] if not x["wrapper"]], ["alpha-equivalent"])
    expect("inlined_copy", "wrapper clause is not counted",
           [(x["id"], x["wrapper"]) for x in cjs[0]["core"]["clauses"]], [("Gate#1", False), ("Accepted#1", True)])
    expect("inlined_copy", "honest conjunct core", real_core(cjs[1]), ["Gate#2", "Gate#3"])
    expect("inlined_copy", "dead", rep["dead_clauses"], [])


def case_mutual_redundancy(code, rep):
    a, c = core(rep, "NoSelfLoop")
    by = {x["id"]: x for x in rep["clauses"]}
    expect("mutual_redundancy", "exit code", code, 1)
    expect("mutual_redundancy", "dead", rep["dead_clauses"], ["Shape#1", "Shape#2"])
    expect("mutual_redundancy", "core", c, ["Shape#2"])
    expect("mutual_redundancy", "marked redundant", by["Shape#2"].get("redundant"), {"NoSelfLoop": ["Shape#1"]})
    expect("mutual_redundancy", "not in a core, not marked", by["Shape#1"].get("redundant"), None)


def results(rep):
    return [(c["id"], c["base"]) for c in rep["commands"]]


def case_scope_comment(code, rep):
    expect("scope_comment", "results", results(rep), [("AtMostTwo", "SAT"), ("Many", "SAT")])
    expect("scope_comment", "findings", rep["findings"],
           ["command AtMostTwo: check has a counterexample in the base model"])


def case_sequence(code, rep):
    expect("sequence", "exit code", code, 1)
    expect("sequence", "self-check", rep["splitter_selfcheck"]["status"], "ok")
    if "tree" in reading:  # every operand is a clause; those after a `;` speak of the next state
        expect("sequence", "clauses", [(x["id"], x["kind"]) for x in rep["clauses"]], [
            ("F#1", "static"), ("F#2", "transition"), ("F#3", "transition"), ("F#4", "temporal"), ("F#5", "transition"),
            ("F#6", "transition"), ("F#7", "static"), ("F#8", "static"), ("F#9", "transition")])
        expect("sequence", "critical", ids(rep, "critical"), ["F#4"])
        for name, want in (("A", ["F#1", "F#3"]), ("Order", ["F#4"])):
            expect("sequence", f"core of {name}", core(rep, name)[1], want)
        return
    expect("sequence", "clauses", [(x["id"], x["kind"], x["status"]) for x in rep["clauses"]],
           [("F#1", "transition", "critical"), ("F#2", "transition", "critical"), ("F#3", "transition", "dead")])
    for name, want in (("A", ["F#1"]), ("Order", ["F#2"])):
        a, c = core(rep, name)
        expect("sequence", f"core of {name}", c, want)
        expect("sequence", f"flags of {name}", a["flags"], ["core-size<=3"])


def case_line_breaks(code, rep):
    expect("line_breaks", "self-check", rep["splitter_selfcheck"]["status"], "ok")
    expect("line_breaks", "uncompilable", rep["uncompilable_clauses"], [])
    expect("line_breaks", "clauses", [(x["lines"], x["status"]) for x in rep["clauses"]],
           [([9, 10], "critical"), ([11, 12], "dead"), ([14, 19], "dead"), ([20, 20], "dead"), ([21, 21], "critical")])


def case_glued_line(code, rep):
    if "tree" in reading:  # two clauses, and nothing to stop for
        expect("glued_line", "exit code", code, 1)
        expect("glued_line", "self-check", rep["splitter_selfcheck"]["status"], "ok")
        expect("glued_line", "clauses", [(x["id"], x["status"]) for x in rep["clauses"]], [("F#1", "critical"), ("F#2", "dead")])
        return
    expect("glued_line", "exit code", code, 2)
    expect("glued_line", "self-check", rep["splitter_selfcheck"]["status"], "failed")
    expect("glued_line", "names the line", any("line 4 of the model" in x for x in rep["splitter_selfcheck"]["differences"]), True)
    expect("glued_line", "stops there", rep["phases_done"], ["base", "no-facts", "selfcheck"])


def semantic(x):
    t = x["core"]["semantic"]
    return t["implied"], t["testable"], t["statements"]


def case_partitioned(code, rep):
    a, c = core(rep, "Disguised")
    expect("partitioned", "exit code", code, 1)
    expect("partitioned", "no text in common", {x["restates"] for x in a["core"]["clauses"]}, {"no"})
    expect("partitioned", "statements", semantic(a), (4, 4, 4))
    expect("partitioned", "flags", a["flags"], ["assert-implies-core"])


def case_partitioned_mixed(code, rep):
    a, cjs = conjuncts(rep, "Mixed")
    expect("partitioned_mixed", "core without the clause nobody needs",
           [x["id"] for x in a["core"]["clauses"]], ["sig:Tagged#1", "Empty#1", "Empty#2", "Empty#3", "Partitioned#1", "Order#1"])
    expect("partitioned_mixed", "whole assert", (semantic(a), a["flags"]), ((1, 2, 3), []))
    expect("partitioned_mixed", "hidden restatement", (semantic(cjs[0]), cjs[0]["flags"]),
           ((1, 1, 1), ["conjunct-core-size<=3", "conjunct-implies-core"]))
    expect("partitioned_mixed", "honest conjunct", (semantic(cjs[1]), "conjunct-implies-core" in cjs[1]["flags"]),
           ((0, 1, 1), False))
    expect("partitioned_mixed", "sig fact is not testable", semantic(cjs[2]), (0, 0, 1))


def case_swapped(code, rep):
    a, c = core(rep, "Swapped")
    expect("swapped", "core", [(x["id"], x["restates"]) for x in a["core"]["clauses"]],
           [("F#1", "alpha-equivalent"), ("F#2", "alpha-equivalent")])
    expect("swapped", "flags", a["flags"], ["core-size<=3", "core-restates-assert", "assert-implies-core"])


ALLOW_ALL = [
    {"id": "Orphan", "reason": "r1"}, {"id": "Scenario", "reason": "r2"},
    {"pattern": r"World \. lastStep ' = \w+", "reason": "trace label"},
    {"id": "GoStep#1", "reason": "r3", "text": "World.on' = World"}, {"id": "StopStep#1", "reason": "r4"},
    {"id": "Trace#2", "reason": "r8"},
    {"assert": "StartsOff", "flag": "core-size<=3", "reason": "narrow lemma"},
    {"assert": "StartsOff", "flag": "core-restates-assert", "reason": "r5"},
    {"assert": "StartsOff", "flag": "core-has-no-transition-clause", "reason": "r6"},
    {"assert": "StartsOff", "flag": "assert-implies-core", "reason": "r7"}]
ALLOW_ALL_STALE = ALLOW_ALL[:-1] + [{"assert": "StartsOff", "flag": "core-empty", "reason": "r"},
                                    {"assert": "Nobody", "flag": "core-empty", "reason": "r"},
                                    {"pattern": "World \\. nothing .*", "reason": "r"}]


def case_allow_none(code, rep):
    expect("allow_none", "exit code", code, 1)
    expect("allow_none", "findings", rep["findings"], [
        "dead clause GoStep#1 (line 8)", "dead clause GoStep#2 (line 9)",
        "dead clause StopStep#1 (line 12)", "dead clause StopStep#2 (line 13)", "dead clause Trace#2 (line 20)",
        "unused predicate Orphan (line 15)", "run-only predicate Scenario (line 16)",
        "assert StartsOff: core-size<=3", "assert StartsOff: core-restates-assert",
        "assert StartsOff: assert-implies-core", "assert StartsOff: core-has-no-transition-clause"])


def case_allow_all(code, rep):
    expect("allow_all", "exit code", (code, rep["findings"]), (0, []))
    expect("allow_all", "clauses", [x["what"] for x in rep["allowed"]["clauses"]],
           ["GoStep#1", "StopStep#1", "Trace#2", "Orphan", "Scenario"])
    expect("allow_all", "patterns", [(x["what"], x["reason"]) for x in rep["allowed"]["patterns"]],
           [("GoStep#2", "trace label"), ("StopStep#2", "trace label")])
    expect("allow_all", "flags", [x["reason"] for x in rep["allowed"]["flags"]], ["narrow lemma", "r5", "r7", "r6"])
    expect("allow_all", "still listed", rep["dead_clauses"],
           ["GoStep#1", "GoStep#2", "StopStep#1", "StopStep#2", "Trace#2"])


def case_allow_stale(code, rep):
    expect("allow_stale", "findings", rep["findings"], [
        "stale allow entry StartsOff: core-empty", "stale allow entry Nobody: core-empty",
        "stale allow entry World \\. nothing .*", "assert StartsOff: assert-implies-core"])


def case_frozen_names(code, rep):
    a, c = core(rep, "A")
    everything = ["valid#1", "next#1", "held#1", "held@L18#1", "F#1", "F#2", "F#3", "F#4"]
    expect("frozen_names", "self-check", rep["splitter_selfcheck"], {"status": "ok", "differences": []})
    expect("frozen_names", "uncompilable", rep["uncompilable_clauses"], [])
    expect("frozen_names", "critical", ids(rep, "critical"), everything)
    expect("frozen_names", "core", c, everything)
    expect("frozen_names", "only the mechanism side needs a predicate the assert shares",
           {x["id"]: x["kills"]["A"]["mechanism_only"] for x in rep["clauses"][:4]},
           dict.fromkeys(everything[:4], "SAT"))


def kept(rep, name):
    a = next(a for a in rep["asserts"] if a["id"] == name)
    return [(x["id"], x.get("kept")) for x in a["core"]["clauses"]]


def case_biconditional(code, rep):
    expect("biconditional", "core of Safety", kept(rep, "Safety"),
           [("gateOk#1", None), ("gateSigned#1", None), ("Mechanism#1", None)])
    expect("biconditional", "core of Liveness", kept(rep, "Liveness"),
           [("gateOk#1", "falsify-flips"), ("gateSigned#1", "falsify-flips"), ("Mechanism#1", None)])


def case_either_gate(code, rep):
    expect("either_gate", "core", kept(rep, "Admit"), [("owned#1", "falsify-flips"), ("Mechanism#1", None)])


def case_late_flip(code, rep):
    expect("late_flip", "core", kept(rep, "Admit"),
           [("signed#1", "falsify-flips"), ("Direct#1", None), ("Direct#2", None)])


def case_mixed_static(code, rep):
    for name, temporal, flags in (("Acyclic", False, ["core-size<=3", "assert-implies-core"]),
                                  ("SeenIsOn", True, ["core-size<=3", "core-has-no-transition-clause"])):
        a, _ = core(rep, name)
        expect("mixed_static", f"{name} is temporal", a["temporal"], temporal)
        expect("mixed_static", f"flags of {name}", a["flags"], flags)


def case_macro(code, rep):
    """A mutant without the last use of a macro is no failed tree check."""
    expect("macro", "exit code", code, 1)
    expect("macro", "clauses", [(x["id"], x["status"]) for x in rep["clauses"]], [("F#1", "critical")])


def case_nested_block(code, rep):
    a, c = core(rep, "AinE")
    expect("nested_block", "exit code", code, 0)
    expect("nested_block", "core", (c, a["core"]["size"]), (["Chain#1", "Chain#2", "Chain#3", "Chain#4"], 4))


def case_does_not_compile(code, rep):
    expect("does_not_compile", "exit code", code, 2)


def case_timeout(code, rep):
    expect("timeout", "exit code", code, 3)
    expect("timeout", "base result", [c["base"] for c in rep["commands"]], ["timeout"])
    expect("timeout", "nothing judged", (rep["dead_clauses"], rep["findings"]),
           ([], ["unused predicate Orphan (line 6)"]))  # known without the solver


ALLOW_OK = [{"id": "Enter#1", "reason": "kept as documentation", "text": "World.pc[p] = Idle"}]
ALLOW_STALE = [{"id": "Enter#2", "reason": "not dead at all"}, {"id": "Nowhere#9", "reason": "no such clause"}]

# (name, model, extra arguments, allow list, checker); cases sharing a model reuse its cache
CASES = [
    ("restate_single", "restate_single.als", [], None, case_restate_single),
    ("restate_four", "restate_four.als", [], None, case_restate_four),
    ("restate_pred", "restate_pred.als", [], None, case_restate_pred),
    ("honest_mutex", "honest_mutex.als", [], None, case_honest_mutex),
    ("redundant_guard", "redundant_guard.als", ["--skip-core"], None, case_redundant_guard),
    ("redundant_guard_allowed", "redundant_guard.als", ["--skip-core"], ALLOW_OK, case_redundant_guard_allowed),
    ("redundant_guard_stale", "redundant_guard.als", ["--skip-core"], ALLOW_STALE, case_redundant_guard_stale),
    ("holds_without_facts", "holds_without_facts.als", [], None, case_holds_without_facts),
    ("unused_pred", "unused_pred.als", ["--skip-core"], None, case_unused_pred),
    ("shared_premise", "shared_premise.als", [], None, case_shared_premise),
    ("conjunct_restated", "conjunct_restated.als", [], None, case_conjunct_restated),
    ("inlined_copy", "inlined_copy.als", ["--max-core", "1"], None, case_inlined_copy),
    ("mutual_redundancy", "mutual_redundancy.als", [], None, case_mutual_redundancy),
    ("scope_comment", "scope_comment.als", [], None, case_scope_comment),
    ("sequence", "sequence.als", [], None, case_sequence),
    ("line_breaks", "line_breaks.als", ["--skip-core"], None, case_line_breaks),
    ("glued_line", "glued_line.als", [], None, case_glued_line),
    ("partitioned", "partitioned.als", [], None, case_partitioned),
    ("partitioned_mixed", "partitioned_mixed.als", ["--skip-kill"], None, case_partitioned_mixed),
    ("swapped", "swapped.als", [], None, case_swapped),
    ("allow_none", "allow_all.als", [], None, case_allow_none),
    ("allow_all", "allow_all.als", [], ALLOW_ALL, case_allow_all),
    ("allow_stale", "allow_all.als", [], ALLOW_ALL_STALE, case_allow_stale),
    ("frozen_names", "frozen_names.als", ["--skip-conjuncts"], None, case_frozen_names),
    ("biconditional", "biconditional.als", [], None, case_biconditional),
    ("either_gate", "either_gate.als", [], None, case_either_gate),
    ("late_flip", "late_flip.als", ["--skip-kill"], None, case_late_flip),  # no hints from the kill matrix
    ("mixed_static", "mixed_static.als", [], None, case_mixed_static),
    ("macro", "macro.als", [], None, case_macro),
    ("nested_block", "nested_block.als", [], None, case_nested_block),
    ("does_not_compile", "does_not_compile.als", [], None, case_does_not_compile),
    ("timeout", "unused_pred.als", ["--timeout", "0", "--only-clause", "^$"], None, case_timeout),
]


BASE_ONLY = ["--skip-core", "--skip-kill", "--skip-conjuncts", "--skip-selfcheck"]


reading = []  # ["--reader", NAME] for every run of the referee, or nothing


def run_referee(model, out, extra, alloy):
    """(exit code, report or None, stderr)"""
    cmd = [sys.executable, os.path.join(ROOT, "referee.py"), model, "--out", out,
           "--jobs", "1", "--heap-gb", "1", "--quiet"]
    cmd += [] if "--timeout" in extra else ["--timeout", "900"]
    cmd += extra + reading + (["--alloy", alloy] if alloy else [])
    rep_path = os.path.join(out, "report.json")
    if os.path.exists(rep_path):
        os.remove(rep_path)
    p, rep = subprocess.run(cmd, capture_output=True, text=True), None
    if os.path.exists(rep_path):
        with open(rep_path) as f:
            rep = json.load(f)
    return p.returncode, rep, p.stderr


def test_direct(out, alloy):
    """Alloy on the unmodified file is the ground truth for the referee's base results."""
    for name in sorted(f for f in os.listdir(MODELS) if f.endswith(".als")):
        model, d = os.path.join(MODELS, name), os.path.join(out, name[:-4])
        os.makedirs(d, exist_ok=True)
        p = subprocess.run([referee.find_alloy(alloy)[0], "exec", "-f", "-t", "none", "-o", os.path.join(d, "direct"),
                            model], capture_output=True, text=True)
        want = None
        if p.returncode == 0:
            with open(os.path.join(d, "direct", "receipt.json")) as f:
                cmds = list(json.load(f)["commands"].values())
            want = ["SAT" if c.get("solution") else "UNSAT" for c in cmds]
            if name == "precedence.als":
                expect("direct", name, want, ["SAT" if c.get("expects") == 1 else "UNSAT" for c in cmds])
        code, rep, _ = run_referee(model, d, BASE_ONLY, alloy)
        expect("direct", name, [r for _, r in results(rep)] if rep else None, want)
        expect("direct", f"{name} compiles", code != 2, want is not None)


def test_opened(out, alloy):
    """An edit of an opened module must not be answered from the cache."""
    model, lib, seen = os.path.join(out, "m.als"), os.path.join(out, "lib", "rule.als"), []
    script(model, "open lib/rule\nsig N { s: lone N }\nfact { rule[s] }\ncheck NoLoop { no iden & s } for 3\n")
    for body in ("no iden & r", "some r or no r"):
        script(lib, f"module lib/rule\npred rule[r: univ -> univ] {{ {body} }}\n")
        _, rep, _ = run_referee(model, os.path.join(out, "out"), BASE_ONLY, alloy)
        seen.append((results(rep), rep["model_sha256"]))
    expect("opened", "results", [r for r, _ in seen], [[("NoLoop", "UNSAT")], [("NoLoop", "SAT")]])
    expect("opened", "model hash changes", seen[0][1] != seen[1][1], True)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--alloy", help="Alloy CLI; default as in referee.py")
    ap.add_argument("--out", help="keep outputs in this directory (default: a temporary one)")
    ap.add_argument("--only", help="run only the case with this name")
    ap.add_argument("--no-alloy", action="store_true", help="run only the tests that need no Alloy")
    ap.add_argument("--reader", choices=("text", "tree"), help="how the referee reads the models (default: its own default)")
    args = ap.parse_args()
    reading.extend(["--reader", args.reader] if args.reader else [])
    base = os.environ.get("TMPDIR") or os.path.join(HERE, "out")
    if args.out:
        out = os.path.abspath(args.out)
        os.makedirs(out, exist_ok=True)
    else:
        os.makedirs(base, exist_ok=True)
        out = tempfile.mkdtemp(prefix="alloy-referee-tests-", dir=base)
    try:
        ram = referee.ram_mount(out)
        if ram:
            print(f"{out} is on {ram}; set TMPDIR or --out to a directory on disk", file=sys.stderr)
            return 1
        test_splitter()
        test_syntax()
        print(f"splitter: {'FAIL' if failures else 'ok'}", flush=True)
        for name, test in (("alloy-capped", test_capped), ("runner", test_runner), ("canned", test_canned),
                           ("tmpfs", test_tmpfs)):
            if args.only and args.only != name:
                continue
            before = len(failures)
            with tempfile.TemporaryDirectory(dir=out) as d:
                note = test(d)
            print(f"{name}: {'FAIL' if len(failures) > before else note}", flush=True)
        for name, model, extra, allow, check in [] if args.no_alloy else CASES:
            if args.only and args.only != name:
                continue
            d = os.path.join(out, name if name == "timeout" else model[:-4])
            os.makedirs(d, exist_ok=True)
            if allow is not None:
                with open(os.path.join(d, "allow.json"), "w") as f:
                    json.dump(allow, f)
                extra = extra + ["--allow", os.path.join(d, "allow.json")]
            before = len(failures)
            code, rep, err = run_referee(os.path.join(MODELS, model), d, extra, args.alloy)
            try:
                check(code, rep)
            except Exception as e:  # a missing report or key is a failure, not a crash
                failures.append(f"{name}: {type(e).__name__}: {e}; exit {code}; {err.strip()[-300:]}")
            print(f"{name}: {'FAIL' if len(failures) > before else 'ok'}", flush=True)
        for name, test, d in [] if args.no_alloy else [("opened", test_opened, os.path.join(out, "opened")),
                                                       ("direct", test_direct, out)]:
            if args.only and args.only != name:
                continue
            before = len(failures)
            try:
                test(d, args.alloy)
            except Exception as e:
                failures.append(f"{name}: {type(e).__name__}: {e}")
            print(f"{name}: {'FAIL' if len(failures) > before else 'ok'}", flush=True)
    finally:
        if not args.out:
            shutil.rmtree(out, ignore_errors=True)
    for f in failures:
        print("FAIL " + f)
    print(f"{len(failures)} failure(s)")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
