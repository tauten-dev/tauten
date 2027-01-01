#!/usr/bin/env python3
"""Tests for alloy-referee: the splitter, alloy-capped and the tmpfs check (no Alloy needed),
then toy models with a known verdict.

Usage: run_tests.py [--alloy PATH] [--out DIR] [--only NAME] [--no-alloy]

Outputs go to a temporary directory under $TMPDIR, or under tests/out when it is not set.
Runs one Alloy process at a time.  Exits 0 when every expectation holds, 1 otherwise.
"""
import argparse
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
    # every mutant keeps the line count, and the command-free body keeps every offset
    body = m.body0()
    expect("splitter", "body length", len(body), len(m.text))
    for c in m.clauses:
        mut = m.mutate(body, [(c["a"], c["b"], referee.TRUE)])
        expect("splitter", f"line count after deleting {c['id']}", mut.count("\n"), m.text.count("\n"))
    for bad in ("sig A { ", "fact { some A ) }", "sig A {}\ncheck Missing for 3"):
        try:
            referee.Model(bad)
            failures.append(f"splitter: no parse error for {bad!r}")
        except referee.ParseError:
            pass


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
    expect("restate_single", "flags", a["flags"], ["core-size<=3", "core-restates-assert"])
    expect("restate_single", "dead", rep["dead_clauses"], [])


def case_restate_four(code, rep):
    a, c = core(rep, "A")
    expect("restate_four", "exit code", code, 1)
    expect("restate_four", "core", c, ["G#1", "G#2", "G#3", "G#4"])
    expect("restate_four", "restating", [x["restates"] for x in a["core"]["clauses"]], ["verbatim"] * 4)
    expect("restate_four", "flags", a["flags"], ["core-restates-assert"])
    expect("restate_four", "dead", rep["dead_clauses"], [])


def case_restate_pred(code, rep):
    a, c = core(rep, "A")
    expect("restate_pred", "exit code", code, 1)
    expect("restate_pred", "core", c, ["P#1", "P#2", "P#3", "P#4", "G#1"])
    expect("restate_pred", "assert frozen", a["core"]["frozen_assert"], True)
    expect("restate_pred", "flags", a["flags"], ["core-restates-assert"])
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
    expect("unused_pred", "exit code", code, 0)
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
    expect("conjunct_restated", "whole-assert flags", a["flags"], [])
    expect("conjunct_restated", "whole-assert core size", a["core"]["size"], 12)
    expect("conjunct_restated", "conjunct lines", [cj["lines"] for cj in cjs], [[45, 45], [46, 46], [47, 47]])
    expect("conjunct_restated", "conjunct base", [cj["base"] for cj in cjs], ["UNSAT"] * 3)
    expect("conjunct_restated", "conjunct flags", [cj["flags"] for cj in cjs],
           [[], [], ["conjunct-core-size<=3", "conjunct-core-restates-assert"]])
    expect("conjunct_restated", "restated conjunct core", real_core(cjs[2]), ["AuditBound#1"])
    expect("conjunct_restated", "honest conjunct cores are larger",
           [cj["core"]["size"] > 3 for cj in cjs[:2]], [True, True])
    expect("conjunct_restated", "findings", rep["findings"], [
        "assert Safe: conjunct 3 (lines 47-47): conjunct-core-size<=3",
        "assert Safe: conjunct 3 (lines 47-47): conjunct-core-restates-assert"])


def case_inlined_copy(code, rep):
    a, cjs = conjuncts(rep, "Sound")
    expect("inlined_copy", "exit code", code, 1)
    expect("inlined_copy", "whole-assert flags", a["flags"], [])
    expect("inlined_copy", "conjunct flags", [cj["flags"] for cj in cjs],
           [["conjunct-core-size<=1", "conjunct-core-restates-assert"], []])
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


def case_does_not_compile(code, rep):
    expect("does_not_compile", "exit code", code, 2)


def case_timeout(code, rep):
    expect("timeout", "exit code", code, 3)
    expect("timeout", "base result", [c["base"] for c in rep["commands"]], ["timeout"])
    expect("timeout", "nothing judged", (rep["dead_clauses"], rep["findings"]), ([], []))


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
    ("does_not_compile", "does_not_compile.als", [], None, case_does_not_compile),
    ("timeout", "unused_pred.als", ["--timeout", "0", "--only-clause", "^$"], None, case_timeout),
]


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--alloy", help="Alloy CLI; default as in referee.py")
    ap.add_argument("--out", help="keep outputs in this directory (default: a temporary one)")
    ap.add_argument("--only", help="run only the case with this name")
    ap.add_argument("--no-alloy", action="store_true", help="run only the tests that need no Alloy")
    args = ap.parse_args()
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
        print(f"splitter: {'FAIL' if failures else 'ok'}", flush=True)
        for name, test in (("alloy-capped", test_capped), ("tmpfs", test_tmpfs)):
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
            cmd = [sys.executable, os.path.join(ROOT, "referee.py"), os.path.join(MODELS, model), "--out", d,
                   "--jobs", "1", "--heap-gb", "1", "--quiet"]
            cmd += [] if "--timeout" in extra else ["--timeout", "900"]
            cmd += extra + (["--alloy", args.alloy] if args.alloy else [])
            if allow is not None:
                with open(os.path.join(d, "allow.json"), "w") as f:
                    json.dump(allow, f)
                cmd += ["--allow", os.path.join(d, "allow.json")]
            rep_path = os.path.join(d, "report.json")
            if os.path.exists(rep_path):
                os.remove(rep_path)
            before = len(failures)
            p = subprocess.run(cmd, capture_output=True, text=True)
            rep = None
            if os.path.exists(rep_path):
                with open(rep_path) as f:
                    rep = json.load(f)
            try:
                check(p.returncode, rep)
            except Exception as e:  # a missing report or key is a failure, not a crash
                failures.append(f"{name}: {type(e).__name__}: {e}; exit {p.returncode}; {p.stderr.strip()[-300:]}")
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
