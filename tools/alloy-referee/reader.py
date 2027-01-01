#!/usr/bin/env python3
"""Read Alloy models with Alloy's own parser: find the JAR and a Java runtime, run AlsTree.java.

Usage: reader.py read MODEL.als... [--pretty] [--alloy PATH] [--alloy-jar FILE] [--java PATH] [--unpinned-alloy]
       reader.py build [--docker] [--to DIR] [--alloy PATH] [--alloy-jar FILE] [--java PATH] [--unpinned-alloy]

`read` prints the tree file of each model (schema tauten.alloy-tree/1, see README.md).
`build` compiles AlsTree.java. With a JDK 17 or later at hand `read` does that by itself once.

Exit codes: 0 done, 1 a model that Alloy refuses, 2 something is missing, unlisted or broken.
"""
import argparse
import contextlib
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading

import jvm

HERE = os.path.dirname(os.path.abspath(__file__))
SOURCE = os.path.join(HERE, "AlsTree.java")
PINS = os.path.join(HERE, "alloy-pin.json")
CAPPED = os.path.join(HERE, "alloy-capped")
JVM = os.path.join(HERE, "jvm.py")
BUILD = os.path.join(HERE, "build")  # ignored by git
SCHEMA = "tauten.alloy-tree/1"
JAR = "org.alloytools.alloy.dist.jar"
JDK_IMAGE = "eclipse-temurin:17-jdk@sha256:1d0ac6d98a063ae0e3971141faa815077dbf7a76aff7759fd1123d7256307ca9"


class ReaderError(Exception):
    """Something the reader needs is missing or not what it should be; the message says what to do."""


def sha256(path):
    with open(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest() if sys.version_info >= (3, 11) else \
            hashlib.sha256(f.read()).hexdigest()


# --------------------------------------------------------------------------- what runs


def real_alloy(alloy=None):
    """The launcher of Alloy itself: `alloy` if given, and behind alloy-capped the one that it starts."""
    def capped(p):
        return os.path.realpath(p) == os.path.realpath(CAPPED)

    if alloy and not capped(alloy):
        return shutil.which(alloy)
    want = os.environ.get("ALLOY_BIN") or "alloy"  # the same search as in alloy-capped
    dirs = [""] if "/" in want else [d or "." for d in os.environ.get("PATH", "").split(os.pathsep)]
    for p in (os.path.join(d, want) for d in dirs):
        if os.path.isfile(p) and os.access(p, os.X_OK) and not capped(p):
            return p
    return None


def find_jar(jar=None, alloy=None):
    for path, origin in ((jar, "--alloy-jar"), (os.environ.get("ALLOY_JAR"), "$ALLOY_JAR")):
        if path:
            if not os.path.isfile(path):
                raise ReaderError(f"no Alloy JAR at {path} ({origin})")
            return path
    launcher = real_alloy(alloy)
    if launcher:
        path = os.path.join(os.path.dirname(os.path.realpath(launcher)), "..", "lib", "app", JAR)
        if os.path.isfile(path):
            return os.path.realpath(path)
    raise ReaderError("no Alloy JAR: " + (f"{launcher} has no ../lib/app/{JAR} beside it" if launcher else
                                          "no `alloy` launcher on PATH to look beside")
                      + "; pass --alloy-jar or set $ALLOY_JAR to the JAR that solves")


def check_pin(jar, unpinned=False):
    """SHA-256 of the JAR; refuses one that is not in alloy-pin.json."""
    got = sha256(jar)
    with open(PINS) as f:
        pins = json.load(f)
    if not unpinned and got not in [p["jar_sha256"] for p in pins]:
        raise ReaderError(f"the Alloy JAR {jar} has SHA-256 {got}, which alloy-pin.json does not list. Use a listed "
                          f"one ({', '.join(p['bundle_version'] + ' from ' + p['origin']['url'] for p in pins)}), or "
                          "pass --unpinned-alloy to read with this one anyway")
    return got


def check_launcher(alloy, bundle_version):
    """The tree must come from the JAR that solves."""
    p = subprocess.run([alloy, "version", "-f"], capture_output=True, text=True)
    got = p.stdout.strip()
    if got != bundle_version:
        raise ReaderError(f"the launcher {alloy} says it is Alloy {got or '(no version printed)'}, the JAR that reads the model "
                          f"is {bundle_version}; pass --alloy and --alloy-jar of one installation")


def java_version(java):
    """Major version of a `java` command, 0 if it does not run."""
    try:
        p = subprocess.run([java, "-version"], capture_output=True, text=True, timeout=60)
    except (OSError, subprocess.SubprocessError):
        return 0
    m = re.search(r'version "(?:1\.)?(\d+)', p.stderr)
    return int(m.group(1)) if m else 0


def find_java(jar, java=None):
    """A `java` command of version 17 or later, or the libjvm.so that is bundled beside the JAR."""
    if java:
        if os.path.basename(java) == "libjvm.so" and os.path.isfile(java):
            return os.path.realpath(java)
        if java_version(java) < 17:
            raise ReaderError(f"--java {java} is neither a working Java 17 or later nor a libjvm.so")
        return shutil.which(java)
    home = os.environ.get("JAVA_HOME")
    for path in (home and os.path.join(home, "bin", "java"), shutil.which("java")):
        if path and java_version(path) >= 17:
            return path
    bundled = os.path.join(os.path.dirname(os.path.realpath(jar)), "..", "runtime", "lib", "server", "libjvm.so")
    if os.path.isfile(bundled):
        return os.path.realpath(bundled)
    raise ReaderError("no Java 17 or later: looked at $JAVA_HOME, `java` on PATH and the runtime bundled with Alloy "
                      "(../runtime beside the JAR); install one or pass --java")


# --------------------------------------------------------------------------- the compiled program


def build_key(jar_sha):
    with open(SOURCE, "rb") as f:
        return hashlib.sha256(f.read() + jar_sha.encode()).hexdigest()


def compile_to(target, jar, jar_sha, javac=None):
    """Compile AlsTree.java against the JAR, with this javac or in the pinned JDK container."""
    parent = os.path.dirname(os.path.abspath(target))
    try:
        os.makedirs(parent, exist_ok=True)
        tmp = tempfile.mkdtemp(prefix=".als-tree-", dir=parent)
    except OSError as e:
        raise ReaderError(f"cannot write the compiled reader: {e}; use `reader.py build --to DIR` and $ALS_TREE_CLASSES")
    try:
        if javac:
            cmd = [javac, "--release", "17", "-proc:none", "-encoding", "UTF-8", "-cp", jar, "-d", tmp, SOURCE]
        else:
            cmd = ["docker", "run", "--rm", "--network", "none", "--cpus", "2", "--memory", "1g",
                   "--user", f"{os.getuid()}:{os.getgid()}", "-v", f"{HERE}:/src:ro", "-v", f"{os.path.realpath(jar)}:/alloy.jar:ro",
                   "-v", f"{tmp}:/out", JDK_IMAGE, "javac", "-proc:none", "-encoding", "UTF-8", "-cp", "/alloy.jar",
                   "-d", "/out", "/src/AlsTree.java"]
        try:
            p = subprocess.run(cmd, capture_output=True, text=True)
        except OSError as e:
            raise ReaderError(f"cannot compile AlsTree.java: {e}")
        if p.returncode != 0:
            raise ReaderError(f"cannot compile AlsTree.java against {jar} (`{cmd[0]}` exited {p.returncode}): "
                              + (p.stderr + p.stdout).strip()[-2000:])
        with open(os.path.join(tmp, "KEY"), "w") as f:
            f.write(build_key(jar_sha) + "\n")
        os.chmod(tmp, 0o755)
        shutil.rmtree(target, ignore_errors=True)
        try:
            os.rename(tmp, target)
        except OSError:
            if not fresh(target, jar_sha):  # else another process was faster
                raise ReaderError(f"cannot write the compiled reader to {target}")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    return target


def fresh(classes, jar_sha):
    try:
        with open(os.path.join(classes, "KEY")) as f:
            return f.read().strip() == build_key(jar_sha)
    except OSError:
        return False


def find_javac(java):
    home = os.environ.get("JAVA_HOME")
    for path in (os.path.join(os.path.dirname(os.path.realpath(java)), "javac"), home and os.path.join(home, "bin", "javac"),
                 shutil.which("javac")):
        if path and os.access(path, os.X_OK) and java_version(os.path.join(os.path.dirname(path), "java")) >= 17:
            return path
    return None


def default_build(jar_sha):
    return os.path.join(BUILD, f"als-tree-{build_key(jar_sha)[:16]}")


def find_classes(jar, jar_sha, java):
    """Directory of the compiled AlsTree.java; compiled now if that needs nothing but a JDK at hand."""
    given = os.environ.get("ALS_TREE_CLASSES")
    if given:
        if not fresh(given, jar_sha):
            raise ReaderError(f"$ALS_TREE_CLASSES={given} was not compiled from this AlsTree.java against this Alloy JAR; "
                              f"run `{os.path.relpath(__file__)} build --to {given}`")
        return given
    classes = default_build(jar_sha)
    if fresh(classes, jar_sha):
        return classes
    javac = find_javac(java)
    if not javac:
        raise ReaderError(
            "AlsTree.java is not compiled and there is no JDK 17 or later ($JAVA_HOME, `javac` on PATH). Either install a "
            f"JDK, or compile once in a container with `python3 {os.path.relpath(__file__)} build --docker`, or set "
            "$ALS_TREE_CLASSES to a directory that `build --to DIR` made elsewhere")
    return compile_to(classes, jar, jar_sha, javac)


# --------------------------------------------------------------------------- the running program


class Reader:
    """A JVM that reads any number of models: a path per line in, a tree file per line out.

    It holds up to 0.5 GB and starts in half a second, so it ends after `idle` seconds without a
    request, and the next read starts another."""

    def __init__(self, alloy=None, jar=None, java=None, unpinned=False, idle=3):
        self.jar = find_jar(jar, alloy)
        self.jar_sha = check_pin(self.jar, unpinned)
        self.java = find_java(self.jar, java)
        self.classes = find_classes(self.jar, self.jar_sha, self.java)
        self.launcher = real_alloy(alloy)
        self.proc = self.errors = None
        self.checked = False
        self.idle, self.timer, self.lock = idle, None, threading.RLock()

    def command(self, *args):
        """(argv, environment) of the program, in the slice for readers, whose cap is not that of the solves."""
        path = os.pathsep.join([self.jar, self.classes])
        if os.path.basename(self.java) == "libjvm.so":
            argv = [sys.executable, "-I", JVM, self.java, path, "AlsTree", *args]
        else:
            argv = [self.java, *jvm.OPTIONS, "-cp", path, "AlsTree", *args]
        env = {k: v for k, v in os.environ.items() if k not in ("JAVA_TOOL_OPTIONS", "JDK_JAVA_OPTIONS", "CLASSPATH")}
        if os.access(CAPPED, os.X_OK):
            env["ALLOY_BIN"], env["ALLOY_CAPPED_ROLE"] = argv[0], "reader"
            argv[0] = CAPPED
        return argv, env

    def read(self, path):
        """The tree file of one model as a dictionary; it has an `error` when Alloy refuses the model."""
        path = os.path.abspath(path)
        if "\n" in path or not os.path.isfile(path):
            raise ReaderError(f"no such model: {path!r}")
        with self.lock:
            self.rest_later(False)
            line, code, said = self.ask(path)
            if code == -signal.SIGKILL:  # for lack of memory, most likely; reading again changes nothing
                line, code, said = self.ask(path)
            if code is not None:
                raise ReaderError(f"the reader died on {path} (exit {code}): {said}")
            self.rest_later(True)
        doc = json.loads(line)
        if doc.get("schema") != SCHEMA:
            raise ReaderError(f"tree file of schema {doc.get('schema')!r}, this is for {SCHEMA}")
        if "error" not in doc:
            if doc["alloy"]["jar_sha256"] != self.jar_sha:
                raise ReaderError(f"the reader ran on a JAR with SHA-256 {doc['alloy']['jar_sha256']}, not on {self.jar}")
            if not self.checked and self.launcher:
                check_launcher(self.launcher, doc["alloy"]["bundle_version"])
            self.checked = True
        return doc

    def ask(self, path):
        """(answer, None, ''), or ('', exit status, messages) when the JVM died."""
        if not self.proc:
            argv, env = self.command("--serve")
            self.errors = tempfile.TemporaryFile("w+")
            self.proc = subprocess.Popen(argv, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=self.errors,
                                         text=True, encoding="utf-8")
        line = ""
        try:
            self.proc.stdin.write(path + "\n")
            self.proc.stdin.flush()
            line = self.proc.stdout.readline()
        except BrokenPipeError:
            pass
        if line.endswith("\n"):
            return line, None, ""
        code = self.proc.wait()
        self.errors.seek(0)
        said = self.errors.read().strip()[-2000:]
        self.close()
        return "", code, said

    def rest_later(self, on):
        """Set the timer that ends an idle JVM, or stop it."""
        if self.timer:
            self.timer.cancel()
            self.timer = None
        if on:
            self.timer = threading.Timer(self.idle, self.rest)
            self.timer.daemon = True
            self.timer.start()

    def rest(self):
        with self.lock:
            if threading.current_thread() is self.timer:  # else a read came first
                self.close()

    def close(self):
        with self.lock:
            self.rest_later(False)
            if self.proc:
                with contextlib.suppress(BrokenPipeError):
                    self.proc.stdin.close()
                self.proc.wait()
                self.proc.stdout.close()
                self.errors.close()
                self.proc = None

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.close()


def pretty(doc):
    """Readable JSON: one key per line, short objects and lists of numbers on one line."""
    def show(x, pad):
        flat = json.dumps(x)
        if not isinstance(x, (dict, list)) or len(pad) + len(flat) <= 118 or not x:
            return flat
        inner = pad + " "
        if isinstance(x, list) and not any(isinstance(y, dict) for y in x):
            out, line = [], ""
            for y in map(json.dumps, x):
                if len(inner) + len(line) + len(y) > 116:
                    out, line = out + [line.rstrip()], ""
                line += y + ", "
            return "[\n" + inner + ("\n" + inner).join(out + [line[:-2]]) + "]"
        items = [inner + (json.dumps(k) + ": " if isinstance(x, dict) else "") + show(v, inner)
                 for k, v in (x.items() if isinstance(x, dict) else ((None, v) for v in x))]
        ends = "{}" if isinstance(x, dict) else "[]"
        return ends[0] + "\n" + ",\n".join(items) + ends[1]

    return show(doc, "") + "\n"


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = ap.add_subparsers(dest="what", required=True)
    read, build = sub.add_parser("read"), sub.add_parser("build")
    read.add_argument("models", nargs="+", metavar="MODEL")
    read.add_argument("--pretty", action="store_true", help="readable layout instead of one line per model")
    build.add_argument("--docker", action="store_true", help=f"compile in {JDK_IMAGE.split('@')[0]} instead of with a local JDK")
    build.add_argument("--to", metavar="DIR", help="write the classes here, for $ALS_TREE_CLASSES")
    for p in (read, build):
        p.add_argument("--alloy", help="Alloy launcher (default: as alloy-capped finds it)")
        p.add_argument("--alloy-jar", metavar="FILE", help="Alloy JAR (default $ALLOY_JAR, then the one beside the launcher)")
        p.add_argument("--java", help="`java` 17+ or a libjvm.so (default $JAVA_HOME, `java` on PATH, the runtime bundled with Alloy)")
        p.add_argument("--unpinned-alloy", action="store_true", help="accept a JAR that alloy-pin.json does not list")
    args = ap.parse_args(argv)
    try:
        if args.what == "build":
            jar = find_jar(args.alloy_jar, args.alloy)
            sha = check_pin(jar, args.unpinned_alloy)
            javac = None if args.docker else find_javac(args.java or find_java(jar))
            if not javac and not args.docker:
                raise ReaderError("no JDK 17 or later ($JAVA_HOME, `javac` on PATH); use --docker")
            print(compile_to(os.path.abspath(args.to) if args.to else default_build(sha), jar, sha, javac))
            return 0
        code = 0
        with Reader(args.alloy, args.alloy_jar, args.java, args.unpinned_alloy) as reader:
            for model in args.models:
                doc = reader.read(model)
                code = max(code, int("error" in doc))
                sys.stdout.write(pretty(doc) if args.pretty else json.dumps(doc) + "\n")
        return code
    except ReaderError as e:
        print(f"alloy-referee reader: error: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
