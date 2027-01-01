#!/usr/bin/env python3
"""Run a Java main class on a Java runtime that has libjvm.so but no `java` command.

Usage: jvm.py LIBJVM CLASSPATH MAIN [ARGUMENT...]

The Linux package of Alloy bundles such a runtime. This is what the `java` command does, through
the same interface (JNI_CreateJavaVM), with nothing but the standard library. It runs as its own
process, so a crash of the JVM is an exit status to the caller.
"""
import ctypes as c
import os
import sys
import threading

# the serial collector with these ratios gives memory back: a busy reader holds 0.35 GB instead of 0.55
OPTIONS = ("-Xmx512m", "-Xss16m", "-XX:+UseSerialGC", "-XX:MinHeapFreeRatio=10", "-XX:MaxHeapFreeRatio=20",
           "-Djava.awt.headless=true")
VERSION = 0x000A0000  # JNI_VERSION_10
# positions in the function table of the Java Native Interface specification, chapter 4
FIND_CLASS, DESCRIBE, NEW_OBJECT_ARRAY, SET_ELEMENT = 6, 16, 172, 174
GET_STATIC_METHOD, CALL_STATIC_VOID_A, NEW_STRING_UTF, EXCEPTION_CHECK = 113, 143, 167, 228
DESTROY = 3  # in the invocation interface, chapter 5


class Option(c.Structure):
    _fields_ = [("text", c.c_char_p), ("extra", c.c_void_p)]


class InitArgs(c.Structure):
    _fields_ = [("version", c.c_int32), ("count", c.c_int32), ("options", c.POINTER(Option)), ("ignore", c.c_uint8)]


def run(libjvm, classpath, main, args):
    texts = [o.encode() for o in OPTIONS] + [b"-Djava.class.path=" + os.fsencode(classpath)]
    init = InitArgs(VERSION, len(texts), (Option * len(texts))(*[Option(t, None) for t in texts]), 0)
    vm, env = c.c_void_p(), c.c_void_p()
    code = c.CDLL(libjvm).JNI_CreateJavaVM(c.byref(vm), c.byref(env), c.byref(init))
    if code != 0:
        print(f"jvm.py: cannot start the JVM in {libjvm}: JNI error {code}", file=sys.stderr)
        return 1

    def call(obj, index, result, *typed):
        table = c.cast(obj, c.POINTER(c.POINTER(c.c_void_p)))[0]
        return c.CFUNCTYPE(result, c.c_void_p, *[t for t, _ in typed])(table[index])(obj, *[v for _, v in typed])

    def jni(index, result, *typed):
        value = call(env, index, result, *typed)
        if call(env, EXCEPTION_CHECK, c.c_uint8):
            call(env, DESCRIBE, None)
            raise SystemError
        return value

    ref, text = c.c_void_p, c.c_char_p
    try:
        cls = jni(FIND_CLASS, ref, (text, main.encode()))
        method = jni(GET_STATIC_METHOD, ref, (ref, cls), (text, b"main"), (text, b"([Ljava/lang/String;)V"))
        array = jni(NEW_OBJECT_ARRAY, ref, (c.c_int32, len(args)), (ref, jni(FIND_CLASS, ref, (text, b"java/lang/String"))),
                    (ref, None))
        for i, a in enumerate(args):
            jni(SET_ELEMENT, None, (ref, array), (c.c_int32, i), (ref, jni(NEW_STRING_UTF, ref, (text, a.encode()))))
        value = (c.c_uint64 * 1)(array)
        jni(CALL_STATIC_VOID_A, None, (ref, cls), (ref, method), (ref, c.cast(value, ref)))
    except SystemError:
        return 1
    call(vm, DESTROY, c.c_int32)
    return 0


def main():
    if len(sys.argv) < 4:
        print(__doc__.split("\n\n")[1], file=sys.stderr)
        return 2
    code = []
    threading.stack_size(16 << 20)  # as -Xss; the JVM must be created and used on one thread
    t = threading.Thread(target=lambda: code.append(run(sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4:])))
    t.start()
    t.join()
    return code[0] if code else 1


if __name__ == "__main__":
    sys.exit(main())
