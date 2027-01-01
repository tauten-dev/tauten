#!/usr/bin/env python3
"""alloy-referee: measure whether an Alloy 6 model's `check` commands test anything.

The referee reads one .als file, enumerates its clauses with its own tokenizer,
generates every mutant itself and runs the Alloy CLI on them.  It trusts nothing
the model's author supplies besides the model text.  See README.md.

Exit codes: 0 clean, 1 findings, 2 tool or parse error, 3 something inconclusive.
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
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

VERSION = "3"
TRUE, FALSE = "(no none)", "(some none)"
SUF = "__frz"  # suffix of frozen (assert-side) copies of predicates and functions
INCONCLUSIVE = ("timeout", "aborted")

# --------------------------------------------------------------------------- lexer

TOKEN_RE = re.compile(
    r"""(?P<ws>\s+)
      |(?P<c1>--[^\n]*|//[^\n]*)
      |(?P<c2>/\*.*?\*/)
      |(?P<str>"(?:\\.|[^"\\\n])*")
      |(?P<num>\d+)
      |(?P<id>[A-Za-z_][A-Za-z0-9_$]*)
      |(?P<sym><=>|=>|>>>|<<|>>|->|&&|\|\||<=|>=|=<|!=|\+\+|<:|:>|[()\[\]{}|=<>+\-&.,:!\#~^*@/';])
    """,
    re.X | re.S,
)

UNARY_TEMPORAL = {"always", "eventually", "after", "before", "historically", "once"}
BINARY_KW = {"and", "or", "implies", "iff", "in", "else", "until", "since", "releases", "triggered"}
PREFIX_KW = {"not", "all", "some", "no", "one", "lone", "let", "sum", "set", "seq", "disj"} | UNARY_TEMPORAL
NON_END = BINARY_KW | PREFIX_KW  # a line ending in one of these continues on the next line
NON_START = BINARY_KW | {"set", "seq", "disj"}  # a line starting with one continues the previous
START_SYMS = set("({@#~^*!")
END_SYMS = set(")]}'")
# operators that bind looser than `and`, or whose precedence the splitter does not rely on
LOW_PREC = {";", "implies", "=>", "else", "or", "||", "iff", "<=>", "until", "since", "releases", "triggered"}
BINDERS = {"all", "some", "no", "one", "lone", "sum", "let"}
COMPARE = {"in", "=", "<", ">", "<=", "=<", ">="}  # `not in`, `!=`, ... are one comparison operator
DECL_FORBIDDEN = LOW_PREC | {"and", "&&", "not", "!", "in", "="}
PARA_KW = {"module", "open", "sig", "enum", "fact", "pred", "fun", "assert", "run", "check", "let"}
SIG_QUAL = {"abstract", "one", "lone", "some", "var", "private"}
TEMPORAL_KW = UNARY_TEMPORAL | {"until", "since", "releases", "triggered"}
NEXT_STATE = {"'", "after", ";"}  # `a ; b` is `a and after b`
# prefixes that distribute over `and`: an assert may be split into conjuncts through them
CONJ_KINDS = {"all", "let", "implies", "always", "after", "before", "historically"}
ID_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_$]*$")


class ParseError(Exception):
    pass


class ToolError(Exception):
    pass


class Tok:
    __slots__ = ("k", "s", "a", "b", "line")

    def __init__(self, k, s, a, b, line):
        self.k, self.s, self.a, self.b, self.line = k, s, a, b, line


def lex(text):
    toks, pos, line, n = [], 0, 1, len(text)
    while pos < n:
        m = TOKEN_RE.match(text, pos)
        if not m:
            raise ParseError(f"line {line}: cannot tokenize near {text[pos:pos + 20]!r}")
        kind = m.lastgroup
        if kind in ("str", "num", "id", "sym"):
            toks.append(Tok(kind, m.group(), pos, m.end(), line))
        line += m.group().count("\n")
        pos = m.end()
    return toks


def token_text(text):
    """The text as the inventory writes it: tokens separated by single spaces, no comments."""
    return " ".join(t.s for t in lex(text))


def is_end(t):
    return t.k in ("num", "str") or (t.k == "id" and t.s not in NON_END) or (t.k == "sym" and t.s in END_SYMS)


def is_start(t):
    return t.k in ("num", "str") or (t.k == "id" and t.s not in NON_START) or (t.k == "sym" and t.s in START_SYMS)


def alpha(toks):
    """Token strings joined, with bound variable names numbered in order of declaration."""
    bound, i, n = [], 0, len(toks)

    def ident(j):
        return j < n and ID_RE.match(toks[j]) and toks[j] not in NON_END

    while i < n:
        if (toks[i] in BINDERS or toks[i] == "{") and toks[i - 1:i] not in ([":"], ["->"]):
            j = i + 1
            while True:  # one declaration: [disj] name (, name)* (":" | "=") bound
                if j < n and toks[j] == "disj":
                    j += 1
                names = []
                while ident(j) and j + 1 < n and toks[j + 1] == ",":
                    names.append(toks[j])
                    j += 2
                if not (ident(j) and j + 1 < n and toks[j + 1] in (":", "=")):
                    break
                bound += names + [toks[j]]
                j, depth = j + 2, 0
                while j < n and depth >= 0 and not (depth == 0 and toks[j] in (",", "|")):
                    depth += (toks[j] in ("(", "[", "{")) - (toks[j] in (")", "]", "}"))
                    j += 1
                if not (j < n and toks[j] == ","):
                    break
                j += 1
        i += 1
    num = {}
    for b in bound:
        num.setdefault(b, f"_v{len(num) + 1}")
    return " ".join(num.get(t, t) for t in toks)


def normal(toks):
    """A comparison in one of its equal spellings: `b = a` as `a = b`, `no X` as `X = none`,
    `some X` as `X != none`.  Anything else unchanged."""
    depth, at, flat = 0, [], []
    for i, t in enumerate(toks):
        depth -= t in (")", "]", "}")
        if depth == 0:
            flat.append(t)
            at += [i] if t in ("=", "!=") else []
        depth += t in ("(", "[", "{")
    if set(flat[1:]) & ((LOW_PREC | BINDERS | COMPARE | {"and", "&&", "not", "!", ":", "|"}) - {"="}) or len(at) > 1:
        return toks
    if toks and toks[0] in ("no", "some") and not at:
        left, op, right = toks[1:], "=" if toks[0] == "no" else "!=", ["none"]
    elif at and toks[0] not in NON_END | {"!"}:
        left, op, right = toks[:at[0]], toks[at[0]], toks[at[0] + 1:]
    else:
        return toks
    left, right = sorted([left, right])
    return left + [op] + right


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

    SETS = ("mech", "unclear", "with_clauses", "direct", "reach", "canons")
    FIELDS = ("text", "prefix", "opened", "clauses", "bodies", "cmds", "mech", "unclear", "with_clauses",
              "has_transition", "has_facts")

    def __init__(self, **fields):
        for k in self.FIELDS:
            setattr(self, k, fields.pop(k))
        assert not fields, sorted(fields)
        self.tree = None  # the tree.Reading it came from, if it did
        self.by_id = {cl["id"]: cl for cl in self.clauses}

    def dumps(self):
        return json.dumps({k: getattr(self, k) for k in self.FIELDS}, default=sorted, sort_keys=True)

    @classmethod
    def loads(cls, text):
        return cls(**json.loads(text, object_hook=lambda d: {k: set(v) if k in cls.SETS else v for k, v in d.items()}))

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


# --------------------------------------------------------------------------- model


class Model:
    def __init__(self, text, opened=()):
        """`opened`: Model objects of the locally opened modules."""
        self.text, self.opened = text, opened
        self.toks = lex(text)
        self._match_brackets()
        self._paragraphs()
        self._scopes()
        self._commands()
        self._clauses()
        self._graph()

    # ---- structure

    def _match_brackets(self):
        self.match, stack = {}, []
        pairs = {")": "(", "]": "[", "}": "{"}
        for i, t in enumerate(self.toks):
            if t.k != "sym":
                continue
            if t.s in "([{":
                stack.append(i)
            elif t.s in pairs:
                if not stack or self.toks[stack[-1]].s != pairs[t.s]:
                    raise ParseError(f"line {t.line}: unbalanced {t.s!r}")
                self.match[stack.pop()] = i
        if stack:
            raise ParseError(f"line {self.toks[stack[-1]].line}: unclosed {self.toks[stack[-1]].s!r}")

    def is_open(self, i):
        t = self.toks[i]
        return t.k == "sym" and t.s in "([{"

    def items(self, lo, hi):
        """Depth-0 items of a token range; a bracket group is one item."""
        out, i = [], lo
        while i <= hi:
            j = self.match[i] if self.is_open(i) else i
            out.append((i, j))
            i = j + 1
        return out

    def src(self, lo, hi):
        return self.text[self.toks[lo].a:self.toks[hi].b]

    def norm(self, lo, hi):
        return " ".join(t.s for t in self.toks[lo:hi + 1])

    def one_line(self, lo, hi):
        """Source of a token range on one line: no comments, a space wherever tokens were apart."""
        ts = self.toks[lo:hi + 1]
        return ts[0].s + "".join((" " if t.a > p.b else "") + t.s for p, t in zip(ts, ts[1:]))

    def frozen(self, i, rename):
        t = self.toks[i]
        return t.s + SUF if i in self.sites and t.s in rename else t.s

    def render(self, lo, hi, rename):
        """Source of a token range with references to the names in `rename` given the frozen suffix."""
        out, pos = [], self.toks[lo].a
        for i in range(lo, hi + 1):
            out.append(self.text[pos:self.toks[i].a])
            out.append(self.frozen(i, rename))
            pos = self.toks[i].b
        return "".join(out)

    def _paragraphs(self):
        toks, n, starts, i = self.toks, len(self.toks), [], 0
        while i < n:
            t = toks[i]
            if self.is_open(i):
                i = self.match[i] + 1
                continue
            if t.k == "id" and t.s in PARA_KW:
                s = i
                floor = starts[-1][1] + 1 if starts else 0
                if t.s == "sig":
                    while s > floor and toks[s - 1].k == "id" and toks[s - 1].s in SIG_QUAL:
                        s -= 1
                elif t.s in ("run", "check") and i - 2 >= floor and toks[i - 1].s == ":" and toks[i - 2].k == "id":
                    s = i - 2
                if s > floor and toks[s - 1].s == "private":
                    s -= 1
                starts.append((s, i))
            i += 1
        self.paras, used = [], set()
        for k, (s, kw) in enumerate(starts):
            e = (starts[k + 1][0] if k + 1 < len(starts) else n) - 1
            kind = toks[kw].s
            groups = [(a, b) for a, b in self.items(kw + 1, e) if toks[a].s == "{"]
            p = {"kind": "macro" if kind == "let" else kind, "i0": s, "kw": kw, "i1": e,
                 "groups": groups, "line": toks[s].line, "body": None, "at": None}
            name = None
            if kind in ("pred", "fun", "let"):
                for j in range(kw + 1, e + 1):
                    if toks[j].k == "sym" and toks[j].s in ("[", "(", "{", ":", "="):
                        break
                    if toks[j].k == "id":
                        name, p["at"] = toks[j].s, j
            elif kind in ("fact", "assert"):
                if kw + 1 <= e and toks[kw + 1].k in ("id", "str"):
                    name = toks[kw + 1].s.strip('"')
            elif kind == "sig":
                ids = []
                for j in range(kw + 1, e + 1):
                    if toks[j].s in ("{", "extends", "in"):
                        break
                    if toks[j].k == "id":
                        ids.append(toks[j].s)
                name = "sig:" + ",".join(ids)
            if kind in ("fact", "pred", "fun", "assert") and groups:
                p["body"] = groups[-1]
            # the id is unique in the file; the name is what references use, and overloads share it
            at, again = f"{name or kind}@L{p['line']}", 1
            p["id"] = at if name is None or name in used else name
            while p["id"] in used:
                again += 1
                p["id"] = f"{at}.{again}"
            p["name"] = name if name and kind not in ("fact", "assert") else p["id"]
            used.add(p["id"])
            self.paras.append(p)
        self.asserts = {p["name"]: p for p in self.paras if p["kind"] == "assert" and p["body"]}
        self.names = {}  # name -> every predicate, function or macro declared with it
        for p in self.paras:
            if p["kind"] in ("pred", "fun", "macro"):
                self.names.setdefault(p["name"], []).append(p)

    # ---- declarations and scopes

    def at(self, i):
        return self.toks[i].s if 0 <= i < len(self.toks) else ""

    def decls(self, j, seps=(":", "=")):
        """Parse `[disj] x, y: bound, z: bound ...` at j: [(name tokens, token after the bound)], end."""
        out = []
        while True:
            while self.at(j) in ("disj", "private", "var"):
                j += 1
            names, k = [j], j
            while self.at(k + 1) == ",":
                k += 2
                names.append(k)
            if self.at(k + 1) not in seps or not all(
                    i < len(self.toks) and self.toks[i].k == "id" and self.toks[i].s not in NON_END for i in names):
                return out, j
            e = k + 2
            while e < len(self.toks) and self.at(e) not in (",", "|", ")", "]", "}"):
                if self.at(e) == "{" and not self.is_comprehension(e):
                    break
                e = self.match[e] + 1 if self.is_open(e) else e + 1
            out.append((names, e))
            if self.at(e) != ",":
                return out, e
            j = e + 1

    def header(self, i):
        """Declarations and end (the `|` or `{`) of a quantifier, sum or let that starts at i, or None."""
        if self.at(i) not in BINDERS or self.at(i - 1) in (":", "->"):
            return None  # after `:` or `->` the word is a multiplicity
        ds, e = self.decls(i + 1, ("=",) if self.at(i) == "let" else (":",))
        return (ds, e) if ds and self.at(e) in ("|", "{") else None

    def _scopes(self):
        """Tell references to predicates and functions (self.sites) from other uses of the same
        word: declarations, bound variables, names of other modules (`m/x`), module aliases."""
        toks, self.bound, self.fields, var = self.toks, set(), [], set()

        def bind(names, lo, hi):
            self.bound.update(names)
            words = {toks[i].s for i in names}
            self.bound.update(i for i in range(lo, hi + 1) if toks[i].k == "id" and toks[i].s in words
                              and self.at(i - 1) != "/")

        macros = set()
        for p in self.paras:
            if p["kind"] == "sig":
                sigs = p["name"][4:].split(",")
                if any(t.s == "var" for t in toks[p["i0"]:p["kw"]]):
                    var.update(sigs)
                for names, _ in self.decls(p["groups"][0][0] + 1)[0] if p["groups"] else []:
                    self.bound.update(names)
                    self.fields += [(sig, toks[i].s) for sig in sigs for i in names]
                    if "var" in (self.at(names[0] - 1), self.at(names[0] - 2)):
                        var.update(toks[i].s for i in names)
            elif p["at"] is not None:
                g = p["at"] + 1
                if p["kind"] == "macro":
                    macros.add(p["kw"])
                if self.at(g) in ("[", "(") and p["kind"] == "macro":
                    bind([i for i in range(g + 1, self.match[g]) if toks[i].k == "id"], g, p["i1"])
                elif self.at(g) in ("[", "("):
                    for names, e in self.decls(g + 1)[0]:
                        bind(names, e, p["i1"])

        def body_end(i, e):
            """Last token of the body after the bar e of the quantifier or let at i."""
            stack = [g for g in self.match if g < i < self.match[g]]
            if stack:
                g = max(stack)
                end = self.match[g] - 1
                if toks[g].s == "{" and not self.is_comprehension(g):
                    end = next(b for a, b in self.block_split(g + 1, end) if a <= i <= b)
            else:
                end = next(p["i1"] for p in self.paras if p["i0"] <= i <= p["i1"])
            for a, b in self.items(e + 1, end):
                if a == b and toks[a].s in (",", ";"):
                    return a - 1
            return end

        for i, t in enumerate(toks):
            if t.s == "{" and self.is_comprehension(i):
                ds, hi = self.decls(i + 1, (":",))[0], self.match[i]
            elif i not in macros and self.header(i):
                ds, e = self.header(i)
                hi = self.match[e] if toks[e].s == "{" else body_end(i, e)
            else:
                continue
            for names, after in ds:
                bind(names, after, hi)
        for m in self.opened:
            self.fields += [f for f in m.fields if f not in self.fields]
            var |= m.var_names
        self.var_names = var
        self.sites = {i for i, t in enumerate(toks) if t.k == "id" and t.s in self.names and i not in self.bound
                      and self.at(i - 1) != "@" and self.at(i + 1) != "/"
                      and (self.at(i - 1) != "/" or (self.at(i - 2) == "this" and self.at(i - 3) != "/"))}

    def _commands(self):
        toks, self.cmds = self.toks, []
        for p in self.paras:
            if p["kind"] not in ("run", "check"):
                continue
            j, e = p["kw"] + 1, p["i1"]
            label = toks[p["i0"]].s if p["kw"] - p["i0"] >= 2 else None
            name = block = None
            if j <= e and toks[j].k == "id" and toks[j].s not in ("for", "expect"):
                name = toks[j].s
                j += 1
                while j + 1 <= e and toks[j].s == "/" and toks[j + 1].k == "id":
                    name = toks[j + 1].s
                    j += 2
            if j <= e and toks[j].s == "{":
                block = (j, self.match[j])
                j = block[1] + 1
            expect, k = None, j
            while k <= e and toks[k].s != "expect":
                k += 1
            if k < e and toks[k + 1].k == "num":
                expect = int(toks[k + 1].s)
            scope = self.one_line(j, k - 1) if k > j else ""
            if scope and not scope.startswith("for"):
                raise ParseError(f"line {toks[j].line}: cannot parse command scope {scope!r}")
            c = {"index": len(self.cmds), "kind": p["kind"], "label": label, "name": name, "block": block,
                 "scope": scope, "expect": expect, "line": p["line"], "para": p}
            target = self.src(*block) if block else name
            if target is None:
                raise ParseError(f"line {p['line']}: command without a target")
            c["plain"] = f"{p['kind']} {target} {scope}".strip()
            c["id"] = label or name or f"{p['kind']}@L{p['line']}"
            self.cmds.append(c)
        seen = {}
        for c in self.cmds:
            seen[c["id"]] = seen.get(c["id"], 0) + 1
        for c in self.cmds:
            if seen[c["id"]] > 1:
                c["id"] = f"{c['id']}#{c['index']}"

    # ---- clause splitting

    def block_split(self, lo, hi):
        """Split the inside of a formula block at line breaks that separate formulas."""
        its = self.items(lo, hi)
        if not its:
            return []
        out, start = [], its[0][0]
        header_end = -1  # the `|` or `{` of the quantifier or let being read
        for prev, nxt in zip(its, its[1:]):
            pe, ns = self.toks[prev[1]], self.toks[nxt[0]]
            header_end = max(header_end, (self.header(prev[0]) or (0, -1))[1])
            if ns.line > pe.line and is_end(pe) and self.starts(nxt[0]) and header_end < nxt[0]:
                out.append((start, prev[1]))
                start = nxt[0]
        out.append((start, its[-1][1]))
        return out

    def starts(self, i):
        """Can a formula start at token i, the first on its line?"""
        if self.at(i) in ("not", "!"):
            return self.at(i + 1) not in COMPARE  # `not in S` continues the line above
        return is_start(self.toks[i]) or (self.at(i) == "disj" and self.at(i + 1) == "[")

    def and_split(self, lo, hi):
        """Split at depth-0 `and`/`&&` when no looser operator can change the grouping."""
        pre, its = [], self.items(lo, hi)
        if any(a == b and self.toks[a].s == ";" for a, b in its):
            return [(lo, hi)]  # looser than everything, even a quantifier before it
        for a, b in its:
            if a == b and self.toks[a].s == "|":
                break  # everything after a quantifier or let bar is its body
            pre.append((a, b))
        singles = [a for a, b in pre if a == b]
        if any(self.toks[a].s in LOW_PREC for a in singles):
            return [(lo, hi)]
        cuts = [a for a in singles if self.toks[a].s in ("and", "&&")]
        if not cuts:
            return [(lo, hi)]
        if any(self.toks[a].s == ":" and a < cuts[-1] for a in singles):
            return [(lo, hi)]  # a declaration before an `and`: block-bodied quantifier, stay coarse
        out, start = [], lo
        for c in cuts + [hi + 1]:
            if c - 1 < start:
                return [(lo, hi)]
            out.append((start, c - 1))
            start = c + 1
        return out

    def is_comprehension(self, lo):
        j = lo + 1
        if self.toks[j].s == "disj":
            j += 1
        while self.toks[j].k == "id" and self.toks[j + 1].s == ",":
            j += 2
        return self.toks[j].k == "id" and self.toks[j + 1].s == ":"

    def prefix(self, lo, hi):
        """Recognise one monotone prefix (all/some/let/temporal/implication); return (kind, body start)."""
        toks, t = self.toks, self.toks[lo]
        its = self.items(lo, hi)
        if any(a == b and toks[a].s == ";" for a, b in its):
            return None
        low = []  # depth-0 operators that bind looser than a unary one, up to the first bar
        for a, b in its:
            if a == b and toks[a].s == "|":
                break
            if a == b and toks[a].s in LOW_PREC:
                low.append(toks[a].s)
        if t.s in UNARY_TEMPORAL and not low:
            return (t.s, lo + 1) if lo + 1 <= hi else None
        if t.s in ("all", "some", "let"):
            bar = next((k for k, (a, b) in enumerate(its) if a == b and toks[a].s == "|"), None)
            decl = its[1:bar] if bar is not None else its[1:-1]
            ok = bool(decl) and all(toks[a].s != "{" for a, b in decl)
            ok = ok and any(a == b and toks[a].s == ("=" if t.s == "let" else ":") for a, b in decl)
            if t.s != "let":
                ok = ok and not any(a == b and toks[a].s in DECL_FORBIDDEN for a, b in decl)
            if ok and bar is not None and bar + 1 < len(its):
                return (t.s, its[bar + 1][0])
            if ok and bar is None and t.s != "let" and toks[its[-1][0]].s == "{":
                return (t.s, its[-1][0])
            if bar is not None:
                return None
        for k, (a, b) in enumerate(its):
            if a != b:
                continue
            s = toks[a].s
            if s in ("implies", "=>"):
                rest = its[k + 1:]
                if k == 0 or not rest or any(x == y and toks[x].s == "else" for x, y in rest):
                    return None
                if set(low) - {"implies", "=>"}:
                    return None  # `a => b or c` is `(a => b) or c`
                return ("implies", rest[0][0])
            if s == "|" or s in LOW_PREC:
                return None
        return None

    def leaves(self, lo, hi, chain, kinds=None):
        """Finest conjuncts of a formula; coarser whenever the structure is unclear.

        Returns (first token, last token, chain); the chain lists the prefixes the piece sits
        under, outermost first, as (kind, first token, last token).  `kinds` limits the
        prefixes that are entered.
        """
        parts = self.and_split(lo, hi)
        if len(parts) > 1:
            return [x for a, b in parts for x in self.leaves(a, b, chain, kinds)]
        whole = [(lo, hi, chain)]
        sub = None
        if self.is_open(lo) and self.match[lo] == hi and self.toks[lo].s in "({":
            if hi == lo + 1:
                return whole
            if self.toks[lo].s == "(":
                sub = self.leaves(lo + 1, hi - 1, chain, kinds)
            elif not self.is_comprehension(lo):
                sub = [x for a, b in self.block_split(lo + 1, hi - 1) for x in self.leaves(a, b, chain, kinds)]
        else:
            seg = self.prefix(lo, hi)
            if seg and seg[1] <= hi and (kinds is None or seg[0] in kinds):
                sub = self.leaves(seg[1], hi, chain + [(seg[0], lo, seg[1] - 1)], kinds)
        return sub if sub and len(sub) > 1 else whole

    def closed(self, chain, lo, hi, rename=()):
        """A piece wrapped back in its binders and guards: a closed formula, as token strings."""
        def strs(a, b):
            return [self.frozen(i, rename) for i in range(a, b + 1)]

        out = []
        for kind, a, b in chain:
            out += strs(a, b)
            if kind in ("all", "some") and self.toks[b].s != "|":
                out.append("|")
            out.append("(")
        return out + strs(lo, hi) + [")"] * len(chain)

    def canon(self, chain, lo, hi):
        """Closed form with every prefix peeled the same way and bound names numbered: two
        formulas that differ only in layout, redundant brackets or bound names get one text."""
        chain = list(chain)
        while True:
            if self.is_open(lo) and self.match[lo] == hi and hi > lo + 1 and (
                    self.toks[lo].s == "(" or (self.toks[lo].s == "{" and not self.is_comprehension(lo)
                                               and len(self.block_split(lo + 1, hi - 1)) == 1)):
                lo, hi = lo + 1, hi - 1
                continue
            seg = self.prefix(lo, hi) if len(self.and_split(lo, hi)) == 1 else None
            if not seg or seg[1] > hi:
                break
            chain.append((seg[0], lo, seg[1] - 1))
            lo = seg[1]
        # the piece itself, inside its chain, in one spelling of a comparison
        toks, n = alpha(self.closed(chain, lo, hi)).split(), len(chain)
        cut = len(toks) - n - (hi - lo + 1)
        return " ".join(toks[:cut] + normal(toks[cut:len(toks) - n]) + toks[len(toks) - n:])

    def statement(self, chain, lo, hi, leaves):
        """A piece as a closed formula that names its clauses: "words" joined by spaces is the
        formula, each word a (text, clause id or None); "single": one clause covers the piece."""
        words = self.closed(chain, lo, hi)
        first = len(words) - len(chain) - (hi - lo + 1)
        out, i = words[:first], lo
        out = [(" ".join(out), None)]
        for cl in leaves:
            out += [(" ".join(words[first + i - lo:first + cl["lo"] - lo]), None), (cl["text"], cl["id"])]
            i = cl["hi"] + 1
        out.append((" ".join(words[first + i - lo:]), None))
        return {"words": [x for x in out if x[0]], "single": [(cl["lo"], cl["hi"]) for cl in leaves] == [(lo, hi)]}

    def is_wrapper(self, lo, hi):
        """A clause that only calls a predicate which has clauses of its own."""
        while True:
            if self.toks[lo].s == "(" and self.match.get(lo) == hi and hi > lo + 1:
                lo, hi = lo + 1, hi - 1
                continue
            seg = self.prefix(lo, hi)
            if not (seg and seg[0] == "all" and seg[1] <= hi):
                break
            lo = seg[1]
        its = self.items(lo, hi)
        return bool(lo in self.sites and self.toks[lo].s in self.with_clauses
                    and (len(its) == 1 or (len(its) == 2 and self.toks[its[1][0]].s == "[")))

    def _clauses(self):
        toks = self.toks
        # clause-bearing blocks: facts, sig-appended facts, predicate bodies ("para" is the unique
        # id of the paragraph, "name" what a call uses)
        self.bodies = []
        for p in self.paras:
            if p["kind"] in ("fact", "pred") and p["body"]:
                self.bodies.append({"para": p["id"], "name": p["name"] if p["kind"] == "pred" else None,
                                    "pkind": p["kind"], "group": p["body"], "p": p})
            elif p["kind"] == "sig" and len(p["groups"]) >= 2 and p["groups"][1][0] == p["groups"][0][1] + 1:
                self.bodies.append({"para": p["id"], "name": None, "pkind": "sigfact",
                                    "group": p["groups"][1], "p": p})
        self.clauses = []
        for bd in self.bodies:
            glo, ghi = bd["group"]
            bd["tops"], n = [], 0
            for ti, (a, b) in enumerate(self.block_split(glo + 1, ghi - 1)):
                top = {"para": bd["para"], "idx": ti, "a": toks[a].a, "b": toks[b].b, "leaves": []}
                for lo, hi, chain in self.leaves(a, b, []):
                    n += 1
                    cl = {"id": f"{bd['para']}#{n}", "para": bd["para"], "name": bd["name"],
                          "pkind": bd["pkind"], "top": ti,
                          "lo": lo, "hi": hi, "a": toks[lo].a, "b": toks[hi].b,
                          "lines": [toks[lo].line, toks[hi].line], "context": [k for k, _, _ in chain],
                          "text": self.norm(lo, hi), "canon": self.canon(chain, lo, hi)}
                    top["leaves"].append(cl)
                    self.clauses.append(cl)
                # the conjuncts of the formula, each closed.  None for a sig-appended fact: it speaks
                # of `this` and of bare field names, and has no closed form.
                top["statements"] = None if bd["pkind"] == "sigfact" else [
                    self.statement(chain, lo, hi, [cl for cl in top["leaves"] if lo <= cl["lo"] and cl["hi"] <= hi])
                    for lo, hi, chain in self.leaves(a, b, [], CONJ_KINDS)]
                bd["tops"].append(top)
        self.with_clauses = {bd["name"] for bd in self.bodies if bd["name"] and bd["tops"]}
        for cl in self.clauses:
            cl["wrapper"] = self.is_wrapper(cl["lo"], cl["hi"])

    # ---- reference graph

    def refs(self, lo, hi):
        return {self.toks[i].s for i in range(lo, hi + 1) if i in self.sites}

    def closure(self, seed):
        out, todo = set(), list(seed)
        while todo:
            x = todo.pop()
            if x not in out:
                out.add(x)
                todo.extend(self.para_refs[x] - out)
        return out

    def clones(self, reach):
        """Frozen copies of the predicates and functions in `reach` (a closed set of names).

        When a field has the name of a predicate, `n.valid` can mean either, by type. The field
        then gets an alias with the frozen name too, and Alloy resolves the copy as it resolves
        the original."""
        return [self.render(p["i0"], p["i1"], reach) for p in self.paras
                if p["kind"] in ("pred", "fun", "macro") and p["name"] in reach] + [
            f"fun {f}{SUF}: ({sig} <: {f}) {{ {sig} <: {f} }}" for sig, f in self.fields if f in reach]

    def calls(self, lo, hi):
        """Tokens of the predicate calls that stand in a provably positive position of a formula:
        making such a call false can only make the formula false.  Silent on anything unclear."""
        its = self.items(lo, hi)
        if self.is_open(lo) and self.match[lo] == hi:
            if hi == lo + 1 or self.toks[lo].s == "[" or (self.toks[lo].s == "{" and self.is_comprehension(lo)):
                return set()
            parts = self.block_split(lo + 1, hi - 1) if self.toks[lo].s == "{" else [(lo + 1, hi - 1)]
            return set().union(*[self.calls(a, b) for a, b in parts])

        def cut(at):  # the operands between the operators at these tokens
            ends = [lo - 1] + at + [hi + 1]
            return set().union(*[self.calls(a + 1, b - 1) for a, b in zip(ends, ends[1:]) if b > a + 1])

        seq = [a for a, b in its if a == b and self.toks[a].s == ";"]
        if seq:
            return cut(seq)
        ops = {}  # operators before the first quantifier or let, whose body takes in the rest
        for a, b in its:
            if self.header(a):
                break
            if a == b and self.toks[a].s in LOW_PREC | {"and", "&&"}:
                ops.setdefault({"||": "or", "&&": "and", "=>": "implies"}.get(self.toks[a].s, self.toks[a].s), []).append(a)
        if "or" in ops:
            return cut(ops["or"])
        if "iff" in ops or "<=>" in ops:
            return set()
        if "implies" in ops:
            k = ops["implies"][0]
            if len(ops["implies"]) == len(ops.get("else", [])) == 1:
                e = ops["else"][0]
                return self.calls(k + 1, e - 1) | self.calls(e + 1, hi)
            if any(a == b and self.toks[a].s == "else" for a, b in its):
                return set()
            return self.calls(k + 1, hi)
        if "and" in ops:
            return cut(ops["and"])
        if ops:
            return set()
        seg = self.prefix(lo, hi)
        if seg and seg[1] <= hi:
            return self.calls(seg[1], hi)
        if self.at(lo) == "this" and self.at(lo + 1) == "/":
            lo, its = lo + 2, its[2:]
        if lo in self.sites and (len(its) == 1 or (len(its) == 2 and self.toks[its[1][0]].s == "[")):
            return {lo}
        return set()

    def is_temporal(self, lo, hi):
        """Does the text look at more than one state, or at state that changes?"""
        return any(t.s in TEMPORAL_KW | NEXT_STATE or (
            t.k == "id" and i not in self.bound and (t.s in self.var_names or t.s in self.opened_temporal))
            for i, t in enumerate(self.toks[lo:hi + 1], lo))

    def body_texts(self, names):
        return [self.norm(*p["groups"][-1]) for n in sorted(names) for p in self.names[n] if p["groups"]]

    def _graph(self):
        toks = self.toks
        self.para_refs = {n: set().union(*[self.refs(p["kw"] + 1, p["i1"]) for p in ps]) - {n}
                          for n, ps in self.names.items()}
        seed = set()
        for p in self.paras:
            if p["kind"] in ("fact", "sig"):
                seed |= self.refs(p["kw"], p["i1"])
        self.mech = self.closure(seed)  # predicates and functions the facts depend on
        # predicates the facts may use under a negation, `<=>`, a guard or the like, where
        # deleting a clause can strengthen the model
        positive = set().union(*[self.calls(*bd["group"]) for bd in self.bodies])
        unclear = {toks[i].s for p in self.paras if p["kind"] in ("fact", "sig") or p["name"] in self.mech
                   for i in range(p["kw"], p["i1"] + 1) if i in self.sites and i not in positive and i != p["at"]}
        self.unclear = self.closure(unclear & self.mech)
        self.opened_temporal = set().union(*[m.temporal_names for m in self.opened])
        direct = {n for n, ps in self.names.items() if any(self.is_temporal(p["kw"], p["i1"]) for p in ps)}
        self.temporal_names = {n for n in self.names if self.closure({n}) & direct} | self.opened_temporal
        self.run_reach, self.assert_reach = set(), set()
        for c in self.cmds:
            if c["block"]:
                rng = c["block"]
            elif c["kind"] == "check":
                if c["name"] not in self.asserts:
                    raise ParseError(f"line {c['line']}: check of unknown assert {c['name']!r}")
                rng = self.asserts[c["name"]]["body"]
            else:
                rng = None
            c["direct"] = self.refs(*rng) if rng else ({c["name"]} & set(self.names))
            c["reach"] = self.closure(c["direct"])
            c["temporal"] = bool(c["reach"] & self.temporal_names or (rng and self.is_temporal(*rng)))
            if c["kind"] == "run":
                self.run_reach |= c["reach"]
                continue
            self.assert_reach |= c["reach"]
            # predicates with clauses that both the facts and this assert depend on
            c["shared"] = sorted(c["reach"] & self.mech & self.with_clauses)
            chunks = self.clones(c["reach"])
            if c["block"]:
                c["frozen"] = f"check {self.render(*rng, c['reach'])} {c['scope']}".strip()
            else:
                fname = f"{c['name']}{SUF}"
                chunks.append(f"assert {fname} {self.render(*rng, c['reach'])}")
                c["frozen"] = f"check {fname} {c['scope']}".strip()
            c["extra"] = tuple(chunks)
            c["formula"], c["frozen_formula"] = self.render(*rng, ()), self.render(*rng, c["reach"])
            c["formula_extra"] = tuple(self.clones(c["reach"]))
            side = [self.norm(*rng)] + self.body_texts(c["reach"])
            c["side_text"] = " " + " ".join(side) + " "
            # the assert's conjuncts, each a closed formula checked on its own
            c["conjuncts"] = []
            pieces = [x for a, b in self.block_split(rng[0] + 1, rng[1] - 1)
                      for x in self.leaves(a, b, [], CONJ_KINDS)]
            for n, (lo, hi, chain) in enumerate(pieces, 1):
                direct = self.refs(lo, hi).union(*[self.refs(a, b) for _, a, b in chain])
                reach = self.closure(direct)
                text, frozen = " ".join(self.closed(chain, lo, hi)), " ".join(self.closed(chain, lo, hi, reach))
                c["conjuncts"].append({
                    "formula": text, "frozen_formula": frozen, "formula_extra": tuple(self.clones(reach)),
                    "id": f"{c['id']}/{n}", "n": n, "scope": c["scope"], "text": text,
                    "lines": [toks[lo].line, toks[hi].line], "direct": direct, "reach": reach,
                    "shared": sorted(reach & self.mech & self.with_clauses),
                    "plain": f"check {{ {text} }} {c['scope']}".strip(),
                    "frozen": f"check {{ {frozen} }} {c['scope']}".strip(),
                    "extra": tuple(self.clones(reach)), "side_text": " " + " ".join([text] + self.body_texts(reach)) + " ",
                    "canons": {self.canon(chain, lo, hi)}})
            c["canons"] = set().union(*[cj["canons"] for cj in c["conjuncts"]])
        nxt = {n for n, ps in self.names.items()
               if any(t.s in NEXT_STATE for p in ps for t in toks[p["kw"]:p["i1"] + 1])}
        self.transition_names = {n for n in self.names if self.closure({n}) & nxt}
        for cl in self.clauses:
            span = toks[cl["lo"]:cl["hi"] + 1]
            cl["refs"] = sorted(self.refs(cl["lo"], cl["hi"]))
            if (any(t.s in NEXT_STATE for t in span) or set(cl["refs"]) & self.transition_names
                    or cl["name"] in nxt):
                cl["kind"] = "transition"
            elif any(t.k == "id" and t.s in TEMPORAL_KW for t in span):
                cl["kind"] = "temporal"
            else:
                cl["kind"] = "static"
            if cl["pkind"] != "pred" or cl["name"] in self.mech:
                cl["role"] = "mechanism"
            elif cl["name"] in self.assert_reach:
                cl["role"] = "property"
            elif cl["name"] in self.run_reach:
                cl["role"] = "run-only"
            else:
                cl["role"] = "unused"
        self.has_transition = any(cl["kind"] == "transition" for cl in self.clauses)
        self.has_facts = any(bd["pkind"] != "pred" and bd["tops"] for bd in self.bodies)

    # ---- the result

    def inventory(self, prefix="", opened=()):
        """Everything above without tokens and token numbers."""
        def without(d, *keys):
            return {k: v for k, v in d.items() if k not in keys}

        bodies = []
        for bd in self.bodies:
            (lo, hi), p = bd["group"], bd["p"]
            whole = {"fact": (p["i0"], p["i1"]), "sigfact": (lo, hi)}.get(bd["pkind"])
            bodies.append({
                "para": bd["para"], "pkind": bd["pkind"], "name": bd["name"], "line": p["line"],
                "inside": (self.toks[lo].b, self.toks[hi].a),
                "erase": whole and (self.toks[whole[0]].a, self.toks[whole[1]].b),
                "tops": [{"idx": t["idx"], "a": t["a"], "b": t["b"], "leaves": [cl["id"] for cl in t["leaves"]],
                          "statements": t["statements"]} for t in bd["tops"]]})
        return Inventory(text=self.text, prefix=prefix, opened=dict(opened),
                         clauses=[without(cl, "lo", "hi", "top") for cl in self.clauses], bodies=bodies,
                         cmds=[without(c, "block", "para") for c in self.cmds], mech=self.mech, unclear=self.unclear,
                         with_clauses=self.with_clauses, has_transition=self.has_transition, has_facts=self.has_facts)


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


# --------------------------------------------------------------------------- runner

COMPILE_RE = re.compile(r"((?:Syntax|Type) error[^\n]*\n\s*[^\n]*)")
PROGRESS_RE = re.compile(r"^\s*\d+\.\s+(?:run|check)\s+(\S+)\s.*?\b(SAT|UNSAT)\s*$", re.M)


class Runner:
    """Runs Alloy on generated files; caches one result per (model text, opened files, command).

    Results are SAT, UNSAT, uncompilable, timeout or aborted.  Only a receipt written by a
    process that exited normally counts as a result; anything else is inconclusive.

    Memory: JAVA_TOOL_OPTIONS=-Xmx is set for launchers that honour it, and a run whose
    processes together pass heap + 1 GB resident is killed (aborted).  Some launchers discard the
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
        self.launched = 0
        self.check = None  # called with each generated file before Alloy solves it
        if os.path.exists(self.cache_path):
            with open(self.cache_path) as f:
                for line in f:
                    try:
                        e = json.loads(line)
                        self.cache[e["k"]] = e
                    except (ValueError, KeyError):
                        pass  # a line cut short by an interrupted run
        self.rss_limit = int((heap_gb + 1) * 2 ** 30)
        try:
            out = subprocess.run([alloy, "version"], capture_output=True, text=True, timeout=600, env=self.env)
        except (OSError, subprocess.SubprocessError) as e:
            raise ToolError(f"cannot run Alloy at {alloy!r}: {e}")
        if not out.stdout.strip():
            raise ToolError(f"cannot run Alloy at {alloy!r}: no version printed, exit {out.returncode}; "
                            + out.stderr.strip()[-300:])
        self.version = out.stdout.strip().splitlines()[0]
        self.salt = "\0".join([self.version] + [x for x in (opened_sha, solver and f"solver {solver}") if x])
        if os.path.basename(os.path.realpath(alloy)) != "alloy-capped":
            cap = "not run through alloy-capped, so no cgroup cap is set here"
        elif "cap is not in force" in out.stderr:
            cap = "WARNING: the cgroup memory cap is not in force (no systemd user slice)"
        else:
            cap = "cgroup cap in force"
        log(f"Alloy: {alloy} ({origin}); {cap}")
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
        res, pend = [None] * len(cmds), []
        for i, k in enumerate(keys):
            hit = self.cache.get(k)
            if hit and (hit["r"] != "timeout" or hit.get("t", 0) >= self.timeout):
                res[i] = {"r": hit["r"], "msg": hit.get("msg", "")}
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
            status, got, msg = self._exec(path)
            if status == "ok":
                done = [(i, {"r": got[f"referee_cmd_{i}"], "msg": ""} if f"referee_cmd_{i}" in got
                         else {"r": "aborted", "msg": "no result in receipt"}) for i in batch]
            elif status == "uncompilable":
                done = [(i, {"r": "uncompilable", "msg": msg}) for i in batch]
            elif len(batch) > 1:
                queue += [[i] for i in batch]  # one slow or crashing command: retry each on its own
                continue
            else:
                done = [(batch[0], {"r": status, "msg": msg})]
            with self.lock:
                with open(self.cache_path, "a") as f:
                    for i, r in done:
                        res[i] = r
                        if r["r"] == "aborted":
                            continue  # never cached: a rerun tries again
                        e = {"k": keys[i], "r": r["r"], "t": self.timeout}
                        if r["msg"]:
                            e["msg"] = r["msg"]
                        self.cache[keys[i]] = e
                        f.write(json.dumps(e, sort_keys=True) + "\n")
        return res

    def _exec(self, path):
        out, logp = path[:-4] + ".out", path[:-4] + ".log"
        receipt = os.path.join(out, "receipt.json")
        shutil.rmtree(out, ignore_errors=True)
        argv = ([self.nice, "-n", "10"] if self.nice else []) + [self.alloy, "exec", "-f", "-t", "none"]
        argv += (["-s", self.solver] if self.solver else []) + ["-c", "referee_cmd_*", "-o", out, path]
        t0 = last = time.time()
        with open(logp, "w") as lf:
            proc = subprocess.Popen(argv, stdout=lf, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL,
                                    start_new_session=True, env=self.env)
        with self.lock:
            self.procs.add(proc)
            self.launched += 1
        stamp, timed_out, too_big = None, False, False
        try:
            while proc.poll() is None:
                time.sleep(0.2)
                try:
                    st = os.stat(receipt)
                    now = (st.st_mtime_ns, st.st_size)
                except OSError:
                    now = None
                if now != stamp:  # the receipt grows as commands finish: each command gets a full budget
                    stamp, last = now, time.time()
                if time.time() - last > self.timeout:
                    timed_out = True
                    self._kill(proc)
                if not timed_out and group_rss(proc.pid) > self.rss_limit:
                    too_big = True
                    self._kill(proc)
            proc.wait()
        finally:
            with self.lock:
                self.procs.discard(proc)
        got, status, msg = {}, "aborted", ""
        with open(logp) as f:
            err = f.read()
        if too_big:
            msg = f"killed: resident memory above {self.rss_limit / 2 ** 30:g} GB"
        elif timed_out:
            status, msg = "timeout", f"no result within {self.timeout:g}s"
        elif proc.returncode == 0:
            try:
                with open(receipt) as f:
                    got = {k: ("SAT" if v.get("solution") else "UNSAT") for k, v in json.load(f)["commands"].items()}
                # the progress log is a second witness: a command it contradicts gets no result
                got = {k: v for k, v in got.items() if dict(PROGRESS_RE.findall(err)).get(k, v) == v}
                status = "ok"
            except (OSError, ValueError, KeyError, AttributeError) as e:
                msg = f"unreadable receipt: {e}"
        else:
            m = COMPILE_RE.search(err)
            if m and proc.returncode > 0:
                status = "uncompilable"
                msg = " ".join(m.group(1).replace(os.path.dirname(path) + os.sep, "").split())
            else:
                tail = [x for x in err.strip().splitlines() if "JAVA_TOOL_OPTIONS" not in x][-1:]
                msg = f"alloy exited {proc.returncode}: " + " ".join(tail)[:200]
        shutil.rmtree(out, ignore_errors=True)
        if status in ("ok", "uncompilable"):
            os.remove(logp)
        self.log(f"alloy {os.path.basename(path)}: {status} in {time.time() - t0:.1f}s")
        return status, got, msg

    def _kill(self, proc):
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            pass

    def kill_all(self):
        with self.lock:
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

    # ---- phase 2: no facts, splitter self-check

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
        """Parenthesise every clause; a wrong split fails to compile or changes a result."""
        m = self.m
        if self.args.skip_selfcheck or not m.clauses:
            return
        body = m.mutate([(cl["a"], cl["b"], "(" + m.text[cl["a"]:cl["b"]] + ")", None) for cl in m.clauses])
        todo = [c for c in m.cmds if c["kind"] == "run"] + self.active
        res = self.runner.run("selfcheck", body, [(c["plain"], ()) for c in todo])
        diff = [f"{c['id']}: base {c['base']}, parenthesised {r['r']}" + (f" ({r['msg']})" if r["msg"] else "")
                for c, r in zip(todo, res)
                if r["r"] != c["base"] and r["r"] not in INCONCLUSIVE and c["base"] not in INCONCLUSIVE]
        line = next((x for r in res if r["r"] == "uncompilable" for x in re.findall(r"at line (\d+)", r["msg"])), None)
        if line:  # mutants keep the line numbers of the model
            diff.append(f"look at line {line} of the model; two formulas on one line need `and` or a line break")
        # the frozen copy of an assert must say what the assert says
        todo = [c for c in self.active if c["shared"]]
        fres = self.runner.run("selfcheck-frozen", m.text, [(c["frozen"], c["extra"]) for c in todo])
        diff += [f"{c['id']}: base UNSAT, frozen copy {r['r']}" + (f" ({r['msg']})" if r["msg"] else "")
                 for c, r in zip(todo, fres) if r["r"] not in ("UNSAT",) + INCONCLUSIVE]
        if any(r["r"] in INCONCLUSIVE for r in res + fres):
            self.inconclusive.add("splitter self-check")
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
            if m.tree:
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
            return e["text"] is None or e["text"] == text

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
            "splitter_selfcheck": self.selfcheck,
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
        return (3 if rep["inconclusive"] else 1 if rep["findings"] else 0), rep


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
         f"Splitter self-check: {rep['splitter_selfcheck']['status']}.", ""]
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
    if rep["splitter_selfcheck"]["differences"]:
        L += ["", "## Splitter self-check FAILED", ""] + [f"- {d}" for d in rep["splitter_selfcheck"]["differences"]]
    if rep["inconclusive"]:
        L += ["", "## Inconclusive", ""] + [f"- {x}" for x in rep["inconclusive"]]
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


def read_opens(text, src_root, seen):
    """Fill seen: open path -> text of every locally opened module, in the order first met."""
    for name in re.findall(r"^\s*(?:private\s+)?open\s+([A-Za-z0-9_/$]+)", text, re.M):
        src = os.path.join(src_root, name + ".als")
        if name not in seen and os.path.isfile(src):
            with open(src) as f:
                seen[name] = f.read()
            read_opens(seen[name], src_root, seen)
    return seen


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


def read_model(path):
    """The Inventory of a model file and the local modules it opens."""
    try:
        with open(path) as f:
            text = f.read()
        mod = re.search(r"^\s*module\s+([A-Za-z0-9_/$]+)", text, re.M)
        prefix = os.path.dirname(mod.group(1)) if mod else ""
        src_root = os.path.abspath(os.path.dirname(path))
        for _ in [p for p in prefix.split("/") if p]:
            src_root = os.path.dirname(src_root)
        opened, libs = read_opens(text, src_root, {}), []
        for lib in reversed(opened.values()):  # a module is met before those it opens
            libs.append(Model(lib, tuple(libs)))
        return Model(text, tuple(libs)).inventory(prefix, opened)
    except OSError as e:
        raise ToolError(str(e))
    except ParseError as e:
        raise ToolError(f"{path}: {e}")


def read_tree(path, r):
    """The Inventory of a model as Alloy's own parser reads it, through the reader.Reader r."""
    import tree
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
    import tree
    import treecheck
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


def load_allow(path):
    """Entries of three kinds: {id[, text]}, {pattern}, {assert, flag[, conjunct[, text]]}, each with a reason."""
    if not path:
        return []
    try:
        with open(path) as f:
            data = json.load(f)
        for e in data:
            if not isinstance(e, dict) or not str(e.get("reason") or "").strip():
                raise ValueError(f"every entry needs a non-empty 'reason': {e!r}")
            first = [k for k in ("id", "pattern", "assert") if str(e.get(k) or "").strip()]
            if len(first) != 1 or not any(first[0] in ks and set(e) <= ks for ks in ALLOW_KEYS):
                raise ValueError(f"an entry names one 'id', one 'pattern', or an 'assert' and its 'flag': {e!r}")
            e["label"] = str(e[first[0]])
            e["text"] = None if e.get("text") is None else token_text(str(e["text"]))
            if first == ["pattern"]:
                e["re"] = re.compile(e["pattern"])
                if e["re"].fullmatch("") or e["re"].fullmatch("no such clause"):
                    raise ValueError(f"the pattern matches any text: {e!r}")
            if first == ["assert"]:
                if not str(e.get("flag") or "").strip():
                    raise ValueError(f"an 'assert' entry needs a 'flag': {e!r}")
                e["label"] += (f"/{e['conjunct']}" if "conjunct" in e else "") + f": {e['flag']}"
        return data
    except (OSError, ValueError, TypeError, re.error, ParseError) as e:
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
    ap.add_argument("--reader", choices=("text", "tree"), default="text", help=argparse.SUPPRESS)  # for the tests
    args = ap.parse_args(argv)
    runner = parser = None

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
        if args.reader == "tree":
            import reader
            try:
                parser = reader.Reader(alloy=alloy)
                m = read_tree(args.model, parser)
            except reader.ReaderError as e:
                raise ToolError(str(e))
        else:
            m = read_model(args.model)
        allow = load_allow(args.allow)
        os.makedirs(args.out, exist_ok=True)
        runner = Runner(alloy, origin, args.out, args.timeout, m.prefix, args.heap_gb, log, args.solver,
                        opened_sha(m.opened))
        if parser:
            runner.check = tree_check(m, parser)
        write_opens(m.opened, os.path.join(args.out, "mutants"))
        log(f"{len(m.cmds)} commands, {len(m.clauses)} clauses in {len(m.bodies)} blocks")
        code, rep = Referee(m, args, runner, args.model, allow).run()
        if runner.check:
            log(f"{runner.check.checker.count} generated files read back in {runner.check.seconds:.1f}s, each as it was meant")
        log(f"{runner.launched} Alloy runs; {len(rep['findings'])} findings, "
            f"{len(rep['inconclusive'])} inconclusive; report in {os.path.join(args.out, 'report.md')}")
        for x in rep["findings"]:
            print(x)
        return code
    except ToolError as e:
        print(f"alloy-referee: error: {e}", file=sys.stderr)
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
