"""The referee's inventory of a model, built from the tree file that Alloy's parser wrote.

`Reading(doc, folder, suffix).fields()` gives the fields of referee.Inventory.  What a formula is,
where it ends and what a name refers to come from the tree file (README.md, "The tree file").  This
module holds the policy: which formulas are entered to find clauses, which positions are positive,
what counts as temporal.  The text of a clause is its tokens; nothing here groups tokens.
"""
import hashlib
import os
import re

UNARY_TEMPORAL = {"ALWAYS", "EVENTUALLY", "AFTER", "BEFORE", "HISTORICALLY", "ONCE"}
TEMPORAL_KW = {w.lower() for w in UNARY_TEMPORAL} | {"until", "since", "releases", "triggered"}
NEXT_STATE = {"'", "after", ";"}  # `a ; b` is `a and after b`
# prefixes that distribute over `and`: an assert may be split into conjuncts through them
CONJ_KINDS = {"all", "let", "implies", "always", "after", "before", "historically"}
WRITTEN = {"(no none)": "NO", "(some none)": "SOME"}  # the constants that replace a formula, and their operators
CALLED = ("pred", "fun", "macro")
SIG_QUAL = {"abstract", "one", "lone", "some", "var", "private"}


class TreeError(Exception):
    pass


class Source:
    """One file: its text and tokens.  A name with slashes counts as several tokens, `!=` as one."""

    def __init__(self, path, entry):
        with open(path, encoding="utf-8") as f:
            self.text = f.read()
        if hashlib.sha256(self.text.encode()).hexdigest() != entry["text_sha256"]:
            raise TreeError(f"{path}: Alloy read another text than this file as UTF-8 (control characters, or another encoding)")
        self.words, self.at = [], []
        for a, b in entry["tokens"]:
            s = self.text[a:b]
            if s == "=" and self.words[-1:] == ["!"] and self.at[-1][1] == a:
                self.words[-1], self.at[-1] = "!=", (self.at[-1][0], b)
                continue
            for part in re.findall(r"[^/]+|/", s) if "/" in s and s[0] != '"' else [s]:
                self.words.append(part)
                self.at.append((a, a + len(part)))
                a += len(part)
        self.first = {a: i for i, (a, _) in enumerate(self.at)}
        self.last = {b: i for i, (_, b) in enumerate(self.at)}
        self.match, stack = {}, []
        for i, w in enumerate(self.words):
            if w in ("(", "[", "{"):
                stack.append(i)
            elif w in (")", "]", "}"):
                self.match[stack.pop()] = i

    def tokens(self, at):
        """First and last token of a character range."""
        return self.first[at[0]], self.last[at[1]]

    def line(self, i):
        return 1 + self.text.count("\n", 0, self.at[i][0])

    def word(self, i):
        return self.words[i] if 0 <= i < len(self.words) else ""


def nodes(x):
    """Every formula and expression in a part of the tree file."""
    todo = [x]
    while todo:
        x = todo.pop()
        if isinstance(x, dict):
            if "c" in x:
                yield x
            todo.extend(v for v in x.values() if isinstance(v, (dict, list)))
        elif isinstance(x, list):
            todo.extend(v for v in x if isinstance(v, (dict, list)))


def closure(edges, seed):
    out, todo = set(), list(seed)
    while todo:
        x = todo.pop()
        if x not in out:
            out.add(x)
            todo.extend(edges.get(x, ()))
    return out


class Reading:
    def __init__(self, doc, folder, suffix):
        self.doc, self.folder, self.suf, self.targets = doc, folder, suffix, doc["targets"]
        self.files = [None if f["role"] == "library" else Source(os.path.join(folder, f["path"]), f) for f in doc["files"]]
        self.src = self.files[0]
        # for treecheck.py: what a generated text was written for, in nodes of the model's tree
        self.intended = {}  # command -> as in _intend
        self.copies = {}  # appended paragraph -> the paragraph of the tree file that it copies
        self.pieces = {}  # (paragraph id, top, n) -> one of the statements of a top: (node, chain, its clauses)
        self._paragraphs()
        self._references()
        self._commands()
        self._clauses()
        self._graph()

    # ---- paragraphs of the model file

    def _paragraphs(self):
        src, self.paras, used, sigs = self.src, [], set(), {}
        for d in self.doc["paragraphs"]:
            if d["file"] != 0:
                continue
            kw, i1 = src.tokens(d["at"])
            kind, name = d["kind"], d["name"]
            if kind == "sigfact":
                head = sigs[d["sig"]]
                head.setdefault("fact", d["body"])
                head["parts"].append(d)
                continue
            if kind == "sig":
                if src.word(kw - 1) == "," and self.paras and i1 == self.paras[-1]["i1"]:  # `sig A, B { ... }`
                    self.paras[-1]["names"].append(name)
                    self.paras[-1]["parts"].append(d)
                    sigs[d["id"]] = self.paras[-1]
                    continue
                if src.word(kw - 1) != "sig":
                    continue  # a member of an enum
                kw -= 1
            elif kind not in CALLED + ("fact", "assert"):
                continue
            i0 = kw
            while src.word(i0 - 1) in (SIG_QUAL if kind == "sig" else {"private"}):
                i0 -= 1
            p = {"kind": kind, "names": [name], "kw": kw, "i0": i0, "i1": i1, "line": src.line(i0), "parts": [d],
                 "body": d.get("body"), "site": src.tokens(d["name_at"])[1] if d.get("name_at") else None}
            sigs[d["id"]] = p
            self.paras.append(p)
        for p in self.paras:
            name = p["names"][0]
            if p["kind"] == "sig":
                name = "sig:" + ",".join(n.rpartition("/")[2] for n in p["names"])
            # the id is unique in the file; the name is what references use, and overloads share it
            at, again = f"{name or p['kind']}@L{p['line']}", 1
            p["id"] = at if name is None or name in used else name
            while p["id"] in used:
                again += 1
                p["id"] = f"{at}.{again}"
            p["name"] = name if name and p["kind"] not in ("fact", "assert") else p["id"]
            used.add(p["id"])
        self.by_doc = {d["id"]: p for p in self.paras for d in p["parts"]}
        self.names = {}  # name -> every predicate, function or macro declared with it
        for p in self.paras:
            if p["kind"] in CALLED:
                self.names.setdefault(p["name"], []).append(p)

    def _references(self):
        """self.sites: token -> name, for every reference to a predicate, function or macro of the model
        file; self.changing: tokens of names whose value changes over time."""
        edges, moving = {}, set()  # paragraphs of all files: what they call; what looks at change
        variable = {t["name"].rpartition("/")[2] for t in self.targets if t["var"]}
        uses = []  # file, paragraph or None, token, the targets
        for d in self.doc["paragraphs"] + self.doc["commands"]:
            src, key = self.files[d["file"]], d["id"] if "id" in d else None
            lo, hi = src.tokens(d["at"])
            if key is not None and (TEMPORAL_KW | NEXT_STATE) & set(src.words[lo:hi + 1]):
                moving.add(key)
            for n in nodes({k: v for k, v in d.items() if k not in ("at", "target")}):
                if n["c"] == "ExprVar":
                    uses.append((d["file"], key, src.tokens(n.get("raw", n["at"]))[1], n, [self.targets[i] for i in n["to"]]))
        self.sites, self.changing = {}, set()
        for file, key, i, n, to in uses:
            called = {t["para"] for t in to if t["kind"] in CALLED and t["para"] is not None}
            edges.setdefault(key, set()).update(called)
            word = n["n"].rpartition("/")[2]
            if any(t["var"] for t in to) or not to and word in variable:
                moving.add(key)
                if file == 0:
                    self.changing.add(i)
            # a name that Alloy's tree leaves open may be a reference: never read it as "not a predicate"
            if file == 0 and (called & set(self.by_doc) or not to) and word in self.names:
                self.sites[i] = word
        self.moving = {k for k in edges.keys() | moving if k is not None and closure(edges, {k}) & moving}
        for file, key, i, n, to in uses:
            if file == 0 and any(t["file"] and t["para"] in self.moving for t in to):
                self.changing.add(i)
        for p in self.paras:
            if p["kind"] in CALLED:
                self.sites[p["site"]] = p["name"]

    # ---- texts

    def frozen(self, i, rename):
        return self.src.words[i] + (self.suf if self.sites.get(i) in rename else "")

    def norm(self, lo, hi):
        return " ".join(self.src.words[lo:hi + 1])

    def render(self, lo, hi, rename):
        """Source of a token range with references to the names in `rename` given the frozen suffix."""
        out, pos = [], self.src.at[lo][0]
        for i in range(lo, hi + 1):
            out += [self.src.text[pos:self.src.at[i][0]], self.frozen(i, rename)]
            pos = self.src.at[i][1]
        return "".join(out)

    def one_line(self, lo, hi):
        """Source of a token range on one line: no comments, a space wherever tokens were apart."""
        at = self.src.at
        return "".join((" " if i > lo and at[i][0] > at[i - 1][1] else "") + self.src.words[i] for i in range(lo, hi + 1))

    def closed(self, chain, lo, hi, rename=()):
        """A piece wrapped back in its binders and guards: a closed formula, as token strings."""
        out = []
        for kind, span, _ in chain:
            out += [self.frozen(i, rename) for i in range(span[0], span[1] + 1)] if span else [kind]
            if kind in ("all", "some", "let") and out[-1] != "|":
                out.append("|")
            out.append("(")
        return out + [self.frozen(i, rename) for i in range(lo, hi + 1)] + [")"] * len(chain)

    # ---- clauses

    def extent(self, n):
        """Tokens of a node; of a synthetic one, those of its children."""
        if "at" in n:
            return self.src.tokens(n["at"])
        ends = [self.extent(k) for k in n["kids"]]
        return min(a for a, _ in ends), max(b for _, b in ends)

    def whole(self, n, lo, hi):
        """Extent with the brackets directly around it, inside lo..hi."""
        a, b = self.extent(n)
        while a > lo and b < hi and self.src.words[a - 1] in ("(", "{") and self.src.match[a - 1] == b + 1:
            a, b = a - 1, b + 1
        return a, b

    def enter(self, n, lo, hi, chain, kinds):
        """Finest conjuncts of one level below a formula, or [] when its policy is not to be entered."""
        op, kid = n.get("op"), (n.get("kids") or [None])[-1]

        def body(kind, b=None, after=hi):  # a formula behind the prefix that ends before token b
            a = self.extent(n)[0]
            b = b or self.whole(kid, a, after)[0]
            if kinds is not None and kind not in kinds:
                return []
            return self.leaves(kid, b, after, chain + [(kind, (a, b - 1), n)], kinds)

        if n.get("block"):
            a, b = self.extent(n)
            return self.leaves(kid, a + 1, b - 1, chain, kinds)
        if op == "AND":
            return [x for k in n["kids"] for x in self.item(k, lo, hi, chain, kinds)]
        if n.get("seq"):
            return self.item(n, lo, hi, chain, kinds)
        _, end = self.extent(n)
        if n["c"] == "ExprQt" and op in ("ALL", "SOME"):
            return body(op.lower(), after=end)
        if n["c"] == "ExprLet":
            while kid["c"] == "ExprLet" and "at" not in kid:
                kid = kid["kids"][-1]
            return body("let", after=end)
        if op == "IMPLIES":
            return body("implies", after=end)
        if n["c"] == "ExprUnary" and op in UNARY_TEMPORAL:
            return body(op.lower(), self.extent(n)[0] + 1, end)
        return []

    def item(self, n, lo, hi, chain, kinds):
        """Clauses of one operand of a conjunction."""
        if not n.get("seq"):
            return self.leaves(n, *self.whole(n, lo, hi), chain, kinds)
        n = n["kids"][0]  # the right side of a `;`
        return self.leaves(n, *self.whole(n, lo, hi), chain + [("after", None, None)], kinds)

    def leaves(self, n, lo, hi, chain, kinds=None):
        """Finest conjuncts of the formula n, whose text with its brackets is lo..hi, as
        (node, first token, last token, chain).  The chain lists the prefixes the piece sits under,
        outermost first, as (kind, tokens or None, node); `kinds` limits those that are entered."""
        sub = self.enter(n, lo, hi, chain, kinds)
        return sub if len(sub) > 1 else [(n, lo, hi, chain)]

    def tops(self, body):
        """The formulas of a block as (first token, last token, operands of the conjunction).  Alloy
        keeps one flat list; operands stay together that are joined by a word or share a bracket."""
        src, (lo, hi) = self.src, self.extent(body)
        if not body.get("block"):  # { }
            return []
        kid = body["kids"][0]
        group, out = {}, []  # token -> the bracket directly inside the block that it is in
        i = lo + 1
        while i < hi:
            end = src.match.get(i, i)
            group.update({j: i for j in range(i, end + 1)} if end > i else {})
            i = end + 1
        last = None
        for n in kid["kids"] if kid.get("op") == "AND" else [kid]:
            a, b = self.extent(n["kids"][0] if n.get("seq") else n)
            if last is not None:
                joined = last in group and group[last] == group.get(a) or any(
                    src.words[j] in ("and", "&&", ";") and j not in group for j in range(last + 1, a))
                if not joined:
                    start = group.get(a, a)
                    out[-1][1] = start - 1
                    out.append([start, None, []])
            else:
                out.append([lo + 1, None, []])
            out[-1][2].append(n)
            last = b
        out[-1][1] = hi - 1
        return out

    def top_leaves(self, top, kinds=None):
        lo, hi, operands = top
        if len(operands) == 1 and not operands[0].get("seq"):
            return self.leaves(operands[0], lo, hi, [], kinds)
        return [x for n in operands for x in self.item(n, lo, hi, [], kinds)]

    def statement(self, chain, lo, hi, leaves):
        """A piece as a closed formula that names its clauses: "words" joined by spaces is the
        formula, each word a (text, clause id or None); "single": one clause covers the piece."""
        words = self.closed(chain, lo, hi)
        first = len(words) - len(chain) - (hi - lo + 1)
        out, i = [(" ".join(words[:first]), None)], lo
        for cl in leaves:
            out += [(" ".join(words[first + i - lo:first + cl["lo"] - lo]), None), (cl["text"], cl["id"])]
            i = cl["hi"] + 1
        out.append((" ".join(words[first + i - lo:]), None))
        return {"words": [x for x in out if x[0]], "single": [(cl["lo"], cl["hi"]) for cl in leaves] == [(lo, hi)]}

    def _clauses(self):
        src, self.bodies, self.clauses, self.units = self.src, [], [], {}
        for p in self.paras:
            body = p["fact"] if p["kind"] == "sig" and "fact" in p else p["body"] if p["kind"] in ("fact", "pred") else None
            if not body:
                continue
            kind = "sigfact" if p["kind"] == "sig" else p["kind"]
            lo, hi = self.extent(body)
            whole = {"fact": (p["i0"], p["i1"]), "sigfact": (lo, hi)}.get(kind)
            bd = {"para": p["id"], "pkind": kind, "name": p["name"] if kind == "pred" else None, "line": p["line"],
                  "inside": (src.at[lo][1], src.at[hi][0]), "erase": whole and (src.at[whole[0]][0], src.at[whole[1]][1]),
                  "tops": []}
            n = 0
            for ti, top in enumerate(self.tops(body)):
                found = []
                for node, a, b, chain in self.top_leaves(top):
                    n += 1
                    found.append({
                        "id": f"{p['id']}#{n}", "para": p["id"], "name": bd["name"], "pkind": kind, "node": node, "lo": a, "hi": b,
                        "a": src.at[a][0], "b": src.at[b][1], "lines": [src.line(a), src.line(b)],
                        "context": [k for k, _, _ in chain], "text": self.norm(a, b), "chain": chain,
                        # a fact of a signature speaks of `this` and has no closed form
                        "canon": (f"in {p['id']}: " if kind == "sigfact" else "") + self.canon(chain, node)})
                self.clauses += found
                for k, (node, a, b, chain) in enumerate(self.top_leaves(top, CONJ_KINDS)):
                    self.pieces[p["id"], ti, k] = node, chain
                self.units["top", p["id"], ti] = top[2]
                self.units.update({("clause", cl["id"]): [cl["node"]] for cl in found})
                bd["tops"].append({
                    "idx": ti, "a": src.at[top[0]][0], "b": src.at[top[1]][1], "leaves": [cl["id"] for cl in found],
                    "statements": None if kind == "sigfact" else [
                        self.statement(chain, a, b, [cl for cl in found if a <= cl["lo"] and cl["hi"] <= b])
                        for _, a, b, chain in self.top_leaves(top, CONJ_KINDS)]})
            self.bodies.append(bd)
            self.units["inside", p["id"]] = [body]
        self.with_clauses = {bd["name"] for bd in self.bodies if bd["name"] and bd["tops"]}

    # ---- one text for formulas that differ only in layout, brackets, bound names or the spelling of a comparison

    def canon(self, chain, node):
        bound = {}

        def decls(ds):
            out = []
            for d in ds:
                over = shape(d["bound"])
                for x in d["names"]:
                    bound[tuple(x["at"])] = f"_v{len(bound) + 1}"
                    out.append(f"{bound[tuple(x['at'])]}:{'disj ' if d['disj'] else ''}{over}")
            return ", ".join(out)

        def head(n):
            """What a quantifier, let or implication puts around its body."""
            if n["c"] == "ExprQt":
                return f"{n['op']} {decls(n['decls'])}"
            if n["c"] == "ExprLet":
                value = shape(n["kids"][0])
                bound[tuple(n["let"]["at"])] = f"_v{len(bound) + 1}"
                return f"LET {bound[tuple(n['let']['at'])]}={value}"
            return f"{n['op']} {shape(n['kids'][0])}"  # IMPLIES

        def shape(n):
            op, kids = n.get("op"), n.get("kids", [])
            if n["c"] == "ExprVar":
                for t in (self.targets[i] for i in n["to"][:1]):
                    return bound.get(tuple(t["decl"] or ()), t["name"] if t["kind"] == "var" else f"{t['kind']} {t['name']} {t['decl']}")
                return n["n"]
            if op == "NOOP" or op == "AND" and len(kids) == 1:
                return shape(kids[0])
            if n["c"] in ("ExprQt", "ExprLet") or op == "IMPLIES":
                return f"{head(n)} ({shape(kids[-1])})"
            if op in ("NO", "SOME") and n["c"] == "ExprUnary":
                op, parts = "EQUALS" if op == "NO" else "NOT_EQUALS", [shape(kids[0]), "builtin none None"]
            else:
                parts = [shape(k) for k in kids]
            if op in ("EQUALS", "NOT_EQUALS"):
                parts.sort()
            return f"{op or n['c']}({', '.join(parts)}){n.get('v', n.get('s', ''))}"

        def wrap(i):  # the chain from its i-th prefix on, in the same words as the whole formula would have
            if i == len(chain):
                return shape(node)
            kind, _, n = chain[i]
            if n is None or n["c"] == "ExprUnary":
                return f"{kind.upper()}({wrap(i + 1)})"
            heads = [head(n)]
            while n["kids"][-1]["c"] == "ExprLet" and "at" not in n["kids"][-1]:
                n = n["kids"][-1]
                heads.append(head(n))
            return " (".join(heads) + f" ({wrap(i + 1)}" + ")" * len(heads)

        return wrap(0)

    # ---- the reference graph

    def call(self, n):
        """Token of the name when a formula is a call `P` or `P[...]`, else None."""
        lo, _ = self.extent(n)
        while n["c"] == "ExprBadJoin":
            n = n["kids"][1]
        if n["c"] != "ExprVar":
            return None
        first, i = self.src.tokens(n.get("raw", n["at"]))
        return i if first == lo and i in self.sites else None  # not `x.P`

    def calls(self, n):
        """Tokens of the predicate calls that stand in a provably positive position of a formula:
        making such a call false can only make the formula false.  Silent on anything unclear."""
        op, kids = n.get("op"), n.get("kids", [])
        if (n.get("block") or op in ("AND", "OR") or n["c"] == "ExprUnary" and op in UNARY_TEMPORAL
                or n["c"] == "ExprQt" and op in ("ALL", "SOME")):
            return set().union(*map(self.calls, kids))
        if n["c"] == "ExprLet" or op == "IMPLIES":
            return self.calls(kids[1])
        if n["c"] == "ExprITE":
            return self.calls(kids[1]) | self.calls(kids[2])
        return {self.call(n)} - {None}

    def is_wrapper(self, n):
        """A clause that only calls a predicate which has clauses of its own."""
        while n["c"] == "ExprQt" and n["op"] == "ALL":
            n = n["kids"][0]
        i = self.call(n)
        return i is not None and i == self.extent(n)[0] and self.sites[i] in self.with_clauses

    def refs(self, lo, hi):
        return {self.sites[i] for i in range(lo, hi + 1) if i in self.sites}

    def clones(self, reach):
        """Frozen copies of the predicates and functions in `reach` (a closed set of names)."""
        out = []
        for p in self.paras:
            if p["kind"] in CALLED and p["name"] in reach:
                out.append(self.render(p["i0"], p["i1"], reach))
                self.copies[out[-1]] = p["parts"]
        return out

    def is_temporal(self, lo, hi):
        """Does the text look at more than one state, or at state that changes?"""
        return any(self.src.words[i] in TEMPORAL_KW | NEXT_STATE or i in self.changing for i in range(lo, hi + 1))

    def body_texts(self, names):
        bodies = [p["body"] for n in sorted(names) for p in self.names[n]]
        return [self.norm(*self.extent(b)) for b in bodies if self.src.word(self.extent(b)[0]) == "{"]

    def _commands(self):
        src, self.cmds = self.src, []
        for d in self.doc["commands"]:
            lo, _ = src.tokens(d["at"])
            at, end = src.tokens(d["target_at"])
            kw = lo + 2 * d["labelled"]
            block = (at, end) if d["target"].get("block") else None
            # `run name { ... }` names the command, not a predicate
            name = src.words[end if not block else at - 1] if not block or at - 1 > kw else None
            scope = [i for i in range(end + 1, len(src.words)) if src.at[i][1] <= d["scope_at"][1]]
            c = {"index": len(self.cmds), "kind": d["kind"], "label": src.words[lo] if d["labelled"] else None, "name": name,
                 "scope": self.one_line(scope[0], scope[-1]) if scope else "", "expect": d["expect"], "line": src.line(lo)}
            c["plain"] = f"{d['kind']} {src.text[slice(*d['target_at'])] if block else name} {c['scope']}".strip()
            c["id"] = c["label"] or name or f"{d['kind']}@L{c['line']}"
            c["block"], c["body"] = block, d.get("body")
            c["doc"] = d
            c["assert"] = self.by_doc.get(d["target"].get("para"))
            self.cmds.append(c)
        ids = [c["id"] for c in self.cmds]
        for c in self.cmds:
            if ids.count(c["id"]) > 1:
                c["id"] = f"{c['id']}#{c['index']}"

    def _graph(self):
        src = self.src
        para_refs = {n: set().union(*[self.refs(p["kw"], p["i1"]) for p in ps]) - {n} for n, ps in self.names.items()}
        facts = [p for p in self.paras if p["kind"] in ("fact", "sig")]
        self.mech = closure(para_refs, set().union(*[self.refs(p["kw"], p["i1"]) for p in facts]))
        # predicates the facts may use under a negation, `<=>`, a guard or the like, where
        # deleting a clause can strengthen the model
        positive = set().union(*[self.calls(b) for p in self.paras for b in [p.get("fact") or p["body"]]
                                 if b and p["kind"] in ("fact", "sig", "pred")])
        unclear = {self.sites[i] for p in facts + [p for n in self.mech for p in self.names[n]]
                   for i in range(p["kw"], p["i1"] + 1) if i in self.sites and i not in positive and i != p["site"]}
        self.unclear = closure(para_refs, unclear & self.mech)
        temporal = {p["name"] for k, p in self.by_doc.items() if k in self.moving and p["kind"] in CALLED}
        run_reach, assert_reach = set(), set()
        for c in self.cmds:
            target, block, body = c.pop("assert"), c.pop("block"), c.pop("body")
            if c["kind"] == "check" and not block:
                if not target:
                    raise TreeError(f"line {c['line']}: check of an assert that is not in the model file")
                body = target["body"]
            rng = self.extent(body) if body else None
            c["direct"] = self.refs(*rng) if rng else {c["name"]} & set(self.names)
            c["reach"] = closure(para_refs, c["direct"])
            c["temporal"] = bool(c["reach"] & temporal or (rng and self.is_temporal(*rng)))
            self.intended[c["plain"]] = self.as_written(c["doc"])
            self._intend(f"run {{}} {c['scope']}".strip(), c, [], kind="run")
            if c["kind"] == "run":
                run_reach |= c["reach"]
                continue
            assert_reach |= c["reach"]

            def shared(reach):  # predicates with clauses that both the facts and this assert depend on
                return sorted(reach & self.mech & self.with_clauses)

            chunks, frozen = self.clones(c["reach"]), self.render(*rng, c["reach"])
            c["formula"], c["frozen_formula"], c["formula_extra"] = self.render(*rng, ()), frozen, tuple(chunks)
            if block:
                c["frozen"] = f"check {frozen} {c['scope']}".strip()
            else:
                chunks.append(f"assert {c['name']}{self.suf} {frozen}")
                c["frozen"] = f"check {c['name']}{self.suf} {c['scope']}".strip()
                self.copies[chunks[-1]] = target["parts"]
                self.intended[c["frozen"]] = {**self.as_written(c["doc"]), "frozen": True}
            if block:
                self._intend(c["frozen"], c, [(body, True, {})])
            c["node"] = body
            c["shared"], c["extra"] = shared(c["reach"]), tuple(chunks)
            c["side_text"] = " " + " ".join([self.norm(*rng)] + self.body_texts(c["reach"])) + " "
            # the assert's conjuncts, each a closed formula checked on its own
            c["conjuncts"] = []
            pieces = [x for top in self.tops(body) for x in self.top_leaves(top, CONJ_KINDS)]
            for n, (node, lo, hi, chain) in enumerate(pieces, 1):
                direct = self.refs(lo, hi).union(*[self.refs(*span) for _, span, _ in chain if span])
                reach = closure(para_refs, direct)
                text, frozen = " ".join(self.closed(chain, lo, hi)), " ".join(self.closed(chain, lo, hi, reach))
                extra, closed = tuple(self.clones(reach)), self.wrapped(chain, node)
                c["conjuncts"].append({
                    "formula": text, "frozen_formula": frozen, "formula_extra": extra, "id": f"{c['id']}/{n}", "n": n,
                    "scope": c["scope"], "text": text, "lines": [src.line(lo), src.line(hi)], "direct": direct,
                    "reach": reach, "shared": shared(reach), "plain": f"check {{ {text} }} {c['scope']}".strip(),
                    "frozen": f"check {{ {frozen} }} {c['scope']}".strip(), "extra": extra,
                    "side_text": " " + " ".join([text] + self.body_texts(reach)) + " ", "canons": {self.canon(chain, node)}, "chain": chain, "node": closed})
                self._intend(c["conjuncts"][-1]["plain"], c, [(closed, False, {})])
                self._intend(c["conjuncts"][-1]["frozen"], c, [(closed, True, {})])
            c["canons"] = set().union(*[cj["canons"] for cj in c["conjuncts"]])
        stepping = {n for n, ps in self.names.items() if any(NEXT_STATE & set(src.words[p["kw"]:p["i1"] + 1]) for p in ps)}
        transitions = {n for n in self.names if closure(para_refs, {n}) & stepping}
        for cl in self.clauses:
            words = set(src.words[cl["lo"]:cl["hi"] + 1])
            cl["refs"] = sorted(self.refs(cl["lo"], cl["hi"]))
            cl["wrapper"] = self.is_wrapper(cl["node"])
            after = ("after", None, None) in cl["chain"]
            if after or NEXT_STATE & words or set(cl["refs"]) & transitions or cl["name"] in stepping:
                cl["kind"] = "transition"
            else:
                cl["kind"] = "temporal" if TEMPORAL_KW & words else "static"
            if cl["pkind"] != "pred" or cl["name"] in self.mech:
                cl["role"] = "mechanism"
            else:
                cl["role"] = ("property" if cl["name"] in assert_reach else
                              "run-only" if cl["name"] in run_reach else "unused")

    # ---- intentions, for the tree check

    def _intend(self, text, c, parts, kind="check"):
        """The command `text` has the scope of c and a block: one formula, or `first implies second`.
        A part is (node, whether it is a frozen copy, replaced ranges as in treecheck.items)."""
        empty = {"c": "ExprConstant", "op": "TRUE"}
        self.intended[text] = {"kind": kind, "scope": c["doc"]["scope"], "frozen": False, "para": None,
                               "parts": parts or [(empty, False, {})]}

    def as_written(self, d):
        """A command of the model file as an intention."""
        block = d["target"].get("block")
        return {"kind": d["kind"], "scope": d["scope"], "frozen": False, "para": None if block else d["target"]["para"],
                "parts": [(d["body"], False, {})] if block else None}

    def intend_implied(self, text, by, piece, left_out, frozen):
        """`check { (by) implies (piece) }`: by, a command's or conjunct's id; left_out, clauses made true."""
        c, cj = next((c, cj) for c in self.cmds if "conjuncts" in c for cj in [c] + c["conjuncts"] if cj["id"] == by)
        node, chain = self.pieces[piece]
        made = {at: (("clause", i), "(no none)") for i in left_out for at in self.unit(("clause", i))}
        self._intend(text, c, [(cj["node"], frozen, {}), (self.wrapped(chain, node), False, made)])

    def wrapped(self, chain, node):
        """The tree of closed(): the node under the prefixes of its chain."""
        for kind, _, n in reversed(chain):
            if n is None or n["c"] == "ExprUnary":
                node = {"c": "ExprUnary", "op": kind.upper(), "kids": [node]}
                continue
            heads = [n]
            while heads[-1]["kids"][-1]["c"] == "ExprLet" and "at" not in heads[-1]["kids"][-1]:
                heads.append(heads[-1]["kids"][-1])
            for h in reversed(heads):
                node = {**{k: v for k, v in h.items() if k not in ("at", "raw")}, "kids": h["kids"][:-1] + [node]}
        return node

    def unit(self, unit):
        """Ranges of the nodes that a unit of the referee's edits consists of."""
        def flat(n):
            if "at" in n:
                return [tuple(n["at"])]
            return [x for k in n["kids"] for x in flat(k)]
        return [x for n in self.units[unit] for x in flat(n)]

    def erased(self, para):
        """Paragraphs of the tree file that disappear when a fact is removed."""
        p = next(p for p in self.paras if p["id"] == para)
        return [d for d in p["parts"] if d["kind"] in ("fact", "sigfact")]

    # ---- the result

    def fields(self):
        files = self.doc["files"]
        prefix = os.path.dirname(files[0]["module"] or "")
        root = os.path.normpath(os.path.join(self.folder, *[".." for p in prefix.split("/") if p]))
        opened = {}
        for f, src in zip(files, self.files):
            if f["role"] == "local":
                name = os.path.relpath(os.path.join(self.folder, f["path"]), root)
                if name.startswith(".."):
                    raise TreeError(f"opens {f['path']}, outside the directory that the module name points to")
                opened[name[:-len(".als")]] = src.text
        def data(xs):
            return [{k: v for k, v in x.items() if k not in ("lo", "hi", "chain", "node", "doc")} for x in xs]

        cmds = [{**c, "conjuncts": data(c["conjuncts"])} if "conjuncts" in c else c for c in data(self.cmds)]
        return dict(text=self.src.text, prefix=prefix, opened=opened,
                    clauses=data(self.clauses), bodies=self.bodies, cmds=cmds, mech=self.mech, unclear=self.unclear, with_clauses=self.with_clauses,
                    has_transition=any(cl["kind"] == "transition" for cl in self.clauses),
                    has_facts=any(bd["pkind"] != "pred" and bd["tops"] for bd in self.bodies))
