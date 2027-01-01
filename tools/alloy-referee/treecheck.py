"""The tree check: is a file that the referee generated, as Alloy reads it, the file it meant to write?

`Checker(reading).check(doc, edits, copies, commands)` walks the tree of the model and the tree of
the generated file side by side.  The referee states its intention in nodes of the model's tree
(tree.Reading keeps them), never in characters, so an edit at a wrong place, a frozen copy that
refers to another declaration or a scope that lost a word is a difference between the trees.
"""
from tree import CALLED, TreeError, WRITTEN


class Different(TreeError):
    pass


def const(what):
    return {"c": "ExprUnary", "op": WRITTEN[what], "kids": [{"c": "ExprVar", "n": "none"}], "written": what}


def items(n, made=(), depth=0):
    """The conjuncts of a formula as (how many `;` precede it, node).  Blocks and brackets are not
    nodes of their own here.  `made`: range -> (unit, text or "") of what the referee replaced; a
    unit of several conjuncts became one constant."""
    out = []
    at = tuple(n.get("at", ()))
    if at in made:
        unit, text = made[at]
        return [(depth, const(text) if text else None, unit)]
    if n.get("op") == "TRUE" and n["c"] == "ExprConstant":  # { }
        return []
    if n.get("seq"):
        found = items(n["kids"][0], made, depth + 1)
    elif n.get("op") == "AND" and n["c"] == "ExprList" or n.get("block"):
        found = [x for k in n["kids"] for x in items(k, made, depth)]
    else:
        return [(depth, n, None)]
    for x in found:
        if x[2] is None or not any(y[2] == x[2] for y in out):
            out.append(x)
    return out


class Checker:
    def __init__(self, reading):
        self.r, self.doc = reading, reading.doc
        self.count, self.nodes = 0, 0
        for c in self.doc["commands"]:
            if str(c["label"]).startswith("referee_cmd_"):
                raise TreeError("the model has a command named referee_cmd_...; the referee needs these names")

    # ---- messages

    def where(self, n):
        at = (n or {}).get("at")
        return f" (line {1 + self.r.src.text.count(chr(10), 0, at[0])} of the model)" if at else ""

    def expect(self, ok, what, want, got, n=None):
        if not ok:
            raise Different(f"{what}{self.where(n)}: meant {want}, Alloy reads {got}")

    def name(self, n):
        return "nothing" if n is None else " ".join(str(x) for x in (n.get("op") or n["c"], n.get("n", n.get("v", ""))) if x != "")

    # ---- the whole file

    def check(self, doc, edits, copies, commands):
        """doc: the tree file of the generated file.  edits: [(unit, text)] as Reading.unit takes them.
        copies, commands: the texts that were appended; Reading knows what each was written for."""
        if "error" in doc:
            e = doc["error"]
            raise Different(f"Alloy refuses it at line {e['line']}: {' '.join(e['message'].split())}")
        self.new, self.count = doc, self.count + 1
        gone, made = set(), {}
        for unit, text in edits:
            if unit[0] == "erase":
                gone |= {d["id"] for d in self.r.erased(unit[1])}
            else:
                for at in self.r.unit(unit):
                    made.setdefault(at, (unit, text))
        # the model file itself has another name there
        self.path, self.files = ([""] + [f["path"] for f in d["files"][1:]] for d in (self.doc, doc))
        self.expect(self.path == self.files, "opened files", self.path[1:], self.files[1:])
        for a, b in zip(self.doc["files"][1:], doc["files"][1:]):
            self.expect(a["text_sha256"] == b["text_sha256"], f"opened file {a['path']}", "the same text", "another text")

        # paragraphs, in order: those of the model that were not erased, then the copies
        pairs = [(d, False) for d in self.doc["paragraphs"] if d["file"] == 0 and d["id"] not in gone]
        pairs += [(d, True) for text in copies for d in self.intent(self.r.copies, text, "paragraph")]
        new = [d for d in doc["paragraphs"] if d["file"] == 0]
        self.expect(len(pairs) == len(new), "paragraphs", len(pairs), len(new))
        self.para, self.copy, self.decl, self.copied = {}, {}, {}, {}
        for (a, frozen), b in zip(pairs, new):
            self.expect(a["kind"] == b["kind"], f"paragraph {a['name']}", a["kind"], b["kind"], a)
            (self.copy if frozen else self.para)[a["id"]] = b["id"]
            decl = self.copied if frozen else self.decl
            decl[(a.get("name_at") or a["at"])[0]] = (b.get("name_at") or b["at"])[0]
            decl.update({x["at"][0]: y["at"][0] for x, y in zip(a.get("fields", []), b.get("fields", []))})
        for (a, frozen), b in zip(pairs, new):
            self.paragraph(a, b, frozen, {} if frozen else made)

        # commands: those of the model, then those of the referee
        old, got = self.doc["commands"], doc["commands"]
        self.expect(len(got) == len(old) + len(commands), "commands", len(old) + len(commands), len(got))
        for a, b in zip(old, got):
            self.command(self.r.as_written(a), b, a["label"], a["expect"])
            self.expect(a["follows"] == b["follows"], f"command {a['label']}", a["follows"], b["follows"], a)
        for (label, text), b in zip(commands, got[len(old):]):
            self.command(self.intent(self.r.intended, text, "command"), b, label, None)
            self.expect(b["follows"] is None, f"command {label}", "a command of its own", "a follow-up")

    def intent(self, table, text, what):
        if text not in table:
            raise Different(f"{what} {text[:80]!r} was written for no part of the model")
        return table[text]

    def paragraph(self, a, b, frozen, made):
        what, local = f"{a['kind']} {a['name'] or ''}".strip() + (" (frozen copy)" if frozen else ""), {}
        self.macro = a["kind"] == "macro"
        self.expect((a["name"] or "") + (self.r.suf if frozen else "") == (b["name"] or ""), what, "its name", b["name"], a)
        for k in ("var", "private", "module", "alias"):
            self.expect(a.get(k) == b.get(k), f"{what}: {k}", a.get(k), b.get(k), a)
        if "opens" in a:
            self.expect(a["opens"] == b["opens"], what, "the same module", b["module"], a)
        if "sig" in a:
            self.expect(self.para.get(a["sig"]) == b["sig"], what, "the fact of its signature", "another", a)
        for k, name in (("params", "n"), ("fields", "name")):
            old, new = a.get(k, []), b.get(k, [])
            self.expect([(x[name], x.get("var")) for x in old] == [(x[name], x.get("var")) for x in new], f"{what}: {k}",
                        len(old), [x[name] for x in new], a)
            for x, y in zip(old, new):
                if k == "params":
                    local[x["at"][0]] = y["at"][0]
                if "bound" in x:
                    self.same(x["bound"], y["bound"], what, frozen, local, {})
        for k in ("returns", "body"):
            self.expect((k in a) == (k in b), what, f"{k} or none", "the other", a)
            if k in a:
                self.same(a[k], b[k], what, frozen, local, made)

    def command(self, want, got, label, expect):
        what = f"command {label}"
        self.macro = False
        self.expect((got["kind"], got["label"]) == (want["kind"], label), what, want["kind"], f"{got['kind']} {got['label']}")
        self.expect(got["scope"] == want["scope"], f"{what}: scope", want["scope"], got["scope"])
        self.expect(got["expect"] == expect, f"{what}: expect", expect, got["expect"])
        if want["parts"] is None:
            para = None if want["para"] is None else (self.copy if want["frozen"] else self.para).get(want["para"], want["para"])
            if want["para"] is not None and self.doc["paragraphs"][want["para"]]["file"] != 0:
                para = got["target"].get("para")  # of an opened module; its name is compared below
                self.expect(para is not None and self.new["paragraphs"][para]["name"] == self.doc["paragraphs"][want["para"]]["name"],
                            what, "its target", "another")
            self.expect(got["target"] == {"para": para}, what, f"paragraph {para}", got["target"])
            return
        self.expect(got["target"] == {"block": True}, what, "a formula", got["target"])
        if len(want["parts"]) == 1:
            new = [got["body"]]
        else:
            found = items(got["body"])
            self.expect(len(found) == 1 and found[0][1]["op"] == "IMPLIES", what, "an implication",
                        " and ".join(self.name(n) for _, n, _ in found))
            new = found[0][1]["kids"]
        for (node, frozen, made), b in zip(want["parts"], new):
            self.same(node, b, what, frozen, {}, made)

    # ---- two nodes

    def same(self, a, b, what, frozen, local, made):
        """a, a node of the model or of an intention, and b, one of the generated file, say the same."""
        old, new = [x for x in items(a, made) if x[1]], items(b)
        if len(old) != len(new):
            self.expect(False, what, f"{len(old)} formulas", f"{len(new)}", next((n for _, n, _ in old), a))
        for (d, x, _), (e, y, _) in zip(old, new):
            self.nodes += 1
            if "written" in x:
                ok = (y["c"], y.get("op")) == (x["c"], x["op"]) and y["kids"][0].get("n") == "none" and y["kids"][0]["to"] and \
                    self.new["targets"][y["kids"][0]["to"][0]]["kind"] == "builtin"
                self.expect(ok and d == e, what, f"the replacement {x['written']}", self.name(y))
                continue
            if d != e or x["c"] != y["c"] or x.get("op") != y.get("op") or x.get("v") != y.get("v") or x.get("s") != y.get("s"):
                self.expect(False, what, self.name(x), self.name(y), x)
            if "n" in x:
                self.reference(x, y, what, frozen, local)
            for p, q in self.pairs(x.get("decls", []), y.get("decls", []), what, x):
                self.expect(p["disj"] == q["disj"] and [i["n"] for i in p["names"]] == [i["n"] for i in q["names"]], what,
                            [i["n"] for i in p["names"]], [i["n"] for i in q["names"]], x)
                self.same(p["bound"], q["bound"], what, frozen, local, made)
                local.update({i["at"][0]: j["at"][0] for i, j in zip(p["names"], q["names"])})
            if "let" in x:
                self.expect(x["let"]["n"] == y["let"]["n"], what, x["let"]["n"], y["let"]["n"], x)
                local[x["let"]["at"][0]] = y["let"]["at"][0]
            for p, q in self.pairs(x.get("kids", []), y.get("kids", []), what, x):
                self.same(p, q, what, frozen, local, made)

    def pairs(self, a, b, what, n):
        self.expect(len(a) == len(b), what, f"{len(a)} parts of {self.name(n)}", len(b), n)
        return zip(a, b)

    def reference(self, a, b, what, frozen, local):
        """The same name for the same declaration; in a frozen copy, the copy of it."""
        old, new = [self.doc["targets"][i] for i in a["to"]], [self.new["targets"][i] for i in b["to"]]
        moved = frozen and any(t["kind"] in CALLED and t["file"] == 0 for t in old) or \
            frozen and not old and b["n"] == a["n"] + self.r.suf
        suf = self.r.suf if moved else ""
        self.expect(b["n"] == a["n"] + suf, what, a["n"] + suf, b["n"], a)

        def place(t):
            at = t["decl"] and t["decl"][0]
            if t["file"] != 0 or at is None:
                return at
            return self.copied.get(at) if moved else local.get(at, self.decl.get(at))

        def fits(t, u):
            return (t["kind"], t["name"] + suf, t["var"]) == (u["kind"], u["name"], u["var"]) and \
                (None if t["file"] is None else self.path[t["file"]]) == (None if u["file"] is None else self.files[u["file"]]) and \
                place(t) == (u["decl"] and u["decl"][0])

        if self.macro and len(new) < len(old):  # Alloy resolves a macro's body where the macro is used; a use is gone
            old = [next((t for t in old if fits(t, u)), old[0]) for u in new]
        self.expect(len(old) == len(new), what, f"{a['n']} to refer to {len(old)} declarations", len(new), a)
        for t, u in zip(old, new):
            self.expect(fits(t, u), what, f"{b['n']} to be the {t['kind']} {t['name']}" + (" (its copy)" if moved else ""),
                        f"{u['kind']} {u['name']} declared elsewhere" if t["name"] == u["name"] else f"{u['kind']} {u['name']}", a)
