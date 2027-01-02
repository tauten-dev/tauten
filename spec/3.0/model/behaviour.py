#!/usr/bin/env python3
"""Does the machine of Server.als do what the Lean machine of P07Server does?

Reads what Behaviour.lean printed: worlds, trees of events, and after each event the baselines, the releases, the phases, the ledger, the old
inputs, and the report with its count. Gives Server.als each state with the next event, and compares what it makes of them. A sequence
starts with the empty state. So where no step differs, no sequence of these events does.

  behaviour.py DUMP --out DIR [--part K/N] [--atoms N] [--model FILE]      exit 1 on a difference, 2 without an answer
"""
import argparse, os, re, sys
from alloy import run
HERE = os.path.dirname(os.path.abspath(__file__))

def read(path):
    """-> [(name, server, world, nodes)]; world: {"tools": [...], commit: [lines]}, nodes: {id: (parent, event, facts)}"""
    trees = []
    for line in open(path):
        w = line.split()
        if not w: continue
        if w[0] == "tree": trees.append((w[1], w[2:], {}, {})); continue
        _, _, world, nodes = trees[-1]
        if w[0] == "tools": world["tools"] = w[1].split(",")
        elif w[0] == "commit": at = world[w[1]] = [w]
        elif w[0] == "state": at = (None if w[2] == "-" else int(w[2]), [], set()); nodes[int(w[1])] = at; facts = at
        elif w[0] == "event": facts[1].extend(w[1:])
        elif nodes and w[0] != "steps": facts[2].add(line.rstrip("\n"))
        elif w[0] != "steps": at.append(w)
    return trees

def safe(text): return re.sub(r"\W", "_", text)

STATE = {"on": "Run->Commit", "tier": "Run->Tier", "phase": "Run->Phase", "again": "Run->Claim->Task", "records": "Run->Record", "confirmed": "Run->Claim->Point",
         "erred": "Run", "reads": "State", "baseline": "Run", "merged": "Run", "tagged": "Run", "input_": "Claim->Point", "ledgerC": "Run->Claim->Failure", "ledgerD": "Run->Claim->Failure",
         "readOf": "Commit", "looserRead": "Basis->Kind->Claim", "listedRead": "Run->Claim->Failure",
         "from": "State", "op": "Op", "ofCommit": "Commit", "atTier": "Tier", "ofRun": "Run", "found": "Record", "errors": "Yes", "rightKey": "Yes", "rightRun": "Yes", "rules": "Rules"}
DESIGN = dict(stores="StoresAll", binds="Unsettled", drops="PartedOrLess", counts="Baseline", hears="Running", accepts_="Passed", byName="Yes", agree="Yes",
              replayed_="Yes", onlyOnce="Yes", lastTier="Yes", wasBaseline="Yes")
TASK = r"\d+\.\d+\.\d+\.\w+"

# Where a step may differ: what Server.als makes of it against what the Lean machine made. What an acknowledgement adds is compared by
# what was read, for the Lean side keeps one of two that are the same.
PARTS = {"runs": "s.on != nextOn[s] or s.tier != nextTier[s]", "phase": "s.phase != nextPhase[s]", "merged": "s.baseline != nextBaseline[s] or s.merged != nextMerged[s]",
         "again": "s.again != nextAgain[s]", "confirmed": "s.confirmed != nextConfirmed[s]", "records": "s.records != nextRecords[s]", "errors": "s.erred != nextErred[s]",
         "reads": "(acknowledges[s] implies no r: s.reads | r.readOf = nowRead[s] and r.looserRead = nowLooser[s] and r.listedRead = nowListed[s]) "
                  "and not (not acknowledges[s] and s.reads = s.from.reads) or s.from.reads not in s.reads or some s.reads - s.from.reads and not acknowledges[s]",
         "ledger": "s.ledgerC != rowsOf[s, TierC] or s.ledgerD != rowsOf[s, TierD]", "released": "s.tagged != nextTagged[s]",
         "looser": "some about[s] and s.lean_looser != unreadLooser[s, target[s]]",
         "listed": "some about[s] and some q: Run, k: Claim, f: Failure | not (q->k->f in s.lean_listedC iff q->TierC->k->f in listed[s, about[s]]) "
                   "or not (q->k->f in s.lean_listedD iff q->TierD->k->f in listed[s, about[s]])",
         "count": "some about[s] and s.lean_count != #(distinct[s, about[s]])"}

class Batch:
    """Some steps, the states that they start from, and atoms for all values in them. What is given stands as one equation for each
    relation, with a constant on its right side: that fixes the relation before the solver starts."""
    def __init__(self, tools):
        self.tools, self.atoms, self.rows, self.commits = tools, {}, {}, {}
        self.given, self.asked, self.names, self.words, self.by_n = {}, {}, {}, {}, {}
        for p in ("1", "2", "3", "7"): self.point(p)
        self.claim("0"); self.claim("1"); self.grant = self.ev("H:all:1:"); self.run("0")
    def atom(self, sig, name, **fields):
        if name not in self.atoms:
            self.atoms[name] = sig
            for f, values in fields.items(): self.rows.setdefault(f, []).extend(f"{name}->{v}" for v in values)
        return name
    def point(self, p): return self.atom("Point", "P" + p)
    def points(self, text): return ["P1", "P2", "P3", "P7", "PBeyond"] if text == "all" else [self.point(p) for p in text.split(",")]
    def hash(self, h): return self.atom("Hash", "H" + h)
    def claim(self, c): return self.atom("Claim", "C" + c)
    def run(self, n): return self.atom("Run", "U" + n)
    def bases(self, text): return [["Rule", "Sampler", "Explorer", "Replayer", "Verifier", "Kernel"][int(b)] for b in text.split(",")]
    def asms(self, text): return [self.atom("Asm", "A" + a) for a in text.split(",") if a]
    def ev(self, text):
        k = text.split(":")
        if k[0] == "R": return self.atom("Refuted", "R" + k[1], witness=self.points(k[1]))
        return self.atom("Held", "E" + safe(text), cover=self.points(k[1]), base=self.bases(k[2]), assumes=self.asms(k[3]))
    def minimum(self, text):
        if text in "WS": return {"W": "Waived", "S": "Structural"}[text]
        k = text.split(":")
        return self.atom("Need", "M" + safe(text), owes=self.points(k[1]), admits=self.bases(k[2]), allows=self.asms(k[3]))
    def promise(self, text):
        m, d, g, k, *b = text.split("/")
        if b != ["0", "0", "0"]: sys.exit("bounds are compared in correspond.py")
        return self.atom("Promise", "Q" + safe(text), meaning=[self.hash(m)], domain=[self.hash(d)], generator=[self.hash(g)], min=[self.minimum(k)],
                         names=["L0"], commands=["L0"], depth=["L0"])
    def task(self, text):
        e, _, _, p = text.split("."); name = "T" + safe(text); self.words[name] = text
        purpose = {"E": "Evidence", "F": "Fresh"}.get(p) or self.atom("Replay", "I" + p, input=self.points(p))
        return self.atom("Task", name, engine=[self.atom("Engine", "G" + e)], purpose=[purpose])
    def record(self, c, t, e): return self.atom("Record", safe(f"D{c}_{t}_{e}"), claim=[self.claim(c)], task=[self.task(t)], ev=[self.ev(e)])
    def failure(self, text):
        k, _, v = text.partition(":")
        if k == "IsUnanswered": self.task(v)
        elif v: self.point(v)
        return k if not v else "F" + {"IsRefuted": "r_P" + v, "IsUnresolved": "u_P" + v, "IsUnanswered": "s_T" + safe(v)}[k]
    def commit(self, world, n):
        """The atom of a commit with all that is said of it, with the commits behind it. Two with one content are one atom."""
        lines = world[n]; _, _, agreed, *behind = lines[0]
        behind = [self.commit(world, b) for b in behind[0].split(",")] if behind else []
        key = (n, agreed, tuple(behind), tuple(map(tuple, lines[1:])))
        if key not in self.commits:
            f = {k: [] for k in ("unread", "promise", "early", "asks", "code", "accepts", "fails", "fixed", "relaxed", "passesOld")}
            for w in lines[1:]:
                if w[0] == "promise": f["promise"].append(f"{self.claim(w[2])}->{self.promise(w[3])}")
                elif w[0] == "unread": f["unread"].append(f"{w[2]}->{self.claim(w[3])}")
                elif w[0] == "early": f["early"].append(f"{self.claim(w[2])}->{self.minimum(w[3])}")
                elif w[0] == "asks":
                    if w[2] not in ("TierC", "TierD"): sys.exit("a job at a tier that the server does not run")
                    f["asks"].append(f"{w[2]}->{self.claim(w[3])}->{self.task(w[4])}")
                elif w[0] == "code": f["code"].append(f"{self.claim(w[2])}->{self.atom('Code', 'O' + w[3])}")
                elif w[0] in ("accepts", "fails"): f[w[0]].append(f"{self.claim(w[2])}->{self.point(w[3])}")
                elif w[0] in ("fixed", "relaxed") and w[2] != "not": f[w[0]].append(f"{self.claim(w[3])}->{self.hash(w[4])}")
                elif w[0] == "old": f["passesOld"].append(f"{self.claim(w[2])}->{self.promise(w[3])}->{self.point(w[4])}")
                else: sys.exit(f"not copied: {w}")
            self.commits[key] = self.atom("Commit", f"N{n}_{len(self.commits)}", behind=behind, **f)
        return self.commits[key]
    def reading(self, words, by_n):
        """The atom that keeps what was read once: a state of its own, with nothing else in it."""
        name = "V" + by_n[words[1]] + safe(" ".join(words[2:]))
        if name not in self.given:
            rows = {"readOf": [by_n[words[1]]], "looserRead": [], "listedRead": []}
            for x in filter(None, words[2].split(";")):
                b, k, c = x.split(","); rows["looserRead"].append(f"{b if b == 'Empty' else self.run(b)}->{k}->{self.claim(c)}")
            for x in filter(None, words[3].split(";")):
                r, c, f = x.split(",", 2); rows["listedRead"].append(f"{self.run(r)}->{self.claim(c)}->{self.failure(f)}")
            self.given[name] = rows
        return name
    def state(self, tree, t, i):
        """The state after node `i`, with the event that led to it."""
        name, (_, server, world, nodes) = f"S{t}_{i}", tree
        if name in self.given: return name
        by_n = {n: self.commit(world, n) for n in world if n != "tools"}
        self.by_n[name] = by_n
        rules = {**DESIGN, **dict(x.split("=") for x in server)}
        rows = {k: [] for k in STATE}
        rows["rules"] = [self.atom("Rules", "Z" + safe("_".join(server)), **{k: [v] if v != "Phase" else ["Running", "Passed", "Failed", "Stopped"] for k, v in rules.items() if v})]
        for x in nodes[i][2]:
            w = x.split(" ")
            if w[0] == "on": rows["on"].append(f"{self.run(w[1])}->{by_n[w[2]]}")
            elif w[0] in ("tier", "phase"): rows[w[0]].append(f"{self.run(w[1])}->{w[2]}")
            elif w[0] == "again": rows["again"].append(f"{self.run(w[1])}->{self.claim(w[2])}->{self.task(w[3])}")
            elif w[0] == "confirmed": rows["confirmed"].append(f"{self.run(w[1])}->{self.claim(w[2])}->{self.point(w[3])}")
            elif w[0] == "record": rows["records"].append(f"{self.run(w[1])}->{self.record(*w[2:])}")
            elif w[0] in ("erred", "baseline", "merged", "tagged"): rows[w[0]].append(self.run(w[1]))
            elif w[0] == "ledger": rows["ledger" + w[2][-1]].append(f"{self.run(w[1])}->{self.claim(w[3])}->{self.failure(w[4])}")
            elif w[0] == "read": rows["reads"].append(self.reading(w, by_n))
        self.given[name] = rows
        return name
    def step(self, tree, t, i):
        _, _, world, nodes = tree; parent, e, facts = nodes[i]
        before, name = self.state(tree, t, parent), self.state(tree, t, i)
        rows = self.given[name]; rows["from"] = [before]; rows["op"] = [e[0]]
        by_n = self.by_n[name]
        if e[0] == "Start": rows["ofCommit"] = [by_n[e[1]]]; rows["atTier"] = [e[2]]
        else: rows["ofRun"] = [self.run(e[1])]
        if e[0] == "Admit":
            rows["found"] = [self.record(*e[2:5])]; rows["rightKey"] = ["Yes"] * (e[5] == "1"); rows["rightRun"] = ["Yes"] * (e[6] == "1")
        if e[0] == "Confirm": rows["input_"] = [f"{self.claim(e[2])}->{self.point(e[3])}"]
        if e[0] == "Complete" and e[2] == "1": rows["errors"] = ["Yes"]
        self.asked[name] = facts
    def size(self): return len(self.atoms) + len(self.given) + 2 * sum(s == "Point" for s in self.atoms.values()) + sum(s == "Task" for s in self.atoms.values()) + 95
    def text(self, model):
        kinds = {}
        for n, s in self.atoms.items(): kinds.setdefault(s, []).append(n)
        kinds["State"] = list(self.given); kinds["Run"].sort()
        rows = dict(self.rows)
        for s, given in self.given.items():
            for f, values in given.items(): rows.setdefault(f, []).extend(f"{s}->{v}" for v in values)
        kinds["Point"].append("PBeyond"); points, tasks = kinds["Point"], kinds.get("Task", [])
        kinds["IsRefuted"] = ["Fr_" + p for p in points]; kinds["IsUnresolved"] = ["Fu_" + p for p in points]; kinds["IsUnanswered"] = ["Fs_" + t for t in tasks]
        rows["witnessed"] = [f"F{k}_{p}->{p}" for k in "ru" for p in points]; rows["silent"] = [f"Fs_{t}->{t}" for t in tasks]
        kinds["Level"] = ["L0"]
        for s, facts in self.asked.items():
            for w in (x.split(" ") for x in facts):
                if w[0] == "looser": rows.setdefault("lean_looser", []).append(f"{s}->{w[1] if w[1] == 'Empty' else self.run(w[1])}->{w[2]}->{self.claim(w[3])}")
                elif w[0] == "listed": rows.setdefault("lean_listed" + w[2][-1], []).append(f"{s}->{self.run(w[1])}->{self.claim(w[3])}->{self.failure(w[4])}")
                elif w[0] == "count": rows.setdefault("lean_count", []).append(f"{s}->{int(w[1]) - sum(x.startswith('looser ') for x in facts)}")
        seen = {"lean_looser": "Basis->Kind->Claim", "lean_listedC": "Run->Claim->Failure", "lean_listedD": "Run->Claim->Failure", "lean_count": "Int"}
        rows = {**rows, "most": [f"Grant->{self.grant}"]}
        sets = {"Beyond": ["PBeyond"], "ToolPin": ["C1"], "Served": ["H" + x for x in self.tools if "H" + x in self.atoms],
                "Agreed": [a for k, a in self.commits.items() if k[1] == "1"]}
        nexts = [f"{a}->{b}" for a, b in zip(kinds["Run"], kinds["Run"][1:])]
        out = [with_constants(model, rows, sets), f"fun afterRun: Run -> Run {{ {' + '.join(nexts) or 'none->none'} }}"]
        out += [f"one sig {', '.join(ns)} extends {s} {{}}" for s, ns in kinds.items() if ns]
        out += [constant(f, "State->" + t, rows.get(f, [])) for f, t in seen.items()]
        out.append(f"fun asked: set State {{ {' + '.join(self.asked)} }}")
        out.append("abstract sig Part {} one sig " + ", ".join("differs_" + p for p in PARTS) + " extends Part {}\none sig Out { differs: Part -> State }")
        out.append("fun target[s: State]: lone Run { some s.ofRun implies s.ofRun else order_max[s.on.Commit] }\nfun about[s: State]: lone Commit { target[s].(s.on) }")
        out.append("fact { Out.differs = " + "\n  + ".join(f"differs_{p} -> {{ s: asked | {f} }}" for p, f in PARTS.items()) + " }")
        n = {s: len(x) for s, x in kinds.items() if x}
        out.append("Batch: run {} for 0 but 4 Int, " + ", ".join(f"exactly {k} {s}" for s, k in n.items()))
        return "\n".join(out) + "\n"

def constant(name, type_, rows):
    return f"fun {name}: {type_ if '->' in type_ else 'set ' + type_} {{ {' + '.join(dict.fromkeys(rows)) or '->'.join(['none'] * (type_.count('->') + 1))} }}"

def with_constants(model, rows, sets):
    """Defs.als and Server.als as one module, in which what a batch gives is no longer a relation that the solver looks for: each field
    is a function with one constant value, and so are the sets and the order of the runs. Nothing else of the two texts is changed."""
    text = model
    text = re.sub(r"/\*.*?\*/", "", text, flags=re.S)
    text = re.sub(r"^(module|open) .*$", "", text, flags=re.M).replace("order/", "order_")
    funs = []
    def sig(m):
        names, body = m[1].split(","), m[3]
        for d in re.finditer(r"([\w, \n]+):\s*([^,]+)", body):
            kind = re.sub(r"\b(one|lone|some|set)\s+", "", d[2]).strip()
            for f in d[1].replace("\n", " ").split(","):
                if f.strip(): funs.append(constant(f.strip(), f"{names[0].strip()} -> {kind}", rows.pop(f.strip(), [])))
        return f"sig {m[1]}{m[2]}{{}}"
    text = re.sub(r"\bsig ([\w, \n]+?)((?: extends \w+)?\s*)\{([^{}]*:[^{}]*)\}", sig, text)
    for name, atoms in sets.items():
        text, k = re.subn(rf"(?:one )?sig {name} in (\w+) {{}}", lambda m: f"fun {name}: set {m[1]} {{ {' + '.join(atoms) or 'none'} }}", text)
        if k != 1: sys.exit(f"no set {name} in the model")
    return "\n".join(["module Batch", text, *funs, "pred lte[a, b: Level] { a = b }",   # every bound is the same one here
                      "fun order_prevs[r: Run]: set Run { r.^(~afterRun) }",
                      "fun order_max[rs: set Run]: lone Run { { r: rs | no r.^afterRun & rs } }", "fun order_min[rs: set Run]: lone Run { { r: rs | no r.^(~afterRun) & rs } }"])

def cut(trees, limit):
    """Batches of steps, as many as fit under the limit of atoms that relations of arity 4 set. Many traces begin alike: a step between the
    same two states, of the same commits and on the same server, is taken once."""
    batch, seen = None, set()
    for t, (_, server, world, nodes) in enumerate(trees):
        whole = {}
        def content(n):
            if n not in whole: whole[n] = (tuple(map(tuple, world[n])), tuple(content(b) for b in (world[n][0][3].split(",") if len(world[n][0]) > 3 else [])))
            return whole[n]
        for i, (parent, e, facts) in nodes.items():
            if parent is None or e[0] == "Start" and e[2] in ("TierA", "TierB"): continue   # no run of the server: the Lean machine refuses it
            commits = {x.split(" ")[2] for x in facts if x.startswith("on ")} | ({e[1]} if e[0] == "Start" else set())
            key = (tuple(server), frozenset(nodes[parent][2]), tuple(e), frozenset(facts), tuple((n, content(n)) for n in sorted(commits)))
            if key in seen: continue
            seen.add(key)
            if batch is None or batch.size() > limit - 12 or batch.tools != world["tools"]:
                if batch: yield batch
                batch = Batch(world["tools"])
            batch.step(trees[t], t, i)
    yield batch

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("dump"); ap.add_argument("--out", required=True); ap.add_argument("--part", default="0/1")
    ap.add_argument("--atoms", type=int, default=210); ap.add_argument("--show", type=int, default=1); ap.add_argument("--mutants", type=int, metavar="N", help="each Nth of mutants.py")
    a = ap.parse_args()
    trees = read(a.dump)
    if not trees or any(len(t[3]) < 3 for t in trees): print("no answer from Lean"); return 2
    k, n = map(int, a.part.split("/")); states = facts = 0; found = {}
    batches = [b for i, b in enumerate(cut(trees, a.atoms)) if i % n == k]
    model = "\n".join(open(f"{HERE}/{n}.als").read() for n in ("Defs", "Server"))
    if a.mutants:
        from mutants import SERVER
        missed = 0
        for x, y in SERVER[::a.mutants]:
            if x not in model: sys.exit(f"not in the model: {x}")
            texts = ((f"Mutant{i}", b.text(model.replace(x, y, 1))) for i, b in enumerate(batches))
            at = next((i for i, fields in enumerate(run(texts, a.out)) if fields["differs"]), None)
            missed += at is None; print("MISSED" if at is None else "seen  ", at, repr(x), "->", repr(y), flush=True)
        return 1 if missed else 0
    files = ((f"Batch{i}", b.text(model)) for i, b in enumerate(batches))
    for i, fields in enumerate(run(files, a.out)):
        batch = batches[i]; states += len(batch.asked); facts += sum(map(len, batch.asked.values()))
        for _, part, s in fields["differs"]:
            t, node = map(int, s[1:].split("_")); found.setdefault((node, t), set()).add(part[8:])
    print(f"{len(trees)} trees, {states} steps in {len(batches)} batches, {facts} facts in Lean, {len(found)} steps differ")
    for (node, t), parts in sorted(found.items())[:a.show]:
        path, j = [], node
        while j is not None: path.append(" ".join(trees[t][3][j][1])); j = trees[t][3][j][0]
        print(f"{trees[t][0]} {' '.join(trees[t][1])}: {', '.join(sorted(parts))}\n  " + "\n  ".join(path[::-1][1:] + ["Lean: " + x for x in sorted(trees[t][3][node][2])]))
    return 1 if found else 0
if __name__ == "__main__": sys.exit(main())
