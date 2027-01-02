#!/usr/bin/env python3
"""Do the Alloy copies of the design's definitions give the answers of the Lean text?

One list of small cases is written out twice: as a Lean file, which the design's own definitions evaluate, and as an
Alloy file, which pins the same values as atoms and lets the copy in Defs4.als answer. The two answers are compared as
sets of facts. Exit 1 on any difference, 2 if one side gave no answer.

  correspond.py --design DIR --out OUT [--defs old|FILE] [--mutants]

--design   a built copy of spec/3.0/lean of the design
--defs     `old`: the rules of the third round
--mutants  change one word of a definition at a time: every change has to show
"""
import argparse, itertools, os, shutil, subprocess, sys
import xml.etree.ElementTree as ET
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.abspath(HERE + "/../../../..")

# ---------------------------------------------------------------- the values
COV = {"some": [0], "more": [0, 1], "all": None}
ASM = [[], [7]]
EVS, MINS = {}, {"Waived": None, "Structural": None}
for w in (0, 1): EVS[f"R{w}"] = ("ref", w)
for (c, b, a) in itertools.product(COV, (1, 4), (0, 1)): EVS[f"H_{c}_{b}_{a}"] = ("held", c, b, ASM[a])
for (c, b, a) in itertools.product(COV, ((5,), (4, 5)), (0, 1)): MINS[f"N_{c}_{len(b)}_{a}"] = (c, b, ASM[a])
BASE = {1: "Sampler", 4: "Verifier", 5: "Kernel"}
P0 = dict(meaning=1, domain=1, generator=1, min="N_more_2_0", bounds=(1, 1, 1))
PROMISES = {"P_base": {}, "P_meaning": dict(meaning=2), "P_domain": dict(domain=2), "P_generator": dict(generator=2),
            "P_weaker": dict(min="N_some_2_0"), "P_stronger": dict(min="N_all_2_0"), "P_other": dict(min="N_some_1_0"),
            "P_waived": dict(min="Waived"), "P_structural": dict(min="Structural"), "P_names": dict(bounds=(0, 1, 1)),
            "P_commands": dict(bounds=(1, 0, 1)), "P_depth": dict(bounds=(1, 1, 0)), "P_larger": dict(bounds=(2, 2, 2))}
PROMISES = {k: {**P0, **v} for k, v in PROMISES.items()}
TASKS = {"T_a": (1, 1, "evidence"), "T_b": (4, 2, "evidence"), "T_f": (1, 3, "fresh"), "T_r": (3, 4, 0)}   # engine, id, purpose
C = {"C1": 1, "C2": 2}
LOW, MID, FULL = "H_some_4_0", "H_more_4_0", "H_all_4_0"
OWED = ("C1", "N_more_2_0")
# obligations, plan, records, errors
JUDGE = {
 "j_met": ([OWED], [("C1", "T_b")], [("C1", "T_b", MID)], 0),
 "j_error": ([OWED], [("C1", "T_b")], [("C1", "T_b", MID)], 1),
 "j_low": ([OWED], [("C1", "T_b")], [("C1", "T_b", LOW)], 0),
 "j_wrong_engine": ([OWED], [("C1", "T_a")], [("C1", "T_a", "H_all_1_0")], 0),
 "j_assumes": ([OWED], [("C1", "T_b")], [("C1", "T_b", "H_all_4_1")], 0),
 "j_assumes_allowed": ([("C1", "N_more_2_1")], [("C1", "T_b")], [("C1", "T_b", "H_all_4_1")], 0),
 "j_no_end": ([OWED], [("C1", "T_a"), ("C1", "T_b")], [("C1", "T_b", MID)], 0),
 "j_fresh_no_end": ([OWED], [("C1", "T_f"), ("C1", "T_b")], [("C1", "T_b", MID)], 0),
 "j_conflict": ([("C1", "N_some_2_0")], [("C1", "T_b")], [("C1", "T_b", MID), ("C1", "T_b", FULL)], 0),
 "j_refuted": ([OWED], [("C1", "T_a"), ("C1", "T_b")], [("C1", "T_b", MID), ("C1", "T_a", "R1")], 0),
 "j_refuted_fresh": ([OWED], [("C1", "T_f"), ("C1", "T_b")], [("C1", "T_b", MID), ("C1", "T_f", "R0")], 0),
 "j_refuted_twice": ([OWED], [("C1", "T_a"), ("C1", "T_b")], [("C1", "T_b", "R0"), ("C1", "T_a", "R1")], 0),
 "j_nothing": ([], [], [], 0), "j_waived": ([("C1", "Waived")], [], [], 0), "j_structural": ([("C1", "Structural")], [], [], 0),
 "j_waived_refuted": ([("C1", "Waived"), ("C2", "Structural")], [("C1", "T_r")], [("C1", "T_r", "R0")], 0),
 "j_waived_replay_lost": ([("C1", "Waived"), ("C2", "Structural")], [("C1", "T_r")], [], 0),
 "j_structural_refuted": ([("C1", "Structural")], [("C1", "T_r")], [("C1", "T_r", "R0")], 0),
 "j_two": ([OWED, ("C2", "N_all_2_0")], [("C1", "T_b"), ("C2", "T_b")], [("C1", "T_b", MID), ("C2", "T_b", MID)], 0),
 "j_refuted_not_owed": ([OWED], [("C1", "T_b")], [("C1", "T_b", MID), ("C2", "T_b", "R0")], 0),
 "j_no_plan": ([OWED], [], [], 0),
}
# the claims about one function, and what is owed for them
FN = {"f_none": [], "f_both": [OWED, ("C2", "Waived")], "f_waived": [("C1", "Waived")], "f_structural": [("C1", "Structural")],
      "f_mixed": [("C1", "Structural"), ("C2", "Waived")]}
# a commit: promises, tasks, records of its qualification, a fixed hash, a relaxation. Pairs of base and candidate.
def one(p="P_base", t=("T_b",), r=(("T_b", MID),), fixed=1, rel=None): return ({"C1": p}, {"C1": list(t)}, {"C1": list(r)}, fixed, rel)
gone = ({}, {}, {}, 1, None)
MAN = {"m_same": (one(), one()), "m_gone": (one(), gone), "m_gone_no_record": (one(r=()), gone), "m_new": (gone, one()),
 **{f"m_{p}": (one(), one(p)) for p in PROMISES if p != "P_base"}, "m_from_weaker": (one("P_weaker"), one()),
 "m_task_gone": (one(t=("T_a", "T_b")), one()), "m_task_new": (one(), one(t=("T_a", "T_b"))),
 "m_shown_less": (one(r=(("T_b", FULL),)), one()), "m_shown_more": (one(), one(r=(("T_b", FULL),))),
 "m_shown_base": (one(r=(("T_a", "H_more_1_0"),)), one()), "m_shown_asm": (one(), one(r=(("T_b", "H_more_4_1"),))),
 "m_fresh_gone": (one(r=(("T_b", MID), ("T_f", "H_all_1_0"))), one()),
 "m_fresh_less": (one(r=(("T_b", MID), ("T_f", "H_more_1_0"))), one(r=(("T_b", MID), ("T_f", "H_some_1_0")))),
 "m_fresh_only": (one(r=(("T_f", "H_more_1_0"),)), one(r=())),
 "m_two_in_one": (one(r=(("T_b", FULL),)), one("P_meaning")), "m_three_in_one": (one(t=("T_a", "T_b"), r=(("T_b", FULL),)), one("P_names")),
 "m_fixed": (one(), one(fixed=2)), "m_fixed_gone": (one(), one(fixed=None)), "m_fixed_new": (one(fixed=None), one()),
 "m_relaxed": (one(), one(rel=1)), "m_relaxed_other": (one(rel=1), one(rel=2)), "m_relaxed_gone": (one(rel=1), one()),
}
# entry: promise, tasks, code, witness or None; candidate: promise or None, tasks, code, accepted points;
# code of the acknowledged commit ("no": no acknowledgement); does the old statement pass (None: it cannot be built)
B, TB = "P_base", ["T_b"]
LED = {
 "l_kept": (B, TB, 1, 0, B, TB, 1, [0], "no", False),
 "l_gone": (B, TB, 1, 0, None, [], 1, [0], "no", False),
 "l_gone_unmet": (B, TB, 1, None, None, [], 1, [0], "no", None),
 "l_gone_fixed": (B, TB, 1, 0, None, [], 2, [0], "no", True),
 "l_gone_unmet_fixed": (B, TB, 1, None, None, [], 2, [0], "no", True),
 "l_gone_not_built": (B, TB, 1, 0, None, [], None, [0], "no", None),
 "l_task": (B, ["T_a", "T_b"], 1, None, B, TB, 1, [0], "no", None),
 "l_not_accepted": (B, TB, 1, 1, B, TB, 1, [0], "no", False),
 "l_unmet_accepts_none": (B, TB, 1, None, B, TB, 1, [], "no", None),
 "l_stronger": (B, TB, 1, None, "P_stronger", TB, 1, [0], "no", None),
 "l_weaker": (B, TB, 1, None, "P_weaker", TB, 1, [0], "no", None),
 "l_bounds": (B, TB, 1, None, "P_depth", TB, 1, [0], "no", None),
 "l_read": (B, TB, 1, 0, None, [], 1, [0], 1, False),
 "l_read_other_code": (B, TB, 1, 0, None, [], 1, [0], 2, False),
 "l_read_gone_code": (B, TB, 1, 0, None, [], None, [0], None, None),
 "l_read_then_back": (B, TB, 1, 0, B, TB, 1, [0], None, False),
 "l_read_other_now": (B, TB, 1, 0, B, TB, 2, [0], 3, False),
}

# ---------------------------------------------------------------- Lean
def ls(xs): return "[" + ", ".join(xs) + "]"
def lean():
    def cov(c): return ".all" if COV[c] is None else f"(.only (.of {COV[c]}) (by decide))"
    def ev(k):
        e = EVS[k]
        return f"(.refuted {e[1]})" if e[0] == "ref" else f"(.held {cov(e[1])} {e[2]} (.of {e[3]}))"
    def mn(k):
        if MINS[k] is None: return "." + k.lower()
        c, b, a = MINS[k]
        return f"(.need {cov(c)} (.of {list(b)}) (.of {a}))"
    def pr(k):
        p = PROMISES[k]
        return f"⟨{p['meaning']}, {p['domain']}, {p['generator']}, {mn(p['min'])}, {p['bounds']}⟩"
    def jb(c, t):
        e, i, p = TASKS[t]
        return f"⟨{C[c]}, ⟨{e}, {i}, 0, {f'(.replay {p})' if isinstance(p, int) else '.' + p}⟩⟩"
    def rc(c, t, e): return f"⟨{jb(c, t)}, {ev(e)}⟩"
    def ob(o): return ls(f"({C[c]}, {mn(m)})" for c, m in o)
    def ids(ts): return f"(.of {[TASKS[x][1] for x in ts]})"
    def opt(x): return "none" if x is None else f"(some {str(x).lower()})"
    def man(s):
        p, t, r, f, rel = s; e = []
        for c in p:
            e += [f"(⟨.promise, {C[c]}⟩, .promise {pr(p[c])})", f"(⟨.tasks, {C[c]}⟩, .tasks {ids(t[c])})",
                  f"(⟨.shown, {C[c]}⟩, .shown (.ofRun {C[c]} (lasting {ls(rc(c, *q) for q in r[c])})))"]
        if f: e.append(f"(⟨.gate, 1⟩, .fixed {f})")
        if rel: e.append(f"(⟨.relaxation, 1⟩, .relaxation {rel})")
        return ls(e)
    L = ["""import Spec3.P07Ledger
open Spec3 Spec3.Judge Spec3.Ledger
open Spec3.Ratchet (Man Promise AtLeast Shown lasting countedWith mark)
namespace Cases
def out (r : String) (xs : List String) (b : Bool) : List String := if b then [String.intercalate " " (r :: xs)] else []
def judged (n : String) (obs : List Ob) (J : Plan) (R : List Record) (X : List Err) : List String :=
  out "green" [n] (judge obs J R X == .green) ++ ((failures obs J R).flatMap fun f => match f.2 with
    | .refuted w => out "refuted" [n, s!"C{f.1}", s!"P{w}"] true
    | .unmet => out "unmet" [n, s!"C{f.1}"] true)
def kinds : Ratchet.Kind → String
  | .promise => "KPromise" | .tasks => "KTasks" | .shown => "KShown" | .relaxation => "KRelaxation" | _ => "KFixed"
def compared (n : String) (b c : Man) : List String :=
  (countedWith mark b c).flatMap fun k => out "counted" [n, kinds k.kind, s!"C{k.subject}"] true
def ledger (n : String) (x : What) (t : Tree) (codes : List (Option Nat)) (old : Option Bool) : List String :=
  let e : Ledger.Entry := ⟨1, x⟩
  let b : Book := ⟨[e], codes.map fun c => ⟨fun _ => c, [e]⟩⟩
  out "parted" [n] (parted t e) ++ out "settled" [n] (settled b.acks t e) ++
    out "listed" [n] (!(b.listed (fun _ => old) t).isEmpty) ++ out "replayed" [n] (!(b.replays 3 0 t).isEmpty)"""]
    for name, ty, pool, show in (("evs", "Ev", EVS, ev), ("mins", "Min", MINS, mn), ("proms", "Promise", PROMISES, pr)):
        L.append(f"def {name} : List (String × {ty}) := " + ls(f'("{k}", {show(k)})' for k in pool))
    out = ['evs.flatMap fun a => evs.flatMap fun b => out "evLe" [a.1, b.1] (evLe a.2 b.2)',
           'mins.flatMap fun a => mins.flatMap fun b => out "minLe" [a.1, b.1] (a.2.le b.2)',
           'evs.flatMap fun a => mins.flatMap fun b => out "meets" [a.1, b.1] (meets a.2 b.2)',
           'proms.flatMap fun a => proms.flatMap fun b => out "atLeast" [a.1, b.1] (decide (AtLeast (.promise a.2) (.promise b.2)))']
    for n, (o, j, r, x) in JUDGE.items():
        out.append(f'judged "{n}" {ob(o)} {ls(jb(*q) for q in j)} {ls(rc(*q) for q in r)} {ls(["1"] * x)}')
    for n, o in FN.items(): out.append(f'out "unchecked" ["{n}"] (unchecked [1] (fun _ => 1) {ob(o)} == [1])')
    for n, (b, c) in MAN.items(): out.append(f'compared "{n}" {man(b)} {man(c)}')
    for n, (ep, et, ec, w, cp, ct, cc, acc, ack, old) in LED.items():
        m = ls([f"(⟨.promise, 1⟩, .promise {pr(cp)})", f"(⟨.tasks, 1⟩, .tasks {ids(ct)})"] if cp else [])
        fl = ".unmet" if w is None else f".refuted {w}"
        out.append(f'ledger "{n}" ⟨1, {pr(ep)}, {ids(et)}, {opt(ec)}, {fl}⟩ ⟨{m}, fun _ => {opt(cc)}, fun _ w => '
                   f'({acc} : List Nat).contains w⟩ {ls([] if ack == "no" else [opt(ack)])} {opt(old)}')
    L += [f"def part{i} : List String := {x}" for i, x in enumerate(out)]
    L.append('#eval IO.println (String.intercalate "\\n" (' + " ++ ".join(f"part{i}" for i in range(len(out))) + "))")
    return "\n".join(L + ["end Cases"]) + "\n"

# ---------------------------------------------------------------- Alloy
def alloy():
    def u(xs, arity=1): return " + ".join(xs) or "->".join(["none"] * arity)
    def pts(c): return "Point" if COV[c] is None else u(f"P{i}" for i in COV[c])
    def asm(a): return "A7" if a else "none"
    def k(x): return "none" if x in (None, "no") else f"K{x}"
    A = ["""module Cases
open Defs4
one sig P0, P1 extends Point {}
one sig A7 extends Asm {}
one sig C1, C2, X extends Claim {}
one sig X1 extends Err {}
one sig H1, H2 extends Hash {}
one sig L0, L1, L2 extends Level {}
one sig R_0 extends Replay {} { input = P0 }
abstract sig Code {} one sig K1, K2, K3 extends Code {}
fact { Point = P0 + P1 + Beyond  lte[L0, L1]  lte[L1, L2]  Level = L0 + L1 + L2 }
abstract sig JCase, FCase, MCase, LCase {}"""]
    for n, e in EVS.items():
        A.append(f"one sig {n} extends Refuted {{}} {{ witness = P{e[1]} }}" if e[0] == "ref" else
                 f"one sig {n} extends Held {{}} {{ cover = {pts(e[1])}  base = {BASE[e[2]]}  assumes = {asm(e[3])} }}")
    for n, m in MINS.items():
        if m: A.append(f"one sig {n} extends Need {{}} {{ owes = {pts(m[0])}  admits = {u(BASE[b] for b in m[1])}  allows = {asm(m[2])} }}")
    for n, p in PROMISES.items():
        A.append(f"one sig {n} extends Promise {{}} {{ meaning = H{p['meaning']}  domain = H{p['domain']}  generator = H{p['generator']}  min = {p['min']}  "
                 + "  ".join(f"{f} = L{b}" for f, b in zip(("names", "commands", "depth"), p["bounds"])) + " }")
    for n, (e, _, p) in TASKS.items():
        A.append(f"one sig {n} extends Task {{}} {{ engine = {({**BASE, 3: 'Replayer'})[e]}  purpose = {'R_0' if p == 0 else p.capitalize()} }}")
    # the values of a case stand in the calls, and not in fields: that keeps the relations small
    def ob(o): return u((f"{c}->{m}" for c, m in o), 2)
    O = {r: [] for r in ("green", "refuted", "unmet", "unchecked", "counted", "parted", "settled", "listed", "replayed")}
    def holds(r, n, f): O[r].append(f"{{ x: {n} | {f} }}")
    for kind, cases in (("JCase", JUDGE), ("FCase", FN), ("MCase", MAN), ("LCase", LED)):
        A += [f"one sig {n} extends {kind} {{}}" for n in cases]
    for n, (o, j, r, x) in JUDGE.items():
        plan, recs = u((f"{c}->{t}" for c, t in j), 2), u(("->".join(q) for q in r), 3)
        holds("green", n, f"green[{ob(o)}, {plan}, {recs}, {'X1' if x else 'none'}]")
        O["refuted"].append(f"{n} -> refutations[{ob(o)}, {recs}]")
        O["unmet"].append(f"{n} -> unmet[{ob(o)}, {plan}, {recs}]")
    for n, o in FN.items(): O["unchecked"].append(f"unchecked[{n}, {u((f'{c}->{n}' for c, _ in o), 2)}, {ob(o)}]")
    for n, pair in MAN.items():
        (bp, bt, br, bf, bx), (cp, ct, cr, cf, cx) = [
            (u((f"{c}->{v}" for c, v in p.items()), 2), u((f"{c}->{v}" for c in t for v in t[c]), 2), u((f"{c}->{a}->{e}" for c in r for a, e in r[c]), 3),
             u([f"C1->H{f}"] if f else [], 2), u([f"C1->H{x}"] if x else [], 2)) for p, t, r, f, x in pair]
        O["counted"].append(f"{n} -> lost[{cp}, {bp}, {ct}, {bt}, {cr}, {br}, {cf}, {bf}, {cx}, {bx}]")
    for n, (ep, et, ec, w, cp, ct, cc, acc, ack, old) in LED.items():
        wit, rest = "none" if w is None else f"P{w}", f"{cp or 'none'}, {u(ct)}, {u(f'P{i}' for i in acc)}, {ep}, {u(et)}"
        st = f"settled[{'none' if ack == 'no' else 'X'}, {k(ack)}, {k(cc)}, {k(ec)}]"
        holds("parted", n, f"parted[{rest}, {wit}]"); holds("settled", n, st)
        holds("listed", n, f"onList[{{ y: X | {st} }}, {rest}, {wit}, {'X' if old is True else 'none'}]")
        holds("replayed", n, f"replayed[{{ y: X | {st} }}, {cp or 'none'}, {u(f'P{i}' for i in acc)}, {wit}]")
    A.append("""one sig Out {
  o_evLe: Ev -> Ev, o_minLe: Min -> Min, o_meets: Ev -> Min, o_atLeast: Promise -> Promise,
  o_green: set JCase, o_refuted: JCase -> Claim -> Point, o_unmet: JCase -> Claim, o_unchecked: set FCase,
  o_counted: MCase -> Kind -> Claim, o_parted, o_settled, o_listed, o_replayed: set LCase
}
fact { Out.o_evLe = { a, b: Ev | evLe[a, b] } }
fact { Out.o_minLe = { a, b: Min | minLe[a, b] } }
fact { Out.o_meets = { a: Ev, b: Min | meets[a, b] } }
fact { Out.o_atLeast = { a, b: Promise | promiseAtLeast[a, b] } }""")
    A += [f"fact {{ Out.o_{r} = " + "\n  + ".join(v) + " }" for r, v in O.items()]
    A.append(f"Cases: run {{}} for 4 but {len(EVS)} Ev, {len(MINS)} Min, {len(PROMISES)} Promise, {len(JUDGE)} JCase, {len(MAN)} MCase, "
             f"{len(LED)} LCase, {len(FN)} FCase, 3 Claim, 4 Task, 3 Level")
    return "\n".join(A) + "\n"

def old_defs(text):
    """The third round's rules, where they differ: no bounds, no tasks, fresh draws counted, `unchecked` by `Need`, and one
    atom a claim, whether its promise or its evidence was lost."""
    for a, b in (
        ("  lte[b.names, c.names] and lte[b.commands, c.commands] and lte[b.depth, c.depth]\n", ""),
        ("some t: purpose.Evidence | t -> e in c.R", "e in Held and some t: Task | t -> e in c.R"),
        ("all c: about.f | c.obs in Waived", "no about.f & obs.Need"),
        ("  KPromise -> lostPromises[cp, bp] + KTasks -> lostTasks[cp, bp, ct, bt] + KShown -> lostShown[cp, bp, lasting[cr], lasting[br]]\n",
         "  KPromise -> (lostPromises[cp, bp] + lostShown[cp, bp, lasting[cr], lasting[br]])\n"),
        (" or et not in ct or ", " or ")):
        if text.count(a) != 1: sys.exit(f"old: {text.count(a)} times: {a}")
        text = text.replace(a, b)
    return text

# One wrong word in each definition. Each has to give a difference, or the cases do not reach that word.
MUTANTS = [
 ("a in Refuted and b in Refuted implies a = b", "a in Refuted implies a = b"), ("a.cover in b.cover and a.base", "a.base"), ("a.base = b.base and ", ""),
 (" and b.assumes in a.assumes", ""), ("m.owes in e.cover", "some e.cover"), (" and e.base in m.admits", ""), (" and e.assumes in m.allows", ""),
 ("  b = Waived implies a = Waived\n", ""), ("b.admits in a.admits", "a.admits in b.admits"),
 ("b.allows in a.allows", "a.allows in b.allows"), ("  not refutes[R, c]\n  m in Need", "  m in Need"), ("  no X\n", ""),
 ("  all c: Claim, t: c.J | some t.(c.R)\n", ""), ("  all c: Claim, t: Task | lone t.(c.R)\n", ""), ("  some Claim.obs - Waived\n", ""),
 ("some c.obs and some e: c.R[Task] & Refuted", "some e: c.R[Task] & Refuted"), ("not refutes[R, c] and some m: c.obs", "some m: c.obs"),
 ("sat[R, c, m] and decided[J, R, c]", "sat[R, c, m]"), ("c.obs in Waived", "c.obs in Waived + Structural"),
 ("c.meaning = b.meaning and ", ""), ("c.domain = b.domain and ", ""), ("c.generator = b.generator and ", ""), ("minLe[b.min, c.min]", "b.min = c.min"),
 ("lte[b.names, c.names] and ", ""), ("lte[b.commands, c.commands] and ", ""), (" and lte[b.depth, c.depth]", ""),
 ("some t: purpose.Evidence", "some t: Task"), ("no k.c or not promiseAtLeast[k.c, k.b]", "some k.c and not promiseAtLeast[k.c, k.b]"),
 ("no k.c or k.bt not in k.ct", "k.ct not in k.bt"), ("no k.c or some e: k.bs", "some e: k.bs"), ("x: b.Hash | x.c != x.b", "x: c.Hash | x.c != x.b"),
 ("x: c.Hash | x.c != x.b", "x: c.Hash | no x.b"), (" or et not in ct", ""), (" or w not in accepts", ""),
 ("some ack and settledBy", "settledBy"), ("candidateCode = entryCode implies ackCode", "ackCode"), ("not (some w and some passesOld)", "no passesOld"),
 ("no isSettled and parted", "parted"), ("no isSettled and some cp", "some cp"), (" and w in accepts", ""),
]

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--design", required=True); ap.add_argument("--out", required=True); ap.add_argument("--defs")
    ap.add_argument("--mutants", action="store_true")
    a = ap.parse_args(); out = os.path.abspath(a.out); os.makedirs(out, exist_ok=True)
    defs = open(HERE + "/../Defs4.als" if a.defs in (None, "old") else a.defs).read()
    if a.defs == "old": defs = old_defs(defs)
    open(f"{out}/Cases.lean", "w").write(lean())
    p = subprocess.run(["lake", "env", "lean", out + "/Cases.lean"], cwd=a.design, capture_output=True, text=True)
    want = set(p.stdout.split("\n")) - {""}
    if p.returncode or not want: print("no answer from Lean", p.stdout[:3000], p.stderr[:3000]); return 2
    def ask(defs):
        for n, t in (("Defs4.als", defs), ("Cases.als", alloy())): open(f"{out}/{n}", "w").write(t)
        shutil.rmtree(out + "/run", ignore_errors=True)
        p = subprocess.run([ROOT + "/tools/alloy-referee/alloy-capped", "exec", "-f", "-t", "xml", "-o", out + "/run", "Cases.als"],
                           cwd=out, capture_output=True, text=True)
        xs = [f for f in os.listdir(out + "/run") if f.endswith(".xml")] if os.path.isdir(out + "/run") else []
        if p.returncode or len(xs) != 1: print("no answer from Alloy", (p.stdout + p.stderr)[:900]); sys.exit(2)
        got = set()
        for f in ET.parse(f"{out}/run/{xs[0]}").getroot().iter("field"):
            if not f.get("label").startswith("o_"): continue
            for t in f.iter("tuple"):
                at = [x.get("label").split("$")[0].split("/")[-1] for x in t.iter("atom")][1:]
                got.add(" ".join([f.get("label")[2:]] + at))
        return got
    if a.mutants:
        missed = 0
        for x, y in MUTANTS:
            if x not in defs: sys.exit(f"not in the definitions: {x}")
            d = want ^ ask(defs.replace(x, y, 1)); missed += not d
            print("seen  " if d else "MISSED", len(d), repr(x), "->", repr(y), flush=True)
        return 1 if missed else 0
    got = ask(defs); d = sorted(want ^ got)
    for x in d: print("Lean only " if x in want else "Alloy only", x)
    n = {r: sum(x.split()[0] == r for x in want) for r in sorted({x.split()[0] for x in want})}
    print(f"{len(want)} facts in Lean, {len(got)} in Alloy, {len(d)} differences", n)
    return 1 if d else 0
if __name__ == "__main__": sys.exit(main())
