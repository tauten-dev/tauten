#!/usr/bin/env python3
"""The findings of an outside review of the third round, each as a command on the model as it stood.

The models are taken from git at REV. A control changes some text (an exact match, or the script stops), adds commands,
and states the answer that each command must have. It is red when an answer differs, so a finding that does not
reproduce shows as one. Usage: controls.py [--only ID,ID] OUT    (OUT outside /tmp; one solver at a time)
"""
import json, os, subprocess, sys

REV = "25f58d6"
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "../../../.."))
DIR = "models/relational/tauten-world/"
FILES = ["Judge3", "World3", "Objectives3", "Stages3", "Steps3"]

SNAP = ("fact TheBook {", """// when a run starts it reads what is there: the runs that had ended by then
one sig Snap { at: Run -> Run }
fact { all r: Run | r.(Snap.at) in r.prevs and r.base in r.(Snap.at) and (all a: r.(Snap.at) | a.prevs in r.(Snap.at)) }
fact TheBook {""")
SNAPB = ("q in kept & r.prevs and k in failed[q]", "q in kept & r.(Snap.at) and k in failed[q]")
SNAPR = ("pred refutedAgain[r: Run] { some q: kept & r.prevs,", "pred refutedAgain[r: Run] { some q: kept & r.(Snap.at),")
STALE = """
  wording[fifth + OldStatement] and no Ack
  some q, r: Run, k: Claim | drops[q, r, k] and some k.(entries[q]) and no k.(r.on.promise) and some Job.(r.records)
    and q.on.parent = r.on.parent and q.on != r.on and r.base.on = r.on.parent """
CUT = [("  NoError in Design.on implies no X\n  Concluded in Design.on implies concluded[J, R]\n  Agree in Design.on implies agree[R]\n", ""),
       ("    NotRefuted in Design.on implies not refutedIn[R, c]\n", ""),
       ("(SaysRecords in Design.on implies r.says = strongest[r])", "no r.says"),
       ("implies r.printed = specPrints[r]", "implies r.printed = Claim + Relax + File + Fn")]
EIGHT = ["O1_green", "O1_strength", "O1_left_out", "O2_source", "O3_run", "O3_release", "Useful", "NoNoise"]

# id, what the review said, file, changes, commands to add, {command: answer}
C = [
 ("stale", "a release uses a qualification that read the ledger before a refutation was in it", "World3", [SNAP, SNAPB, SNAPR],
  f"Stale: run {{{STALE}}} for 3 but 3 Run, 3 Commit, 4 Min\nFreshBook: run {{{STALE}  Snap.at = {{ r, q: Run | q in r.prevs }} }} for 3 but 3 Run, 3 Commit, 4 Min\n",
  {"Stale": "SAT", "FreshBook": "UNSAT"}),
 ("tag-later", "and without that change: nothing stops a tag that comes after a later refutation", "World3", [],
  "TagLater: run { wording[fifth + OldStatement] and no Ack and some r, q: Run, k: Claim | released0[r] and q in r.nexts and q.on != r.on\n"
  "  and some k.(entries[q]) and no k.(r.on.promise) and k.about.(q.on.body) = k.about.(r.on.body) and some k.about.(r.on.body) } for 3 but 3 Run, 3 Commit, 4 Min\n",
  {"TagLater": "SAT"}),
 ("all-on", "with literally every switch of the ledger on there is a silent drop", "World3", [],
  "AllOn: run { wording[Rule3] and no Ack and some q, r: Run, k: Claim | drops[q, r, k] and q.on in r.base.on.^parent\n"
  "  and some k.(entries[q]) and no k.(r.on.promise) } for 3 but 3 Run, 3 Commit\n"
  "AllOnInOrder: run { wording[Rule3] and no Ack and some q, r: Run, k: Claim | drops[q, r, k] and q.on = r.base.on.parent and r.base in q.nexts\n"
  "  and r.on.parent = r.base.on and k.about.(r.base.on.body) != k.about.(q.on.body) and some k.(entries[q]) and no k.(r.on.promise) } for 3 but 3 Run, 3 Commit\n",
  {"AllOn": "SAT", "AllOnInOrder": "SAT"}),
 ("dead-switches", "SameCommit and FromBase change nothing in the chosen configuration", "World3", [],
  "pred inReachWithout[q, r: Run] { AnyBranch in Repair.on or q.on in r.on.^parent }\n"
  "DeadSame: check { AnyBranch in Repair.on implies all q, r: Run | inReach[q, r] iff inReachWithout[q, r] } for 3\n"
  "DeadFrom: check { Settled in Repair.on implies all q, r: Run | (Settled not in Repair.on implies (some r.base implies q.on not in (r.base.on).^parent\n"
  "  and (q.on != r.base.on or FromBase in Repair.on))) } for 3\n", {"DeadSame": "UNSAT", "DeadFrom": "UNSAT"}),
 ("stronger-min", "a minimum that got stronger after an unmet obligation: the promise differs, count 0", "World3", [],
  "Stronger: run { wording[fifth] and no Ack and some q, r: Run, k: Claim | q in r.prevs - Good and released0[r] and k in unmet[q]\n"
  "  and some k.about.(q.on.body) and k.about.(q.on.body) = k.about.(r.on.body) and k.(r.on.promise).min in Need\n"
  "  and k.(r.on.promise).min != k.(q.on.promise).min } for 3 but 4 Min, 3 Run\n", {"Stronger": "SAT"}),
 ("seventh-tool", "a tool that ignores errors, conclusions, conflicts and refutations, says nothing and prints everything passes all", "Objectives3", CUT,
  "Ignores: run { full and Tool.kind = Spec and some e: Release, r: e.evidence, j: claim.(r.on.min.Need) | r in Good and no r.counted and no r.errs\n"
  "  and concluded[plan[r], r.records] and agree[r.records] and some j.(r.records) & Refuted and (j.(r.records)).witness not in (j.claim).(r.on.real) } for 3\n",
  {**{f"{p}_{o}": "UNSAT" for p in ("All", "Four") for o in EIGHT}, "Ignores": "SAT"}),
 ("task-removed", "a task of evidence is removed between two green commits, and the release lists nothing", "Objectives3", [],
  "TaskGone: run { full and Tool.kind = Spec and some e: Release, q: Good, k: Claim | q.on = e.last and e.evidence in Good and no e.lists\n"
  "  and q.on.text = e.commit.text and q.on.min = e.commit.min and some purpose.Evidence & k.(q.on.tasks) - k.(e.commit.tasks)\n"
  "  and k.(strongest[q]) = k.(strongest[e.evidence]) and some k.(strongest[q]) } for 3\n", {"TaskGone": "SAT"}),
 ("task-in-the-oracle", "with lost tasks in what 'looser' means, both checks of O3 fail", "Objectives3",
  [("  + (c.relaxed - b.relaxed) + ((c.files - c.tiedFiles)", "  + { k: Claim | some b and k.(b.tasks) not in k.(c.tasks) }\n  + (c.relaxed - b.relaxed) + ((c.files - c.tiedFiles)")],
  "", {"All_O3_run": "SAT", "All_O3_release": "SAT"}),
 ("fresh-counted", "the count takes fresh draws for what was shown; an oracle that leaves them out shows it", "Objectives3",
  [("fun weaker[r: Run, b: lone Commit]: set Claim { some b => shownEntries[r, b] else none }",
    "fun lasts[r: Run]: Claim -> Ev { { k: Claim, e: k.(strongest[r]) | some j: claim.k | j.task.purpose = Evidence and e in j.(r.records) } }\n"
    "fun weaker[r: Run, b: lone Commit]: set Claim { { k: Claim | some b and some q: Good | q.on = b and q != r and\n"
    "  some e: k.(lasts[q]) | no e2: k.(lasts[r]) | evLe[e, e2] } }")], "", {"All_NoNoise": "SAT"}),
 ("kinds-collapse", "a promise lost and evidence lost for one claim are one atom in the count", "Objectives3", [],
  "Collapse: run { full and Tool.kind = Spec and some r: Run, b: r.forkBase & r.lastBase | some promiseEntries[r.on, b] & shownEntries[r, b] and one r.counted } for 3\n",
  {"Collapse": "SAT"}),
 ("retry", "a job that was stopped and then run again with success is not a history of the model", "World3", [],
  "Retry: run { wording[fifth] and some r, q: Run, j: plan[r] & plan[q] | r in q.prevs and r.on = q.on and no j.(r.records) and some j.(q.records) } for 3\n", {"Retry": "UNSAT"}),
 ("retry-delivered", "it is one when only delivered records have to agree", "World3",
  [("      implies j.(r.records) = j.(q.records)", "      implies (no j.(r.records) or no j.(q.records) or j.(r.records) = j.(q.records))")],
  "Retry: run { wording[fifth] and some r, q: Run, j: plan[r] & plan[q] | r in q.prevs and r.on = q.on and no j.(r.records) and some j.(q.records) } for 3\n", {"Retry": "SAT"}),
 ("replay-is-truth", "a run is red for a witness although no record of it says so", "World3", [],
  "NoJob: run { wording[fifth] and some r: InTime - Good | green[owed[r.on], plan[r], r.records, r.errs] } for 3\n", {"NoJob": "SAT"}),
 ("ack-actor", "an acknowledgement that the owner did not make settles an entry", "World3", [],
  "sig Owners in Ack {}\nNotRead: run { wording[fifth] and some q, r: Run, k: Claim | q in r.prevs - Good and released0[r] and some k.(entries[q]) and no k.(r.on.promise)\n"
  "  and some k.about.(q.on.body) and k.about.(q.on.body) = k.about.(r.on.body) and no g: Owners | q -> k in g.(Book.lists) } for 3 but 4 Run, 4 Commit\n", {"NotRead": "SAT"}),
 ("no-first-release", "a first release, and a release off the line of its base, are not in the model", "World3", [],
  "NoFirst: check { all r: Run | released0[r] implies some r.base } for 3\nOnLine: check { all r: Run | some r.base implies r.base.on in r.on.^parent } for 3\n",
  {"NoFirst": "UNSAT", "OnLine": "UNSAT"}),
 ("W3", "W3 follows from the fact that the world answers", "Steps3", [("  all x: World, e: Req | some x.sem[e]\n", "")], "", {"W3": "SAT"}),
 ("quiet-by-scope", "with five configurations a final wait is out of reach, even where waiting is allowed", "Steps3",
  [("assert Quiet_runs_end_without_wait { (quietRun and Wait not in Kernel.act[State][Input]) implies", "assert Quiet_runs_end_without_wait { quietRun implies")],
  "AtFour: check { quietRun implies not ((run_/last).p = Idle and (run_/last).q.isEmpty) } for 3 but 4 Conf, 4 seq\n", {"Quiet_runs_end_without_wait": "UNSAT", "AtFour": "SAT"}),
 ("quiet-lost-request", "a rule that may lose a request passes at five and fails at four", "Steps3",
  [("    r in Do implies b.p = r.req and b.q = a.q.rest", "    r in Do implies (b.p = r.req or b.p = Idle) and b.q = a.q.rest")],
  "AtFour: check { (quietRun and Wait not in Kernel.act[State][Input]) implies not ((run_/last).p = Idle and (run_/last).q.isEmpty) } for 3 but 4 Conf, 4 seq\n", {"Quiet_runs_end_without_wait": "UNSAT", "AtFour": "SAT"}),
 ("S-repaired", "S_repaired is what B5 asks", "Stages3", [("assert S_repaired { (Used.on = B1 + B2 + B3 + B4 + B5", "assert S_repaired { (Used.on = B1 + B2 + B3 + B4")], "", {"S_repaired": "SAT"}),
 ("kind-dropped", "No_kind_dropped_unlisted is a line of agree", "Stages3", [("  a.asks - b.asks + (b.asks - a.asks) in b.listsKinds", "  b.asks - a.asks in b.listsKinds")], "", {"No_kind_dropped_unlisted": "SAT"}),
 ("noise", "the two checks on noise are the line of the rule that they check", "World3", [("      OldStatement in Repair.on implies not oldPasses[r, q, k]\n", "")], "", {"Old_no_noise": "SAT", "Fourth_old_noise": "SAT"}),
 ("release-copies", "O3 at a release holds because a fact copies the count", "Objectives3", [("  e.lists = e.evidence.counted } }", "  e.lists in e.evidence.counted } }")], "", {"All_O3_release": "SAT"}),
 ("two-needs", "at scope 3 there are never two minimums that ask for evidence", "Objectives3", [],
  "TwoNeeds: run { not lone Need } for 3\nWeakened: run { full and some k: Claim, r: Run | let c = k.(r.on.min), b = k.(r.lastBase.min) | c + b in Need and c != b and minLe[c, b] } for 3 but 4 Min\n",
  {"TwoNeeds": "UNSAT", "Weakened": "SAT"}),
 ("pin-entry", "the entry for the pin is needed only where a base was never run", "Objectives3", [],
  "PinNeeded: run { Sure.on = Assumption and Design.on = Clause - CountsPin and Tool.kind = Spec and not O3_run[Run] } for 3\n"
  "PinNeededRun: run { Sure.on = Assumption and Design.on = Clause - CountsPin and Tool.kind = Spec and not O3_run[Run] and Run.(forkBase + lastBase) in Run.on } for 3\n",
  {"PinNeeded": "SAT", "PinNeededRun": "UNSAT"}),
 ("unchecked", "with the design's own criterion for a function without a claim, 'left out' fails", "Objectives3",
  [("r.on.seenFns - r.on.subj[r.on.min.Need] else none)", "r.on.seenFns - r.on.subj[r.on.min.(Min - Waived)] else none)")], "", {"All_O1_left_out": "SAT"}),
 ("off-keeps", "worth keeping: if an event is delivered while the process is off, the check fails", "Steps3",
  [("(a.p = Off implies b.q = a.q else b.q = a.q.add[x])", "b.q = a.q.add[x]")], "", {"Start_when_off": "SAT"}),
]

def main():
    args = sys.argv[1:]
    only = args[args.index("--only") + 1].split(",") if "--only" in args else None
    out = os.path.abspath(args[-1]); os.makedirs(out, exist_ok=True)
    bad = 0
    for cid, what, file, changes, add, want in C:
        if only and cid not in only: continue
        d = os.path.join(out, cid); os.makedirs(d, exist_ok=True)
        for f in FILES:
            t = subprocess.check_output(["git", "-C", ROOT, "show", f"{REV}:{DIR}{f}.als"], text=True)
            if f == file:
                for a, b in changes:
                    if t.count(a) != 1: sys.exit(f"{cid}: the text to change is there {t.count(a)} times: {a[:60]}")
                    t = t.replace(a, b)
                t += "\n" + add
            open(os.path.join(d, f + ".als"), "w").write(t)
        got = {}
        for name in want:
            r = os.path.join(d, "r-" + name)
            subprocess.run([ROOT + "/tools/alloy-referee/alloy-capped", "exec", "-f", "-t", "xml", "-c", name, "-o", r, file + ".als"],
                           cwd=d, stdout=open(r + ".log", "w"), stderr=subprocess.STDOUT)
            try: cs = json.load(open(r + "/receipt.json"))["commands"]
            except OSError: cs = {}
            for k in cs: got[name] = "SAT" if cs[k].get("solution") else "UNSAT"
        for k, w in want.items():
            g = got.get(k, "no answer"); ok = g == w; bad += not ok
            print(f"{'ok ' if ok else 'BAD'}\t{cid}\t{k}\t{g}\t{what}", flush=True)
    return 1 if bad else 0
if __name__ == "__main__": sys.exit(main())
