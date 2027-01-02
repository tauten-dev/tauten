#!/usr/bin/env bash
# Controls: what the crate states does not prove `false`, neither colour is forced by the contract, and wrong copies are refused.
# There is no trusted item here, so there is none to plant a fault in. Writes raw/controls.txt.
set -euo pipefail
cd "$(dirname "$0")"
run() { ./in-image.sh --triggers-mode silent "$1" 2>&1 | grep -E '^verification results|^error' | grep -v aborting | sort | uniq -c | sed 's/^ */    /' || true; }
v=target/form/w.rs c=target/form/control.rs
wrong() { # NAME OLD NEW
  python3 - "$v" "$c" "$2" "$3" <<'P'
import sys
v, c, a, b = sys.argv[1:]
s = open(v).read(); assert s.count(a) == 1, (s.count(a), a)
open(c, "w").write(s.replace(a, b))
P
  echo "$1"; run $c
}
{
  python3 - $v $c <<'P'
import sys
s = open(sys.argv[1]).read(); k = s.rindex("}")
need = """forall|i: int| 0 <= i < r@.len() ==> about(ev(#[trigger] r@[i])), forall|i: int| 0 <= i < r@.len() ==> sorted(ev(#[trigger] r@[i])),
        forall|i: int| 0 <= i < o@.len() ==> asks((#[trigger] o@[i]).minimum)"""
open(sys.argv[2], "w").write(s[:k] + """
proof fn c1() { assert(false); }
proof fn c2(a: Vec<Hash256>, b: Vec<Hash256>) requires <Vec<Hash256> as vstd::std_specs::cmp::PartialEqSpec>::eq_spec(&a, &b) { assert(false); }
proof fn c3(a: Evidence, b: Evidence) requires about(a), about(b), sorted(a), sorted(b), alike(a, b) { lemma_alike(a, b); assert(false); }
proof fn c4(a: Hash256, b: Hash256) requires earlier(a, b) { lemma_earlier(a, b); assert(false); }
fn c5(p: &Plan, o: &[Obligation], r: &[ValidRecord], e: &[RunError])
    requires NEED
{ let v = verdict(p, o, r, e); assert(v is Red); }
fn c6(p: &Plan, o: &[Obligation], r: &[ValidRecord], e: &[RunError])
    requires NEED
{ let v = verdict(p, o, r, e); assert(v is Green); }
fn c7(p: &Plan, f: Found) { let v = validate(p, f); assert(v is Err); }
fn c8(l: Vec<Hash256>) { let v = Hashes::checked(l); assert(v is None); }
}
""".replace("NEED", need))
P
  echo "eight false statements, four of them false itself: eight assertions have to fail"; run $c
  wrong "a conflict is not seen" "if differs(records, &p.job, first) {" "if false {"
  wrong "a job without a record is not seen" "None => { let y = Reason::NotConcluded(p.job.clone()); proof { lemma_pushed(red@, y); } red.push(y) }," "None => {},"
  wrong "a refutation is not seen" "if refuted(records, &o.claim) {" "if false {"
  wrong "nothing asked for is green" "if nothing_asked(owed) {" "if false {"
  wrong "a record of another run counts" "r.by != plan.header.run ||" "false ||"
  wrong "fewer draws are enough" "*n >= *m" "*n >= 1"
  wrong "a bound over other values is enough" "*domain == *d && *size >= *s" "*size >= *s"
  wrong "an assumption is hidden" "admits(bases, base) && within(&assumes.0, &allowed.0)" "admits(bases, base)"
  wrong "a subset the wrong way round" "admits(bases, base) && within(&assumes.0, &allowed.0)" "admits(bases, base) && within(&allowed.0, &assumes.0)"
  wrong "a list with a member twice is a set" "if b.0[i] < a.0[i] { return false } i += 1; }
    false" "if b.0[i] < a.0[i] { return false } i += 1; }
    true"
  wrong "the green names no tree of the plan" "tree: plan.header.tree })" "tree: Hash256([0; 32]) })"
  wrong "right colour, wrong reason" "let y = Reason::Refuted(o.claim.clone());" "let y = Reason::NotShown(o.claim.clone());"
} | tee raw/controls.txt
