#!/usr/bin/env bash
# Controls: what is taken on trust does not prove `false`, a green is reachable, and eight wrong copies of the function are refused.
set -euo pipefail
cd "$(dirname "$0")"
run() { ./in-image.sh --triggers-mode silent "$1" 2>&1 | grep -E '^verification results|^error: (assert|post|pre|inv|E)' | sort | uniq -c | sed 's/^ */    /' || true; }
v=target/loops/v.rs c=target/loops/control.rs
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
open(sys.argv[2], "w").write(s[:k] + """
proof fn c1(s: BTreeSet<Base>) { lemma_ordered(); trust::made_by_its_functions(&s); assert(false); }
proof fn c2(a: String, b: String) requires a@ == b@ { assert(false); }
proof fn c3(a: Vec<u8>, b: Vec<u8>) requires a@ == b@ { assert(false); }
proof fn c4(a: BTreeSet<Hash256>, b: BTreeSet<Hash256>) requires <BTreeSet<Hash256> as vstd::std_specs::cmp::PartialEqSpec>::eq_spec(&a, &b) { assert(false); }
proof fn c5(a: BTreeSet<String>, b: BTreeSet<String>) requires <BTreeSet<String> as vstd::std_specs::cmp::PartialEqSpec>::obeys_eq_spec(), a != b { assert(false); }
// The hypotheses can be met, and with them a green can be reached. So each of these has to fail.
fn c6(p: &Plan, o: &[Obligation], r: &[ValidRecord], e: &[RunError])
    requires forall|i: int| 0 <= i < r@.len() ==> about(ev(#[trigger] r@[i])), forall|i: int| 0 <= i < o@.len() ==> asks((#[trigger] o@[i]).minimum)
{ let v = verdict(p, o, r, e); assert(v is Red); }
fn c7(p: &Plan, o: &[Obligation], r: &[ValidRecord], e: &[RunError])
    requires forall|i: int| 0 <= i < r@.len() ==> about(ev(#[trigger] r@[i])), forall|i: int| 0 <= i < o@.len() ==> asks((#[trigger] o@[i]).minimum)
{ let v = verdict(p, o, r, e); assert(v is Green); }
}
""")
P
  echo "seven false statements, five of them false itself: seven assertions have to fail"; run $c
  wrong "a conflict is not seen" "if differs(records, &p.job, first) {" "if false {"
  wrong "a job without a record is not seen" "None => red.push(Reason::NotConcluded(p.job.clone()))," "None => {},"
  wrong "a refutation is not seen" "if refuted(records, &o.claim) {" "if false {"
  wrong "nothing asked for is green" "if nothing_asked(owed) {" "if false {"
  wrong "a record of another run counts" "r.by != plan.header.run ||" "false ||"
  wrong "fewer draws are enough" "generator, seed) == (g, s) && n >= m" "generator, seed) == (g, s) && *n >= 1"
  wrong "an assumption is hidden" "bases.contains(base) && assumes.is_subset(allowed)" "bases.contains(base)"
  wrong "the green names no tree of the plan" "tree: plan.header.tree })" "tree: Hash256([0; 32]) })"
} | tee raw/controls.txt
