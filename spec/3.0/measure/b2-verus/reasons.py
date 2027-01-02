#!/usr/bin/env python3
"""The second statement, about the reasons, on top of the first: reasons.py IN OUT"""
import sys
s = open(sys.argv[1]).read()
def sub(a, b):
    global s
    assert s.count(a) == 1, (s.count(a), a)
    s = s.replace(a, b)
def told(a, b, c, d, e):
    return f"forall|x: Reason| #[trigger] red@.contains(x) <==> told(*plan, owed@, records@, errors@, x, {a}, {b}, {c}, {d}, {e})"
E, R, J, O = "errors@.len() as int", "records@.len() as int", "plan.jobs@.len() as int", "owed@.len() as int"
I = "it.index() as int"
sub("        Verdict::Red(_) => !(all_of_run(*plan, records@) && judge(owed@, plan.jobs@, records@, errors@)),",
    "        Verdict::Red(red) => !(all_of_run(*plan, records@) && judge(owed@, plan.jobs@, records@, errors@))\n"
    "            && red@.len() > 0 && forall|x: Reason| #[trigger] red@.contains(x) <==> says(*plan, owed@, records@, errors@, x),")
sub("invariant red@.len() == it.index(),", f"invariant red@.len() == it.index(), {told(I, 0, 0, 'false', 0)},")
sub("==> of_run(*plan, #[trigger] records@[i]),", f"==> of_run(*plan, #[trigger] records@[i]),\n            {told(E, I, 0, 'false', 0)},")
sub("==> concluded(records@, (#[trigger] plan.jobs@[j]).job),\n    {", f"==> concluded(records@, (#[trigger] plan.jobs@[j]).job),\n            {told(E, R, I, 'false', 0)},\n            AGREE,\n    {{")
sub("==> satisfied(records@, #[trigger] owed@[i]),", f"==> satisfied(records@, #[trigger] owed@[i]),\n            {told(E, R, J, 'true', I)},")
s = s.replace("AGREE", "forall|i: int, k: int| 0 <= i < records@.len() && 0 <= k < records@.len()\n                ==> alike(ev(#[trigger] records@[i]), ev(#[trigger] records@[k])) == same_evidence(ev(records@[i]), ev(records@[k]))")
# What each push adds.
i = s.index("pub fn verdict("); j = s.index("\nfn planned(")
body = s[i:j]
import re
body = re.sub(r"red\.push\((Reason::(?:[^()]|\((?:[^()]|\([^()]*\))*\))*)\)", lambda m: "{ let y = " + m.group(1) + "; proof { lemma_pushed(red@, y); } red.push(y) }", body)
s = s[:i] + body + s[j:]
k = s.rindex("}")
s = s[:k] + open(sys.path[0] + "/reasons.rs").read() + "}\n"
open(sys.argv[2], "w").write(s)
