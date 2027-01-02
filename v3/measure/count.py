"""Counts the results that in-image.sh left, compares them with the record, and holds the times against the limits."""
import json, sys
from collections import Counter
from pathlib import Path

work, recorded, bless = Path(sys.argv[1]), Path(sys.argv[2]), "--bless" in sys.argv[3:]
LIMITS = {"from nothing": 90, "after an edit": 10}
rows = [("crate", "what", "number")]
# One crate can have a library and programs, and each is a unit: `name-hash`.
units = [(f"{n} {k['unit'].rpartition('-')[0]}", k) for n in ("as-written", "with-std", "sketch") for k in json.loads((work / f"{n}.json").read_text())["kernels"]]
for name, kernel in units:
    functions = kernel["functions"]
    hand = [f for f in functions if not f["derived"]]
    own = [f for f in hand if f["own"]]
    below = [f for f in hand if not f["own"] and f["below"]]
    only = [f for f in hand if not f["own"] and not f["below"] and f["signature"]]
    rows += [
        (name, "functions", len(functions)),
        (name, "refused", sum(not f["accepted"] for f in functions)),
        (name, "written by hand", len(hand)),
        (name, "refused, written by hand", sum(not f["accepted"] for f in hand)),
        (name, "... for something in the function itself", len(own)),
        (name, "... for something below it only", len(below)),
        (name, "... for the signature only", len(only)),
    ]
    causes = Counter(c for f in hand for c in {r["cause"] for r in f["own"]})
    shapes = Counter(s for f in hand for s in f["shape"])
    rows += [(name, f"by hand, itself: {c}", n) for c, n in sorted(causes.items())]
    rows += [(name, f"by hand, signature: {s}", n) for s, n in sorted(shapes.items())]
counts = "".join("\t".join(map(str, r)) + "\n" for r in rows)

times = [l.split("\t") for l in (work / "times.tsv").read_text().splitlines()]
text = "crate\trun\tfrom nothing, s\tafter an edit, s\tload before\n" + "".join("\t".join(t) + "\n" for t in times)
missed = [t for t in times if float(t[2]) > LIMITS["from nothing"] or float(t[3]) > LIMITS["after an edit"]]
text += f"# limits: {LIMITS['from nothing']} s from nothing, {LIMITS['after an edit']} s after an edit: {'MISSED' if missed else 'met'}\n"
print(text, end="")
if bless:
    (recorded / "adopter.tsv").write_text(counts)
    (recorded / "times.tsv").write_text(text)
if (recorded / "adopter.tsv").read_text() != counts:
    sys.exit(f"measure: recorded/adopter.tsv says something else. Now:\n{counts}")
if len(times) != 6 or missed:
    sys.exit("measure: a limit is missed, or a run is missing")
