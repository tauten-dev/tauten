"""Runs Alloy files through `tools/alloy-referee/alloy-capped`, one after another, and reads the instance of the one command in each."""
import os, shutil, subprocess, sys
import xml.etree.ElementTree as ET
CAPPED = os.path.abspath(os.path.dirname(os.path.abspath(__file__)) + "/../../../tools/alloy-referee/alloy-capped")

def atoms_of(label): return label.split("/")[-1]

def run(files, out):
    """files: pairs of a name and a text. Yields for each the fields of its instance, {label: [tuple of atoms]}; an atom `X$0` of `one sig X` is `X`."""
    os.makedirs(out, exist_ok=True)
    for name, text in files:
        open(f"{out}/{name}.als", "w").write(text); shutil.rmtree(f"{out}/{name}", ignore_errors=True)
        p = subprocess.run([CAPPED, "exec", "-f", "-t", "xml", "-o", name, name + ".als"], cwd=out, capture_output=True, text=True)
        xs = [f for f in os.listdir(f"{out}/{name}") if f.endswith(".xml")] if os.path.isdir(f"{out}/{name}") else []
        if p.returncode or len(xs) != 1:
            print(f"no answer from Alloy for {name}:", (p.stdout + p.stderr)[:1500]); sys.exit(2)
        root = ET.parse(f"{out}/{name}/{xs[0]}").getroot()
        single = {atoms_of(s.get("label")) for s in root.iter("sig") if s.get("one") == "yes"}
        def atom(x):
            sig, _, _ = x.partition("$")
            return atoms_of(sig) if atoms_of(sig) in single else atoms_of(x)
        fields = {}
        for f in root.iter("field"):
            fields.setdefault(f.get("label"), []).extend(tuple(atom(x.get("label")) for x in t.iter("atom")) for t in f.iter("tuple"))
        yield fields
