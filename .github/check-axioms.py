"""Validate the #print axioms reports emitted by the Lean examples."""
import re
import sys
from pathlib import Path

source = Path(sys.argv[1])
expected = re.findall(r"^#print axioms ([\w.]+)", source.read_text(), re.MULTILINE)
if source.name == "PrintAxioms.lean" and len(expected) != 5:
    raise SystemExit("Expected five Riemann theorems")

report = sys.stdin.read()
print(report, end="")
seen = set()
for name, axioms in re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]", report):
    extra = {a.strip() for a in axioms.split(",")} - {"propext", "Classical.choice", "Quot.sound"}
    if extra:
        raise SystemExit(f"{name} uses unexpected axioms: {extra}")
    seen.add(name)
seen.update(re.findall(r"'([\w.]+)' does not depend on any axioms", report))
# Lean expands unqualified names inside namespaces, e.g. layers → Practice.layers.
missing = [n for n in expected if not any(s == n or s.endswith("." + n) for s in seen)]
if not expected or missing:
    raise SystemExit(f"Incomplete axiom report for {source}, missing {missing}")
