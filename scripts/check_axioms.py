#!/usr/bin/env python3
"""Reject a missing theorem report or an unapproved logical axiom.

This checks Lean's textual report for this pinned project. It is a release
gate, not a proof checker or a substitute for specification review.
"""

import json
import re
import sys
from pathlib import Path

PROJECT = Path(__file__).resolve().parents[1]
EXPECTED = {
    item["name"]
    for item in json.loads((PROJECT / "records/theorem_inventory.json").read_text())
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

report = Path(sys.argv[1]).read_text()
pattern = re.compile(
    r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
)
matches = pattern.findall(report)
names = [name for name, _ in matches]
if set(names) != EXPECTED or len(names) != len(EXPECTED):
    raise SystemExit(f"Incomplete or unexpected theorem audit: {names!r}")

for name, raw in matches:
    axioms = {term.strip() for term in raw.split(",") if term.strip()}
    forbidden = axioms - ALLOWED
    if forbidden:
        raise SystemExit(f"Unapproved axioms for {name}: {sorted(forbidden)}")

print(f"Axiom gate passed for all {len(EXPECTED)} recorded theorems.")
