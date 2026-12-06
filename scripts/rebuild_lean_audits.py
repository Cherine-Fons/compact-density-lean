#!/usr/bin/env python3
"""Rebuild the exact public theorem inventory and compiler audit entrypoints.

This is source inventory, not proof verification. The generated #check and
#print axioms files must subsequently compile with the pinned Lean toolchain.
Nested comments and string contents are blanked without changing line numbers.
"""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[1]


def code_only(text):
    result = list(text)
    pos = 0
    depth = 0
    line_comment = False
    string = False
    while pos < len(text):
        ch = text[pos]
        pair = text[pos:pos + 2]
        if line_comment:
            if ch == "\n":
                line_comment = False
            else:
                result[pos] = " "
            pos += 1
        elif depth:
            if pair == "/-":
                result[pos:pos + 2] = [" ", " "]
                depth += 1
                pos += 2
            elif pair == "-/":
                result[pos:pos + 2] = [" ", " "]
                depth -= 1
                pos += 2
            else:
                if ch != "\n":
                    result[pos] = " "
                pos += 1
        elif string:
            if ch == "\\" and pos + 1 < len(text):
                result[pos:pos + 2] = [" ", " "]
                pos += 2
            else:
                if ch == '"':
                    string = False
                if ch != "\n":
                    result[pos] = " "
                pos += 1
        elif pair == "--":
            result[pos:pos + 2] = [" ", " "]
            line_comment = True
            pos += 2
        elif pair == "/-":
            result[pos:pos + 2] = [" ", " "]
            depth = 1
            pos += 2
        elif ch == '"':
            result[pos] = " "
            string = True
            pos += 1
        else:
            pos += 1
    if depth or string:
        raise ValueError("Unclosed comment/string in source inventory")
    return "".join(result)


declaration = re.compile(r"^\s*(?:@\[[^\n]*?\]\s*)*(?:protected\s+)?(?:theorem|lemma)\s+([^\s:(\[{]+)")
opening = re.compile(r"^\s*(namespace|section)\s*([^\s]*)\s*$")
ending = re.compile(r"^\s*end(?:\s+([^\s]+))?\s*$")
forbidden = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b|Lean\.ofReduceBool")
rows = []
modules = []
for path in sorted((ROOT / "Paper2").glob("*.lean")):
    content = path.read_text()
    clean = code_only(content)
    match = forbidden.search(clean)
    if match:
        line = clean.count("\n", 0, match.start()) + 1
        raise ValueError(f"Forbidden declaration/proof escape {match.group()} in {path.name}:{line}")
    stack = []
    module = {"file": str(path.relative_to(ROOT)), "module": f"Paper2.{path.stem}",
              "sha256": hashlib.sha256(path.read_bytes()).hexdigest(), "public_theorems": 0}
    for line_number, line in enumerate(clean.splitlines(), 1):
        start = opening.match(line)
        close = ending.match(line)
        theorem = declaration.match(line)
        if start:
            stack.append((start[1], start[2]))
        elif close:
            if not stack:
                raise ValueError(f"Unmatched end in {path}:{line_number}")
            kind, name = stack.pop()
            if close[1] and close[1] != name:
                raise ValueError(f"Mismatched end {close[1]} / {name} in {path}:{line_number}")
        elif theorem:
            namespaces = [name for kind, name in stack if kind == "namespace"]
            name = theorem[1]
            if name.startswith("_root_."):
                name = name.removeprefix("_root_.")
            elif namespaces:
                name = ".".join(namespaces + [name])
            rows.append({"name": name, "file": str(path.relative_to(ROOT)), "line": line_number})
            module["public_theorems"] += 1
    if stack:
        raise ValueError(f"Unclosed namespace/section in {path}: {stack}")
    modules.append(module)

names = [row["name"] for row in rows]
if len(set(names)) != len(names):
    raise ValueError("Duplicate theorem names in inventory: " + str([r for r in rows if names.count(r["name"]) > 1]))
(ROOT / "records/theorem_inventory.json").write_text(json.dumps(rows, indent=2) + "\n")
(ROOT / "records/module_inventory.json").write_text(json.dumps(modules, indent=2) + "\n")
(ROOT / "Paper2.lean").write_text("\n".join(f"import {module['module']}" for module in modules) + "\n")
(ROOT / "StatementAudit.lean").write_text(
    "import Paper2\nset_option pp.universes true\n\n" +
    "\n".join(f"#check {name}" for name in names) + "\n")
(ROOT / "AxiomAudit.lean").write_text(
    "import Paper2\n\n" + "\n".join(f"#print axioms {name}" for name in names) + "\n")
print(json.dumps({"modules": len(modules), "public_theorems": len(rows),
                  "forbidden_tokens_found": 0}, indent=2))
