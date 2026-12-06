#!/usr/bin/env python3
"""Run and retain the complete pinned-compiler release evidence.

The compiler/kernel is the proof checker. This runner records its exit status,
source hashes, signature audit, axiom audit, and executable regression checks.
It rejects source changes during verification and does not certify source-to-
manuscript interpretation, native compiler correctness, or journal acceptance.
"""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "evidence/release14"
OUT.mkdir(parents=True, exist_ok=True)
(OUT / "receipt.json").unlink(missing_ok=True)


def hashes():
    paths = sorted((ROOT / "Paper2").glob("*.lean"))
    paths += [ROOT / name for name in ["Paper2.lean", "StatementAudit.lean", "AxiomAudit.lean",
              "ReleaseExecutionChecks.lean", "ReleaseIndexExecutionChecks.lean", "tests/StandardExecutionChecks.lean", "tests/StoredWitnessExecutionChecks.lean", "tests/FirstEndpointExecutionChecks.lean", "tests/FirstIndexExecutionChecks.lean", "lean-toolchain", "lakefile.toml", "scripts/verify_release.py", "scripts/rebuild_lean_audits.py", "scripts/check_axioms.py"]]
    paths += sorted((ROOT / "tests").glob("*14*.lean"))
    return {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest() for path in paths}


commands = []


def run(label, argv):
    start = time.monotonic()
    proc = subprocess.run(argv, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, env=os.environ.copy())
    log = OUT / f"{label}.log"
    log.write_text(proc.stdout)
    row = {"label": label, "command": argv, "exit_code": proc.returncode,
           "duration_seconds": round(time.monotonic() - start, 3),
           "log": str(log.relative_to(ROOT)),
           "log_sha256": hashlib.sha256(log.read_bytes()).hexdigest()}
    commands.append(row)
    if proc.returncode:
        print(proc.stdout[-12000:], flush=True)
    return row


before = hashes()
started = datetime.now(timezone.utc).isoformat()
for label, argv in [
    ("lean_version", ["lake", "env", "lean", "--version"]),
    ("lake_version", ["lake", "--version"]),
    ("clean_build_artifacts", ["lake", "clean"]),
    ("integrated_build", ["lake", "build"]),
]:
    if run(label, argv)["exit_code"]:
        (OUT / "failed_stage.json").write_text(json.dumps(commands, indent=2) + "\n")
        raise SystemExit(1)
print("Integrated build passed; checking every module with warnings treated as errors.", flush=True)

modules = sorted((ROOT / "Paper2").glob("*.lean"))


NEW_MODULES = {
    "AcceleratedReplaySolver", "AtomicReplayCertificate", "AcceleratedBranchOutput", "EmptyDescriptorCharge",
    "MatchingWitnessTransport", "ReplayAtomicCost", "ReplayBranchCost", "ReplayCutRecoveryCost", "ReplayEligibilityCost", "SingletonSeedOrder",
    "MatchingSeed", "MatchingInitializer", "MatchingDensitySolver", "MatchingIndexSolver",
}

def direct(path):
    strict = ["-DautoImplicit=false"] if path.stem in {
        "StoredShoreCost", "StoredShoreBitBounds", "StoredWitnessReconstruction",
        "StoredDensitySolverCost", "StoredDensityMainBound",
        "FirstEndpointCounts", "FirstEndpointCost", "FirstEndpointGlobal",
        "FirstEndpointSolverCost", "FirstEndpointMainCertificate",
        "FirstIndexDegree", "FirstIndexSolver", "FirstIndexGeneral",
        "FirstRatioMaximum", "FirstPreparedVertex", "FractionalDegree", "IndexDegreeSolver"
    } or path.stem in NEW_MODULES else []
    return run("module_" + path.stem,
               ["lake", "env", "lean", *strict, "-DwarningAsError=true", str(path.relative_to(ROOT))])


with ThreadPoolExecutor(max_workers=4) as pool:
    direct_results = list(pool.map(direct, modules))
if any(row["exit_code"] for row in direct_results):
    (OUT / "failed_stage.json").write_text(json.dumps(commands, indent=2) + "\n")
    raise SystemExit(1)
print(f"All {len(modules)} proof modules passed warnings-as-errors.", flush=True)

for label, argv in [
    ("signatures", ["lake", "env", "lean", "-DwarningAsError=true", "StatementAudit.lean"]),
    ("axioms", ["lake", "env", "lean", "-DwarningAsError=true", "AxiomAudit.lean"]),
    ("axiom_gate", [sys.executable, "scripts/check_axioms.py", "evidence/release14/axioms.log"]),
    ("execution_checks", ["lake", "env", "lean", "-DwarningAsError=true", "ReleaseExecutionChecks.lean"]),
    ("index_execution_checks", ["lake", "env", "lean", "-DwarningAsError=true", "ReleaseIndexExecutionChecks.lean"]),
    ("standard_execution_checks", ["lake", "env", "lean", "-DwarningAsError=true", "tests/StandardExecutionChecks.lean"]),
    ("first_endpoint_execution_checks", ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", "tests/FirstEndpointExecutionChecks.lean"]),
    ("first_index_execution_checks", ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", "tests/FirstIndexExecutionChecks.lean"]),
    ("stored_witness_execution_checks", ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", "tests/StoredWitnessExecutionChecks.lean"]),
]:
    if run(label, argv)["exit_code"]:
        (OUT / "failed_stage.json").write_text(json.dumps(commands, indent=2) + "\n")
        raise SystemExit(1)
    print(f"Passed: {label}", flush=True)

for path in sorted((ROOT / "tests").glob("*14*.lean")):
    test = str(path.relative_to(ROOT))
    row = run("regression_" + path.stem, ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", test])
    if row["exit_code"]:
        (OUT / "failed_stage.json").write_text(json.dumps(commands, indent=2) + "\n")
        raise SystemExit(1)

after = hashes()
if before != after:
    raise SystemExit("Source changed during the release gate; repeat verification after freezing sources.")
inventory = json.loads((ROOT / "records/theorem_inventory.json").read_text())
receipt = {
    "release": "0.14.0", "started_utc": started,
    "completed_utc": datetime.now(timezone.utc).isoformat(),
    "status": "passed", "proof_modules": len(modules), "public_theorems": len(inventory),
    "standard_axioms_allowed": ["Classical.choice", "Quot.sound", "propext"],
    "all_commands_exit_zero": True, "sources_unchanged_during_gate": True,
    "source_sha256": before, "commands": sorted(commands, key=lambda row: row["label"]),
}
(OUT / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
(ROOT / "evidence/project_verification.json").write_text(json.dumps(receipt, indent=2) + "\n")
failed = OUT / "failed_stage.json"
if failed.exists():
    failed.unlink()
print(json.dumps({key: receipt[key] for key in ["status", "proof_modules", "public_theorems",
                  "all_commands_exit_zero", "sources_unchanged_during_gate"]}, indent=2), flush=True)
