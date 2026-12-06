"""Resolve the companion compiler without mixing Lean toolchain versions."""
from pathlib import Path
import json
import platform
import subprocess

ROOT = Path(__file__).resolve().parents[1]

def lean_bin():
    if platform.system() == "Darwin":
        executable = subprocess.check_output(["elan", "which", "lean"], cwd=ROOT, text=True).strip()
        return Path(executable).resolve().parent
    if platform.system() == "Linux" and platform.machine() in ("x86_64", "AMD64"):
        return ROOT.parent / "toolchains/lean-4.34.1-linux/bin"
    raise RuntimeError("Supported platforms: Linux x86-64 and macOS with Elan")

def checked_lean_bin():
    expected = json.loads((ROOT / "evidence/toolchain_receipt.json").read_text())
    directory = lean_bin()
    actual = subprocess.check_output([str(directory / "lean"), "--version"], text=True)
    if f"version {expected['version']}," not in actual or expected['lean_commit'] not in actual:
        raise RuntimeError(f"Unexpected compiler: {actual}")
    return directory
