#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 scripts/rebuild_lean_audits.py
python3 scripts/verify_release.py
