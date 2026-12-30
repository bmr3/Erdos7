#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/..
export PYTHONDONTWRITEBYTECODE=1
python3 checks/verify_margin.py
python3 checks/verify_offset.py logs/tables.log
python3 checks/negative.py
cd exact
python3 bounds.py
python3 emit.py --check
python3 assemble.py --check
python3 reserve13.py --check
python3 check_reserve13.py
echo "PASS stored data and rational constants only"
