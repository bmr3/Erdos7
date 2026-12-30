#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/..
export PYTHONDONTWRITEBYTECODE=1
python3 checks/verify_margin.py
python3 checks/verify14.py
python3 checks/check_logs14.py
python3 checks/verify_offset.py logs/tables.log
python3 checks/negative.py
cd exact
python3 bounds.py
python3 emit.py --check
python3 assemble.py --check
python3 reserve13.py --check
python3 reserve14.py --check
python3 early14.py --check
python3 check_reserve13.py
python3 offset16.py --check
for module in partition16 leaves16 summary16; do
    python3 "$module.py" summary16.json --check
done
echo "PASS stored data, log coverage and rational constants only"
