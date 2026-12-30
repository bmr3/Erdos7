#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
jobs="${JOBS:-4}"
bash compile.sh
python3 profiles15.py
python3 audit_prices12.py 29
python3 cruce_final.py
python3 cruce12.py
python3 reduce.py "$jobs"
python3 finish12.py "$jobs"
python3 first_tables.py "$jobs"
python3 replay_table.py "$jobs"
python3 peak_audit.py
python3 bounds.py
python3 emit.py --check
python3 assemble.py --check
python3 reserve13.py --check
python3 check_reserve13.py
python3 ../checks/verify_offset.py ../logs/tables.log
python3 ../checks/verify_margin.py
echo "PASS exact arithmetic and correspondence of exports to the Lean source files"
