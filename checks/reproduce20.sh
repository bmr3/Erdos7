#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../exact
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
bash compile.sh
python3 matrix20.py
python3 check_direct20.py
python3 relax20.py --check
python3 count20.py
echo "PASS external budgets, masks and counts for revision 20"
