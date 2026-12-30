#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../exact
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
bash compile.sh
python3 tight18.py --check
python3 discount18.py ../Lean
python3 plan18.py
python3 reduced18.py
python3 leaf_cases18.py
python3 check_groups18.py
python3 check_rows18.py
python3 check_first18.py
echo "PASS external computations for revision 18"
