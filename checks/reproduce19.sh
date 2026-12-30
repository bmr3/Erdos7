#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../exact
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
bash compile.sh
python3 check_rows18.py
python3 check_columns19.py
echo "PASS external comparisons and geometric counts for revision 19"
