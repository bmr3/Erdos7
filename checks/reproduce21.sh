#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../exact
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
bash compile.sh
python3 scan_free21.py
python3 price21.py
python3 interior21.py
python3 check_offer21.py
python3 ledger21.py --check
python3 corner21.py --check
python3 prefix_high21.py
python3 tail21.py --check
python3 prefix_corner21.py
python3 replay_middle21.py
python3 rowoffer21.py
python3 row_result21.py
python3 audit21.py
echo "PASS external controls for revision 21"
