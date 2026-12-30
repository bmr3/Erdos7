#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/..
export PYTHONDONTWRITEBYTECODE=1
bash exact/compile.sh
cd exact
python3 residual17.py --check
python3 blend17.py --check &
blend_pid=$!
python3 lower17.py --check
python3 vectors17.py --check --jobs "${JOBS:-2}"
wait "$blend_pid"
python3 peak17.py --check
python3 check_hinges17.py
python3 check_class17.py
echo "PASS revision 17 generators and external comparisons"
