#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 PYTHONUNBUFFERED=1
unset PYTHONOPTIMIZE
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
sha256sum -c --quiet INPUTS.sha256
bash exact/compile.sh
python3 exact/routes24.py certificates/columns.npz "$scratch"
for f in "$scratch"/*.lean; do cmp "$f" "Lean/${f##*/}"; done
echo "PASS routing witnesses regenerate byte for byte"
python3 exact/strong24.py
