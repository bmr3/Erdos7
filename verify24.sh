#!/usr/bin/env bash
# From a fresh extraction on 64-bit Linux.
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 PYTHONUNBUFFERED=1
unset PYTHONOPTIMIZE
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
sha256sum -c --quiet INPUTS.sha256
python3 -c 'import sys, numpy; print(sys.version,numpy.__version__); assert __debug__'
bash exact/compile.sh
if [[ $(uname -m) = x86_64 && "${CXX:-g++}" = g++ ]]; then
  g++ -std=c++17 -O3 -march=native -mprefer-vector-width=512 -fPIC -shared exact/coarse16.cpp -o exact/coarse16.so
fi
run24() {
  echo "Checking $*"
  python3 "exact/$@"
}
pre24() {
  run24 audit_prices12.py 29
  run24 book16.py --check
  run24 offset16.py --check
  run24 price21.py
  run24 envelope23.py
  run24 ledger21.py --check
  run24 front24.py
}
layers24() {
  run24 columns24.py "$scratch/columns.npz"
  run24 common24.py Lean --csv "$scratch/common24.csv" --npz "$scratch/common24.npz"
  run24 cross24.py "$scratch/columns.npz" "$scratch/common24.npz"
  run24 sparse24.py Lean --csv "$scratch/sparse24.csv"
  cmp certificates/common24.csv "$scratch/common24.csv"
  cmp certificates/sparse24.csv "$scratch/sparse24.csv"
  python3 - "$scratch" <<'PY'
from pathlib import Path
import sys,numpy as np
for name in ('columns.npz','common24.npz'):
    a,b=(np.load(Path(root)/name,allow_pickle=False) for root in (sys.argv[1],'certificates'))
    assert set(a.files)==set(b.files)
    for k in a.files:
        assert a[k].dtype==b[k].dtype and np.array_equal(a[k],b[k]),(name,k)
    print('PASS every array in',name)
PY
  run24 audit21.py
}
last24() {
  run24 later24.py . --jobs "${JOBS:-3}"
  run24 margin24.py
  run24 contrast24.py .
  run24 release24.py .
  run24 discount_data24.py . --check
  run24 negative_later24.py .
  python3 group/geometry24.py exact
}
if [[ "${PARALLEL:-0}" == 1 ]]; then
  pre24 > "$scratch/first.log" 2>&1 & a=$!
  layers24 > "$scratch/layers.log" 2>&1 & b=$!
  last24 > "$scratch/last.log" 2>&1 & c=$!
  rc=0
  wait "$a" || rc=1
  wait "$b" || rc=1
  wait "$c" || rc=1
  cat "$scratch"/{first,layers,last}.log
  if [[ $rc != 0 ]]; then exit "$rc"; fi
else
  pre24
  layers24
  last24
fi
echo "PASS revision 24 external arithmetic and coverage"
