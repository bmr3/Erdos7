#!/usr/bin/env bash
# Invoke with Stage26 and all its dependencies already on LEAN_PATH.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
mkdir -p "${1:?empty output directory}"
work=$(cd "$1" && pwd)
[[ -z $(ls -A "$work") ]] || { echo 'Expected an empty directory' >&2; exit 1; }
export LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
cp "$here"/*.lean "$root/Lean"/{Repair27.lean,lean-toolchain} "$work/"
python3 "$here/produce27.py" "$root" "$work"
python3 "$here/bundle27.py" "$root" "$work"
python3 "$here/mark27.py" "$work"
python3 "$here/high27.py" "$work"
python3 "$here/low27.py" "$work"
python3 "$here/leaf27.py" "$work"
cd "$work"
sha256sum -c --quiet "$here/GENERATED.sha256"
echo 'PASS 208 proposed bound files, 26 bound batches, four links, four mark batches, eight high batches and 16 low batches'
if [[ ${GENERATE_ONLY:-0} = 1 ]]; then exit 0; fi
export LEAN_PATH="$work:${LEAN_PATH:-}"
ulimit -s 262144
lean --version
module27() {
  local name=$1
  shift
  lean -s 131072 "$@" -o "$name.olean" "$name.lean" || return 1
  echo "PASS $name"
}
library27() {
  module27 "$1" -c "$1.c"
  leanc -O3 -DLEAN_EXPORTING -shared -fPIC -o "lib$1.so" "$1.c"
}
batch27() {
  case "$1" in
    Bounds27x*) module27 "$1" --load-dynlib=./libCore27.so ;;
    Mark27x*) module27 "$1" --load-dynlib=./libFastMark27.so ;;
    High27x*|Low27x*|LowLeaf27x*) module27 "$1" --load-dynlib=./libFastMark27.so --load-dynlib=./libHighCore27.so ;;
    *) module27 "$1" ;;
  esac
}
export -f module27 batch27
many27() {
  printf '%s\n' "$@" | xargs -n1 -P "${JOBS:-1}" bash -c 'batch27 "$1"' _
}
library27 Core27
for n in Read27 Batch27 Links27 Prices27 Geometry27 Candidate27 Layer27 Recover27; do module27 "$n"; done
many27 Bounds27x{00..25}
many27 Reads27x{0..3}
module27 IndexCheck27
module27 Independent27
library27 FastMark27
for n in MarkCheck27 MarkPrice27 MarkDue27; do module27 "$n"; done
many27 Mark27x{0..3}
module27 CommonPaid27
module27 First27
module27 Repair27
library27 HighCore27
for n in HighCheck27 Count27 HighPrice27 HighMax27 HighRefined27; do module27 "$n"; done
many27 High27x{0..7}
module27 Discount27
for n in SpatialCheck27 LeafLow27 LowCoverage27 SpatialPrice27 SpatialProof27; do module27 "$n"; done
many27 Low27x{0..9} LowLeaf27x{0..5}
if [[ ${REPLAY:-0} = 1 ]]; then
  for n in Independent27 CommonPaid27 First27 Discount27; do leanchecker --verbose "$n"; done
fi
