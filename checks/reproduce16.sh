#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/..
export PYTHONDONTWRITEBYTECODE=1
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
bash exact/compile.sh
python3 exact/profiles15.py
python3 exact/offset16.py --check
python3 exact/primary16.py --jobs "${JOBS:-4}" --summary "$dir/summary16.json"
cmp "$dir/summary16.json" exact/summary16.json
for module in partition16 leaves16 summary16; do
    python3 "exact/$module.py" "$dir/summary16.json" --check
done
echo 'PASS external recomputation and transfer to Lean source files'
