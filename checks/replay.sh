#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../Lean
export LEAN_PATH=".:$LEAN_PATH" LEAN_NUM_THREADS=1
targets=()
for file in *.lean; do
    if [ ! -s "${file%.lean}.olean" ]; then echo "Missing ${file%.lean}.olean" >&2; exit 1;fi
    targets+=("${file%.lean}")
done
lean --run ../checks/Replay.lean "${targets[@]}"
