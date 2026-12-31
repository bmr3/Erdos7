#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for stem in edges20 blend20 back20 paths20 totals20; do
    bash "$stem.sh"
done
bash audit20.sh
