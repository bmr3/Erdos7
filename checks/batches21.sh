#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for stem in free21 price21 sum21 middle21 midcorner21 corner21 lowtail21 inner21 runA21 runB21 close21 rowprep21 row0cert21 row1cert21 row2cert21 row3cert21 row4cert21 row5cert21 complete21 size21; do
    bash "$stem.sh"
done
bash audit21.sh
