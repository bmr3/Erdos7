#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for b in calc18 tightA18 tightB18 tightC18 tightD18 tightE18 tightF18 sides18 joined18 six18 plans18 curves18; do
  echo "Checking $b"
  bash "$b.sh"
done
bash audit18.sh
