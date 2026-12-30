#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for group in packed vectors sharp links worst peaks rates last; do
  echo "Replaying ${group}17"
  bash "${group}17.sh"
done
bash audit17.sh
