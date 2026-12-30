#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash local19.sh
bash audit19.sh
