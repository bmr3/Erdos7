#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash batches15.sh
bash new16.sh
bash rates16.sh
