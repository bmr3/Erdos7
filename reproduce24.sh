#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c --quiet SHA256SUMS
bash verify24.sh
bash extra24.sh
bash kernel24.sh
