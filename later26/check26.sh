#!/usr/bin/env bash
# Arg 1 = compiled initial comparison, incl. LaterChecked25 and LocalMax25.
# Arg 2 = compiled later totals, incl. AllTotals25.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "${LATER26_SOURCE:-$here/..}" && pwd)
initial=$(cd "${1:?Missing initial directory}" && pwd)
totals=$(cd "${2:?Missing totals directory}" && pwd)
if [[ -n "${LATER26_BUILD:-}" ]]; then
  mkdir -p "$LATER26_BUILD"
  build=$(cd "$LATER26_BUILD" && pwd)
else
  build=$(mktemp -d)
  trap 'rm -rf "$build"' EXIT
fi
(cd "$root" && sha256sum -c "$here/INPUTS.sha256")
python3 -B "$here/extract26.py" "$root/Lean" "$build"
python3 -B "$here/batches.py" "$build"
cp "$here"/*.lean "$build/"
cd "$build"
sha256sum -c "$here/GENERATED.sha256"
if [[ ${GENERATE_ONLY:-0} = 1 ]]; then exit 0; fi
export LEAN_PATH="$build:$initial:$totals:${LEAN_PATH:-}"
export LEAN_NUM_THREADS=1
ulimit -s 262144
for n in TailInputs26 Knobs26 TailLedger26 SourceRates26 Lookup26 AllSources26 \
    Linear26 Envelope26 Bands26 BandProof26 Samples26 SamplesFour26 \
    Band{0..6}x26 BandFour{0..6}x26 Attach26 AttachFour26 Complete26 CompleteFour26 \
    Restore26 Combine26 Later26; do
  lean -s 131072 -o "$n.olean" "$n.lean"
  echo "PASS $n"
done
