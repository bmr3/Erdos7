#!/usr/bin/env bash
# Lean 4.28.0, absolute Mathlib paths in LEAN_PATH, Python with NumPy.
# Supply an empty directory as the argument to retain build products.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
if [[ $# = 0 ]]; then
  work=$(mktemp -d)
  trap 'rm -rf "$work"' EXIT
else
  mkdir -p "$1"
  work=$(cd "$1" && pwd)
  [[ -z $(ls -A "$work") ]] || { echo "Please provide an empty build directory." >&2; exit 1; }
fi
cd "$root"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
unset PYTHONOPTIMIZE
sha256sum -c --quiet INPUTS.sha256
L="$root/Lean"
C="$root/certificates"
cp "$L"/{BankData21,Packed24,Counts24,Selection20,Routes24,WideReduced24,GroupBase24,GroupRound24,GroupJoint24}.lean "$work/"
cp "$L"/{EnvelopeData23,Envelope23,EnvelopeKeep23,EnvelopeGrid23}.lean "$L"/lean-toolchain "$work/"
cp "$L"/{Symmetry25,Transport25,Maxima25,Refined25,Pointwise25,PackedTransport25,PermCert25,OrbitRoutes25,Pay25,Domain25,Exhaustive25,Finish25,Boundary25,PartOrigins25,InitialParts25,Budget25,WindowParts25}.lean "$work/"
cp "$L"/{Local25,LocalProof25,LocalMax25,LocalLink25,WindowOrbit25,WindowChecked25}.lean "$work/"
python3 group/envelope_defs23.py "$L" > "$work/EnvelopeDefs23.lean"
python3 checks/symmetry_defs25.py "$L" > "$work/SymmetryDefs25.lean"
cmp "$L/SymmetryDefs25.lean" "$work/SymmetryDefs25.lean"
sed '1cimport WideReduced24\nimport EnvelopeDefs23' "$L/PriceData21.lean" > "$work/PriceData21.lean"
sed 's/^import Curves18$/import EnvelopeDefs23/;s/,zero_mul,/,Nat.zero_mul,/' "$L/EnvelopeBridge23.lean" > "$work/EnvelopeBridge23.lean"
python3 exact/emit24.py "$C/columns.npz" "$C/common24.npz" "$work"
python3 exact/plans25.py "$L" "$work"
python3 exact/orbits25.py "$C/columns.npz" "$L" "$work"
python3 exact/local25.py "$C/columns.npz" "$work"
cd "$work"
sha256sum -c --quiet "$C/SOURCES.sha256"
sha256sum -c --quiet "$C/Initial25.sha256"
echo 'PASS initial sources'
if [[ ${GENERATE_ONLY:-0} = 1 ]]; then exit 0; fi
export LEAN_PATH="$work:${LEAN_PATH:-}" LEAN_NUM_THREADS=1
ulimit -s 262144
lean --version
buildInitial() {
  lean -s 131072 -o "$1.olean" "$1.lean" || return 1
  echo "PASS $1"
}
export -f buildInitial
many() { printf '%s\n' "$@" | xargs -n1 -P "${JOBS:-2}" bash -c 'buildInitial "$1"' _; }
for n in EnvelopeDefs23 WideReduced24 PriceData21 EnvelopeData23 Envelope23 EnvelopeKeep23 EnvelopeGrid23 EnvelopeBridge23 GroupBase24 GroupRound24 GroupJoint24 Symmetry25 Transport25 SymmetryDefs25 Maxima25 Refined25 Pointwise25 PackedTransport25 BankData21 Packed24 Selection20 PlanLists25 Domain25 PermCert25 OrbitRoutes25 Pay25 Boundary25 PartOrigins25 Budget25; do buildInitial "$n"; done
many Split24x{000..094} Joint24x{000..023}
for n in Complete24 Counts24 Routes24 Exhaustive25; do buildInitial "$n"; done
many GeoBlock{0..4}
for n in OrbitChecked25 Finish25 InitialParts25 Local25 LocalProof25 LocalMax25 LocalLink25 LocalLinks25 WindowOrbit25; do buildInitial "$n"; done
many ScanL{0,1}x{00..11}
buildInitial LocalWindow25
buildInitial WindowChecked25
buildInitial WindowParts25
if [[ ${REPLAY:-0} == 1 ]]; then
  leanchecker --verbose --fresh Finish25
  leanchecker --verbose --fresh WindowChecked25
fi
echo 'PASS transports, plan coverage, and six vertices at g=0. See Origins for hypotheses.'
