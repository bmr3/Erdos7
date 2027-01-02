#!/usr/bin/env bash
# Full-tree build. Requires the original Lean 4.28 Closure23, Price21 and
# PriceTag21 oleans, the initial25 build extended by integration26.sh, and
# an empty directory. Only source files are taken from the isolated build.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
old=$(cd "${1:?historical Lean build}" && pwd)
base=$(cd "${2:?initial25 and integration26 build}" && pwd)
mkdir -p "${3:?empty native build directory}"
work=$(cd "$3" && pwd)
[[ -z $(ls -A "$work") ]] || { echo "Expected an empty native build directory." >&2; exit 1; }
cd "$work"
cp "$base"/{Symmetry25,Transport25,Maxima25,Refined25,Pointwise25,PackedTransport25,PermCert25,OrbitRoutes25,Pay25,Domain25,Exhaustive25,Finish25,Budget25}.lean .
cp "$base"/{Packed24,Complete24,OrbitChecked25,Split24x*,Joint24x*,GeoBlock*}.lean .
cp "$base"/{Profile26,Normalizer26,Select26,Stream26x*,AllSelected26,Cuts26,InitialJobs26,Initial26}.lean .
cp "$base"/lean-toolchain .
# Expose the originals once. These shims introduce no constants or proofs.
printf 'import Closure23\nimport PriceTag21\nimport Price21\n' >EnvelopeDefs23.lean
printf 'import EnvelopeDefs23\n' >SymmetryDefs25.lean
{ echo 'import EnvelopeDefs23'; sed -n '/^namespace OddCoverReplay25/,$p' "$base/PlanLists25.lean"; } >PlanLists25.lean
printf 'import Budget25\n' >ProfileDefs26.lean
for n in OrbitDefs26 BudgetDefs26 SliceDefs26 JobDefs26 PriceCheck26; do
  printf 'import ProfileDefs26\n' >"$n.lean"
done
sed 's/^import InitialParts25$/import Finish25/' "$base/Core26.lean" >Core26.lean
cp "$here/rank_from_jobs26.lean.in" RankFromJobs26.lean
if [[ ${GENERATE_ONLY:-0} = 1 ]]; then exit 0; fi
for n in Closure23 PriceTag21 Price21; do test -f "$old/$n.olean"; done
export LEAN_PATH="$work:$old:${LEAN_PATH:-}" LEAN_NUM_THREADS=1
ulimit -s 262144
lean --version
for n in EnvelopeDefs23 SymmetryDefs25 PlanLists25 Symmetry25 Transport25 Maxima25 Refined25 \
  Pointwise25 PackedTransport25 Packed24 Domain25 PermCert25 OrbitRoutes25 Pay25 Budget25 \
  Split24x{000..094} Joint24x{000..023} Complete24 Exhaustive25 GeoBlock{0..4} \
  OrbitChecked25 Finish25 ProfileDefs26 OrbitDefs26 BudgetDefs26 SliceDefs26 JobDefs26 \
  PriceCheck26 Profile26 Normalizer26 Select26 Stream26x{0..4} AllSelected26 Core26 Cuts26 \
  InitialJobs26 Initial26 RankFromJobs26; do
  lean -s 131072 -o "$n.olean" "$n.lean"
  echo "PASS $n"
done
