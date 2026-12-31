#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../Lean
export LEAN_PATH=".:$LEAN_PATH"
ulimit -s 262144
out=$(mktemp)
trap 'rm -f "$out"' EXIT
lean --version
lean -s 262144 ../checks/Audit20.lean | tee "$out"
python3 - "$out" <<'PY'
from pathlib import Path
import re,sys
if not __debug__:
    raise SystemExit("Enable assertions")
out = Path(sys.argv[1]).read_text()
axioms = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",out)
assert len(axioms) + out.count("does not depend on any axioms") == 38,len(axioms)
for name,values in axioms:
    assert set(values.split(', ')) <= {'propext','Quot.sound','Classical.choice'},name
for p in Path('.').glob('*.lean'):
    assert not re.search(r'\b(sorry|admit|native_decide|sorryAx|ofReduceBool|ofReduceNat|trustCompiler)\b|(?m:^\s*(?:private\s+)?axiom\b)',p.read_text()),p
print('PASS source scan and 38 transitive axiom reports')
PY
