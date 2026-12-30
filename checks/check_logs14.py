"""Coverage of the six stored kernel replays. This only audits the logs."""
import re
from pathlib import Path
if not __debug__:
    raise RuntimeError('Assertions required')
root = Path(__file__).resolve().parents[1]
modules = {p.stem for p in (root/'Lean').glob('*.lean')}
seen = set()
for stem, script in [('replay14','batches14'),('extra14','extra14'),('last14','last14'),('replay15','new15'),('replay16','new16'),('rates16','rates16')]:
    data = (root/'logs'/(stem+'.log')).read_text()
    listed = (root/'checks'/(script+'.sh')).read_text().split('Replay.lean ',1)[1].splitlines()[0].split()
    names = re.findall(r'^Read (\w+) \(',data,re.M)
    assert names == listed and len(names)==len(set(names))
    assert data.rstrip().endswith(f'PASS LeanChecker replay of {len(names)} modules')
    assert not any(x in data for x in ['uncaught exception','error:', 'sorryAx','trustCompiler'])
    if seen:
        assert set(names)&seen == (set() if stem in ('replay16','rates16') else {'Tail12'})
    seen.update(names)
assert modules == seen
print('PASS archived replay coverage',len(seen),'distinct modules, Tail12 repeated')
