"""Coverage of the stored kernel replays. This only audits the logs."""
import re
from pathlib import Path
if not __debug__:
    raise RuntimeError('Assertions required')
root = Path(__file__).resolve().parents[1]
modules = {p.stem for p in (root/'Lean').glob('*.lean')}
seen = set()
historical = [('replay14','batches14'),('extra14','extra14'),('last14','last14'),('replay15','new15'),('replay16','new16'),('rates16','rates16')]
new = ['packed17','vectors17','sharp17','links17','worst17','peaks17','rates17','last17']
new += ['calc18','tightA18','tightB18','tightC18','tightD18','tightE18','tightF18','sides18','joined18','six18','plans18','curves18']
new += ["local19"]
new += ["edges20","blend20","back20","paths20","totals20"]
new += ['free21', 'price21', 'sum21', 'middle21', 'midcorner21', 'corner21', 'lowtail21', 'inner21', 'runA21', 'runB21', 'close21', 'rowprep21', 'row0cert21', 'row1cert21', 'row2cert21', 'row3cert21', 'row4cert21', 'row5cert21', 'complete21', 'size21']
for stem, script in historical + [(x,x) for x in new]:
    data = (root/'logs'/(stem+'.log')).read_text()
    cmd = (root/'checks'/(script+'.sh')).read_text()
    listed = re.split(r'Replay\w*\.lean ',cmd,maxsplit=1)[1].splitlines()[0].split()
    if stem=='replay14':
        # The historical replay predates the faster terminal proof.
        # Its replacement and its new dependency are replayed in vectors17.
        listed.remove('TerminalFast17')
    names = re.findall(r'^Read (\w+) \(',data,re.M)
    assert names == listed and len(names)==len(set(names))
    assert data.rstrip().endswith(f'PASS LeanChecker replay of {len(names)} modules')
    assert not any(x in data for x in ['uncaught exception','error:', 'sorryAx','trustCompiler'])
    if seen:
        repeated = {'Tail12'} if stem in ('extra14','last14','replay15') else set()
        if stem == 'vectors17':
            assert 'TerminalFast17' in names
            repeated = {'TerminalReserve13'}
        assert set(names)&seen == repeated,(stem,set(names)&seen)
    seen.update(names)
assert modules == seen,modules ^ seen
print('PASS archived replay coverage',len(seen),'distinct modules across historical and current replays')
