"""External replay of the complete 209 middle vectors and their reduced classes.
Run compile.sh and build coarse16.so first, as for primary16.py.
The C++ maximum is an external audit. The kernel does not trust its output.
"""
from pathlib import Path
import json
import re
import sys

if not __debug__:
    raise RuntimeError('Assertions required')


def replay(root):
    sys.path.insert(0,str(root))
    import primary16 as p
    import numpy as np

    text = (root.parent / 'Lean' / 'VectorA17.lean').read_text()
    packed = {int(k):int(word,16) for k, word in re.findall(
        r'⟨⟨(\d+),\d+,\d+⟩,\d+,(0x[0-9a-f]+)⟩', text)}
    assert len(packed)==209
    rows = json.loads((root / 'summary16.json').read_text())[1]
    count = vertices = changed = filtered = minimum = 0
    for s, j, v, expected, _, fail, ymax, _ in rows:
        if expected is not None:
            continue
        word = packed.pop((280*s+j)*140+v)
        caps = np.array([(word>>(64*t+21))%(2**37) for t in range(140)],dtype=np.int64)
        funds = np.array([(word>>(64*t))%(2**21) for t in range(140)],dtype=np.int64)
        g = p.grid(s,v)
        a, r, tail = p.prices(g,j,None,(2,))
        out, two = p.coarse(g,a,p.coarse16)
        assert np.array_equal(r,funds)
        total = (out[:,j]+tail).copy()
        cut = r*p.LIMIT//(120*p.W)
        assert int((total>cut).sum())==fail
        filtered += fail
        if fail:
            sec = np.zeros((8,140,280),dtype=np.int64)
            args = [g.mark,g.x,g.y,a,total,two]
            p.C.ff.improve(g.n,p.U,p.V,len(a),*(x.ctypes.data for x in args),j,cut.ctypes.data,0,sec.ctypes.data)
        assert np.array_equal(total,caps)
        assert int(p.C.ratio(total,r).max()) == ymax
        changed += int((total<out[:,j]+tail).sum())
        _,hole,_=p.C.cases[s]
        groups={}
        for i in range(5):
            signature=(i>=2,i==hole,i==j%140//28,i==v//28)
            groups.setdefault(signature,[]).append(i)
        for group in groups.values():
            limits = caps.reshape(5,28)[group,:].min(0)
            upper = total.reshape(5,28)[group[0],:]
            assert (upper<=limits).all()
            minimum += int((upper==limits).sum())
            count += 28
        vertices += 140
    assert not packed and (count,vertices,filtered)==(21000,29260,649)
    print('PASS complete replay of',vertices,'middle costs,',count,'representative comparisons,',
          minimum,'tight at replayed cost,',changed,'vertices improved by clipping')


if __name__=='__main__':
    replay(Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path(__file__).resolve().parent)
