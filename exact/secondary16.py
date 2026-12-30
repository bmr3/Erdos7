"""Audit both projections and all 16*16*280 secondary branches of 2/207/47."""
import csv
import json
from pathlib import Path
import numpy as np
import clipped as C
import finish12 as T
from reduce import checkw

data = Path(C.__file__).resolve().parent
LIMIT = C.S - 20


def tasks():
    projections = json.loads((data/'extra29.json').read_text())
    assert [p[:4] for p in projections] == [[29,2,11,47],[29,2,151,47]]
    for q,c,j,v,opts,mask in projections:
        assert mask == 2
        for i,w in opts:
            yield j,-1,-1,i if i is not None else -1,w
    f = json.loads((data/'finish.json').read_text())
    assert len(f['first']) == len(f['second']) == 16 and f['first'][3] is None
    for h,w in enumerate(f['first']):
        if h != 3:
            yield 207,h,-1,-1,w
    for l,w in enumerate(f['second']):
        yield 207,3,l,-1,w
    with (data/'leaves.csv').open() as fp:
        leaves = list(csv.DictReader(fp))
    cert = {(l,i):w for l,i,w in f['special']}
    retry = [(int(r["l225"]),int(r["xi49"])) for r in leaves if int(r["discount"])]
    assert len(retry) == len(set(retry)) == 58
    for l,i in retry:
        assert l in (1,11,14) and 0 <= i < 280
        yield 207,3,l,i,cert.get((l,i),f['second'][l])


def compute(task):
    j,h,l,i,w = task
    assert -1 <= i < 280
    fixed = i if i >= 0 else None
    if j == 207:
        _,_,_,A,b = T.run_table((h,None if l<0 else l,fixed,w))
    else:
        g = C.Grid(2)
        C.condition(g,47)
        checkw(g,w)
        a,b,credits = C.tight(g,29,j,w,(1,2,3),special=2,extra=fixed)
        A = a[:,None]-credits[7]
        if fixed is not None:
            A = A[:,fixed:fixed+1]
    assert A.shape[0] == 140 and b.shape == (140,)
    if fixed is not None:
        assert A.shape == (140,1)
    assert b.min() >= 800000
    return j,h,l,i,int(b.min()),C.ratio(A,b[:,None]).max(0).tolist()


def verify(records):
    by_key = {(j,h,l,i):ratios for j,h,l,i,b,ratios in records}
    assert len(by_key) == len(records) == 107
    assert min(t[4] for t in records) >= 800000
    for j in (11,151,207):
        states = np.full((16,16,280),2*C.S,np.int64)
        for (a,h,l,i),ratios in by_key.items():
            if j != a:
                continue
            x = states[slice(None) if h<0 else slice(h,h+1),
                       slice(None) if l<0 else slice(l,l+1),
                       slice(None) if i<0 else slice(i,i+1)]
            np.minimum(x,np.array(ratios),out=x)
        assert int(states.max()) <= LIMIT
        print('PASS secondary',2,j,47,'choices',states.size,'max ceil',int(states.max()))
