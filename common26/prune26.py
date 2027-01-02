"""Propose split witnesses. Their identities, coordinates, masks, totals and
coverage of every discarded mark are all checked by the Lean kernel."""
from pathlib import Path
import numpy as np
import sys
def pairs(cfg,d):
    index={(int(g),int(l)):n for n,(g,l,t) in enumerate(cfg['keys'])}
    parts={(g,r,p):z for g,r,p,z in zip(d['g'],d['r'],d['p'],d['parts'])}
    for g,l,p,q,limit,t in cfg['selected']:
        n=index[g,l]
        a=cfg['columns'][n,:,p%28,:].astype(int).sum(1)
        b=cfg['pre'][n,:,p//28].astype(int)
        h=parts[g,l,p][:,0].astype(int)+np.repeat(a+b,140)-int(limit)
        bad=np.flatnonzero(h>0).tolist()
        R=[k for k in range(140) if not cfg['flags'][n,k] and k//28==p//28]
        Y=[k for k in range(140) if not cfg['flags'][n,k] and k%28==p%28]
        if R and Y:
            yield f'({2*n},{R[0]},{Y[0]},{bad})',len(bad),len(bad)
        else:
            yield '(0,140,140,[])',280,len(bad)
def main(C,out):
    cfg=dict(np.load(C/'columns.npz'))
    d=dict(np.load(C/'common24.npz'))
    allrows=list(pairs(cfg,d))
    assert len(allrows)==2808
    print('remaining count',sum(r[1] for r in allrows),'including fallback',sum(r[1]==280 for r in allrows),'ideal',sum(r[2] for r in allrows))
    prefix='import Prune26\nimport Complete24\nnamespace CommonCorner26\nopen OddCoverReplay24\nset_option maxRecDepth 60000\nset_option maxHeartbeats 80000000\nset_option Elab.async false\n'
    for part in range(6):
        code=prefix
        for i in range(4*part,4*part+4):
            rs=allrows[120*i:120*i+120]
            code+=f'def routes{i:03} : List Route26 := ['+',\n'.join(v[0] for v in rs)+']\n'
            code+=f'theorem pass{i:03} : good IndependentData entriesJoint24x{i:03} routes{i:03} = true := by decide +kernel\n'
        code+='end CommonCorner26\n'
        (out/f'PruneBlock26x{part}.lean').write_text(code)
if __name__=='__main__':main(*map(Path,sys.argv[1:]))
