"""Export the 41 tariff maxima, tail and high mark charges for the secondary and direct ledgers."""
import os,sys,ctypes as ct,subprocess
from pathlib import Path
from multiprocessing import get_context
from fractions import Fraction as F
import argparse
for e in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[e]='1'
import numpy as np
if not __debug__:raise RuntimeError('assertions required')

def export(task):
    idx,(label,data,rows)=task
    s,j,v,h,l,i,word=data
    marks,cells=A.frame(s)
    n=len(cells)
    x=marks[1,:140:28]+2*marks[1,v]
    y=marks[2:,:28].sum(0)+4*marks[2:,v].sum(0)
    mixed=105
    if h<17:
        x[:,h]+=2
        mixed-=40
    if l<17:
        y[:,l]+=4
        mixed-=24
    w=A.read_weights(word,n)
    reserve=((6-x[:,None,:])*(20-y)).reshape(140,n)@w.sum(0)-1000*mixed
    pairs=[A.decode(row) for row in rows]
    assert all(np.array_equal(reserve,r) for a,r in pairs)
    limits=np.stack([a for a,r in pairs])
    prices,tail=A.tariffs(w,marks,j,i)
    out=np.empty((140,280),np.int64)
    scores=np.empty((41,140,280),np.int64)
    core=marks,x,y,prices
    def run(function,first,*args):
        arrays=core+(first,scores)
        assert all(t.dtype==np.int64 and t.flags.c_contiguous for t in arrays)
        function(n,12,9,41,*(t.ctypes.data for t in arrays),*args)
    run(P.coarse16 if h==17 else P.C.ff.prior,out)
    assert 0<=scores.min()<=scores.max()<100*10**9
    total=scores[0,:,j].copy()+scores[1:].max(2).sum(0)+tail
    assert np.array_equal(total,out[:,j]+tail)
    if label=='middle':
        true=interior[s]
        assert true[j,0]==low[280*s+j]
        highcap=np.array([high.get(280*s+t,73564786 if s in (2,3,4) else 75966947)
                          for t in range(280)],np.int64)
        assert np.all(true[:,1]<=highcap)
        total-=scores[1].max(1)
        scores[1]+=highcap-true[:,1]
        total+=scores[1].max(1)
    # pieces per tariff, in the order of later24.py
    parts=scores.max(2)
    parts[0]=scores[0,:,j]
    assert np.array_equal(parts.sum(0)+tail,total)
    cut=limits.min(0).copy()
    sec=np.zeros((8,140,280),np.int64)
    active=(total>cut)
    if active.any():
        special=2 if i<280 or len(rows)>1 else 0
        run(improve,total,j,cut.ctypes.data,special,sec.ctypes.data,parts.ctypes.data)
    assert (parts>=0).all() and np.array_equal(parts.sum(0)+tail,total)
    # Before an active refinement the coarse peak also bounds each mark separately.
    if label=='secondary':
        sel=sec[1].T.copy()
        sel[:,~active]=parts[1][None,~active]
        if i<280:sel=sel[i:i+1]
        elif len(rows)==1:sel=parts[1:2].copy()
    else:sel=parts[1:2].copy()
    assert sel.shape==limits.shape
    assert np.all(sel<=parts[1])
    due=total[None,:]-6*(parts[1][None,:]-sel)//7
    assert np.all(due<=limits),(idx,data[:6],int((due-limits).max()))
    assert 0<=parts.min()<=parts.max()<2**37
    np.savez(outdir/f'record{idx}',parts=parts,tail=tail,sel=sel)
    return idx

if __name__=='__main__':
    pa=argparse.ArgumentParser()
    pa.add_argument('lean',type=Path)
    pa.add_argument('exact',type=Path)
    pa.add_argument('out',type=Path)
    pa.add_argument('--jobs',type=int,default=2)
    args=pa.parse_args()
    outdir=args.out.resolve()
    outdir.mkdir(exist_ok=True,parents=True)
    sys.path.insert(0,str(args.exact.resolve()))
    import later24 as A
    import primary16 as P
    A.P=P
    A.LEAN=args.lean.resolve()
    from prefix_high21 import interior as make_interior
    interior=[make_interior(s) for s in range(6)]
    low=dict(A.matches('InteriorData21',r'\((\d+),(\d+)\)'))
    high=dict(A.matches('HighInteriorData21',r'\((\d+),(\d+)\)'))
    assert len(low)==95 and len(high)==81
    src=(args.exact/'multirow12.cpp').read_text()
    for a,b in [('I* second){','I* second,I* parts){'),('result[h]-=sc[idx[0]]-best;', 'result[h]-=sc[idx[0]]-best; parts[140*k+h]=best;')]:
        assert src.count(a)==1
        src=src.replace(a,b)
    cpp=outdir/'trace25.cpp'
    cpp.write_text(src)
    so=outdir/'trace25.so'
    subprocess.run([os.environ.get('CXX','g++'),'-O3','-march=native','-std=c++17','-fPIC','-shared',str(cpp),'-o',str(so)],check=True)
    improve=ct.CDLL(str(so)).improve
    improve.argtypes=P.C.ff.improve.argtypes+[ct.c_void_p]
    improve.restype=None
    for k in range(1,4):P.C.tabla(29,k)
    tasks=list(enumerate(A.all_tasks()))
    assert len(tasks)==2216
    tasks=tasks[2109:]+tasks[:2109]
    with get_context('fork').Pool(args.jobs) as pool:
        for n,idx in enumerate(pool.imap_unordered(export,tasks),1):
            if n%50==0:print(n,idx,flush=True)
    print("PASS 2216 records, all 505540 original vertex limits")
