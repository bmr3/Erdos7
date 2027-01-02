"""External proof check of the three finite inequalities in Later21.

Pass the root of bmr3/Erdos7 (revision e5b4087) after running exact/compile.sh.
Reconstruct from packed source and budget words, without JSON, CSV, prior
computed scores, or summary files. Uses verified_prices.grouped, coarse16,
pre12 and multirow12 of that repository for the numerical kernels.
"""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from multiprocessing import get_context
from itertools import product
from collections import Counter
import argparse
import os
import re
import sys
for name in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[name]='1'
import numpy as np
if not __debug__:
    raise RuntimeError('Python assertions are required')
SHAPES=((0,2,0),(0,2,1),(1,0,0),(1,0,1),(1,2,1),(0,0,1))
LIMIT={11:999997184,151:999975870,207:999999610}
M=10**9

def matches(filename,pattern):
    src=(LEAN/(filename+'.lean')).read_text()
    return [tuple(int(x,0) for x in row) for row in re.findall(pattern,src)]

def read_vectors(names):
    data=[]
    for name in names:
        data.extend(matches('Vector'+name+'17',r'⟨⟨(\d+),(\d+),(\d+)⟩,(\d+),(0x[\da-f]+)⟩'))
    assert len({k for k,*_ in data})==len(data)
    return data

def decode(row):
    key,b,u,indices,z=row
    r=np.array([(z>>(64*t))%(2**21) for t in range(140)],np.int64)
    a=np.array([(z>>(64*t+21))%(2**37) for t in range(140)],np.int64)
    assert z<2**8960 and all(((z>>(64*t+58))%64)==0 for t in range(140))
    assert b>=800000 and b==r.min()==r[indices//140]
    ratios=(120000*a+r-1)//r
    assert u==ratios.max()==ratios[indices%140] and u<2**30
    return a,r

def source(name):
    return matches(name+'Reserve13',r'⟨(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(0x[\da-f]+)⟩')

def all_tasks():
    mid=read_vectors('A')
    main=read_vectors('BCDEFG')
    leaf=read_vectors('HIJKL')
    assert (len(mid),len(main),len(leaf))==(209,1900,1502)
    assert not set(x[0] for x in mid)&set(x[0] for x in main)
    for row in mid:
        s,t=divmod(row[0],39200)
        j,v=divmod(t,140)
        yield 'middle',(s,j,v,17,17,280,None),[row]
    weights=sum([source('Ordinary'+str(i)) for i in range(5)],[])
    for data,row in zip(weights,main,strict=True):
        s,j,v,h,l,i,w=data
        assert (h,l,i)==(17,17,280) and row[0]==((s*280+j)*140+v)
        yield 'ordinary',data,[row]
    leaves=matches('LeafData16',r'⟨(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(0x[\da-f]+)⟩')
    weights=source('Projection')+source('Terminal')
    assert len(weights)==len(leaves)==107
    cursor=0
    seen={k:np.zeros((16,16,280),np.int32) for k in LIMIT}
    for data,record in zip(weights,leaves,strict=True):
        s,j,v,h,l,i,w=data
        assert (s,v)==(2,47) and record[:4]==(j,h,l,i)
        b,n,packed=record[4:]
        assert (0<=h<16 or h==17) and (0<=l<16 or l==17)
        assert h!=17 or l==17
        assert n in (1,280) and (n==1 or i==280) and 0<=i<=280
        assert packed<2**(32*n)
        rows=leaf[cursor:cursor+n]
        assert len(rows)==n
        for k,row in enumerate(rows):
            key=(((j*18+h)*18+l)*281+i)*280+k
            assert row[:3]==(key,b,(packed>>(32*k))%(2**32))
            if row[2]<=LIMIT[j]:
                mark=i if i<280 else k if n==280 else slice(None)
                seen[j][h if h<16 else slice(None),l if l<16 else slice(None),mark]+=1
        cursor+=n
        yield 'secondary',data,rows
    assert cursor==len(leaf)
    assert all(np.all(occ==1) for occ in seen.values())

@lru_cache(None)
def frame(s):
    d,h,c=SHAPES[s]
    cells=[(int(i>=2),i,j,4*int(i>=2)+j-int(4*int(i>=2)+j>4*d))
           for i in range(5) for j in range(4)
           if (int(i>=2),j)!=(d,0) and (i,j)!=(h,c)]
    assert len(cells) in (16,17)
    allmarks=np.array(list(product(range(2),range(5),range(4),range(7))))
    marks=np.ascontiguousarray(allmarks.T[:,:,None]==np.array(cells).T[:,None,:],np.int64)
    return marks,cells

def read_weights(word,n):
    if word is None:
        w=np.zeros((3,n),np.int64)
        w[1,:]=1000
    else:
        w=np.array([[(word>>(30*z+10*k))%1024 for z in range(n)] for k in range(3)],np.int64)
        # Old reserve words may also specify inactive entries. Only active cells are read.
    assert w.min()>=0 and w.sum(0).max()<=1000
    return w

def tariffs(w,marks,j,i):
    n=w.shape[1]
    first=marks[:,j].sum(0)
    second=marks[:,i].sum(0) if i<280 else 0
    a=np.zeros((41,200,n),np.int64)
    mass=0
    for k in range(3):
        if not np.any(w[k]):
            continue
        table,slope=P.C.tabla(29,k+1)
        assert table.shape==(41,2,200) and 0<=table.min()<=table.max()<=400*M
        mass+=slope
        d=203-49*k
        mult=d-np.maximum(0,42*first+6*second-49*k)
        assert 0<=mult.min()<=mult.max()<=d
        a+=((table[:,0,:,None]*mult+table[:,1,:,None]*d)*w[k]+d*1000-1)//(d*1000)
    assert 2*400*M*203*1000+203000<2**63
    assert a.min()>=0 and a.max()<=400*M and (np.diff(a,axis=1)>=0).all()
    def H(t,r):
        return n+12+4*(1+t)+8*(1+r)+(1+t)*(1+r)
    tail=mass*(H(F(25,2),F(1,4))/3**12+H(F(1,2),F(37,4))/5**9)
    return a,-(-tail.numerator//tail.denominator)

def representative_rows(s,j,v,cells,w):
    table={(i,c):tuple(w[:,k].tolist()) for k,(_,i,c,_) in enumerate(cells)}
    groups={}
    for i in range(5):
        sig=(i>=2,i==SHAPES[s][1],i==j%140//28,i==v//28,tuple(table.get((i,c)) for c in range(4)))
        groups.setdefault(sig,[]).append(i)
    return list(groups.values())

def audit(task):
    label,data,rows=task
    s,j,v,h,l,i,word=data
    assert 0<=s<6 and 0<=j<280 and 0<=v<140
    marks,cells=frame(s)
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
    assert 0<=x.min()<=x.max()<=5 and 0<=y.min()<=y.max()<=14
    w=read_weights(word,n)
    reserve=((6-x[:,None,:])*(20-y)).reshape(140,n)@w.sum(0)-1000*mixed
    pairs=[decode(row) for row in rows]
    assert all(np.array_equal(reserve,r) for a,r in pairs)
    limits=np.stack([a for a,r in pairs])
    prices,tail=tariffs(w,marks,j,i)
    out=np.empty((140,280),np.int64)
    scores=np.empty((41,140,280),np.int64)
    core=marks,x,y,prices
    def run(function,first,last,*args):
        arrays=core+(first,scores)
        assert all(t.dtype==np.int64 and t.flags.c_contiguous for t in arrays)
        function(n,12,9,41,*(t.ctypes.data for t in arrays),*args)
    run(P.coarse16 if h==17 else P.C.ff.prior,out,None)
    assert 0<=scores.min()<=scores.max()<100*M
    total=scores[0,:,j].copy()+scores[1:].max(2).sum(0)+tail
    assert np.array_equal(total,out[:,j]+tail)
    if label=='middle':
        # Later21 uses enlarged high ceilings on 88 layers, not simply the raw coarse bill.
        true=interior[s]
        assert true[j,0]==low[280*s+j]
        highcap=np.array([high.get(280*s+t,73564786 if s in (2,3,4) else 75966947)
                          for t in range(280)],np.int64)
        assert np.all(true[:,1]<=highcap)
        total-=scores[1].max(1)
        scores[1]+=highcap-true[:,1]
        total+=scores[1].max(1)
    # Any vertex already fitting all budgets requires no refinement. Reopen
    # all others, retaining a common 45-position for the entire second sum.
    cut=limits.min(0).copy()
    active=(total>cut)
    sec=np.zeros((8,140,280),np.int64)
    if active.any():
        special=2 if i<280 or len(rows)>1 else 0
        run(P.C.ff.improve,total,None,j,cut.ctypes.data,special,sec.ctypes.data)
    assert (total>0).all()
    c=Counter(original=len(rows)*140,records=1,opened=int(active.sum()))
    if label=='secondary':
        # For each marked high score m_k the common cap m can be used with
        # rebate floor(6*(m-m_k)/7), by monotonicity (Grouped18).
        m=sec[1].max(1)
        invoice=total[None,:]-6*(m[None,:]-sec[1].T)//7
        if i<280:
            invoice=invoice[i:i+1]
        elif len(rows)==1:
            invoice=total[None,:]
        assert invoice.shape==limits.shape
        selected=np.array([row[2]<=LIMIT[j] for row in rows])
        assert (invoice<=limits).all(),(data[:6],int((invoice-limits).max()))
        c['selected']=140*int(selected.sum())
        c['tight']=int((invoice[selected]==limits[selected]).sum())
        c['discount_needed']=int((total[None,:]>limits[selected]).sum())
    else:
        assert len(rows)==1 and rows[0][2]<=M-20
        assert np.all(total<=limits[0]),(data[:6],int((total-limits[0]).max()))
        for group in representative_rows(s,j,v,cells,w):
            billed=total.reshape(5,28)[group[0]]
            cap=limits.reshape(5,28)[group].min(0)
            assert np.all(billed<=cap),(label,data[:6],group)
            c['selected']+=28
            c['tight']+=int((billed==cap).sum())
    return label,c

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root',type=Path)
    parser.add_argument('--jobs',type=int,default=2)
    args=parser.parse_args()
    LEAN=args.root.resolve()/'Lean'
    sys.path.insert(0,str(args.root.resolve()/'exact'))
    import primary16 as P
    from prefix_high21 import interior as make_interior
    interior=[make_interior(s) for s in range(6)]
    low=dict(matches('InteriorData21',r'\((\d+),(\d+)\)'))
    high=dict(matches('HighInteriorData21',r'\((\d+),(\d+)\)'))
    assert len(low)==95 and len(high)==81
    for k,z in high.items():
        assert z==interior[k//280][k%280,1]
    for k in range(1,4):
        P.C.tabla(29,k)
    work=list(all_tasks())
    assert len(work)==2216
    print('PASS source alignment, all 215040 secondary assignments covered exactly once',flush=True)
    result={k:Counter() for k in ['middle','ordinary','secondary']}
    with get_context('fork').Pool(args.jobs) as pool:
        for i,(label,c) in enumerate(pool.imap_unordered(audit,work,chunksize=1),1):
            result[label]+=c
            if i%100==0:
                print('completed',i,flush=True)
    assert [c['selected'] for c in result.values()]==[21000,253988,199920]
    assert sum(c['original'] for c in result.values())==505540
    for name,c in result.items():
        print('PASS',name,dict(c))
    print('PASS Later21 external comparisons only')
