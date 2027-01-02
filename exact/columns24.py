"""Evaluate the pruned envelope and all twelve v=0 maxima. No use of relax20_scan."""
import os
for key in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):os.environ[key]='1'
import sys, re
from pathlib import Path
import numpy as np
from collections import Counter
from audit21 import data
from count20 import LEAN
from envelope23 import tables,render
from relax20 import P0,Grid,signature,reps20,fixed
from ledger21 import tags
if not __debug__:raise RuntimeError("Assertions required")

def inputs():
    plan,amounts,coupled,inner,info=data()
    rows={}
    for file in sorted(LEAN.glob('RowValues?Data21.lean')):
        for section in file.read_text().split('private def rowValues21_')[1:]:
            g=int(section.split(' ',1)[0])
            ws=[int(w,16) for w in re.findall('0x[0-9a-f]+',section)]
            assert len(ws)==10 and g not in rows and max(ws)<2**(128*39)
            rows[g]=np.array([[(w>>(128*i))%2**128 for i in range(39)] for w in ws]).reshape(2,5,39)
    assert set(rows)==set(plan)
    return plan,amounts,coupled,inner,info,rows

def init(corner,tab):
    wts,inc,mask=tab
    U=np.arange(1,2) if corner else np.arange(2,13)
    a=np.repeat([35,77,119,154],8)
    p=P0[0][2:]
    price=(p[:,0,:][None,:,:]*a[:,None,None]+153)//154+p[:,1,:][None,:,:]
    k=np.arange(32)[:,None]
    n=1+k%4+(k//4%2)*U
    base=price[k,:,n].transpose(0,2,1)
    assert 0<=base.min() and base.max()<=400*10**9
    assert np.array_equal(inc, np.repeat((price[k,:,n+U].transpose(0,2,1)-base),len(wts),axis=0)*np.tile(wts,32)[:,None,None])
    flags=np.array([1<<j for j in range(len(mask))],dtype=object)
    cache={}
    def get(r):
        if r not in cache:
            indexes=[i for i in range(len(mask)) if r>>i&1]
            assert 1<=len(indexes)<=6
            cache[r]=inc[indexes].max(axis=0)
        return cache[r]
    den=np.array([120]) if corner else 20*3**U
    def score(types,use,weights,count):
        # All base sums retain multiplicity. Each discarded gain is
        # dominated by one retained type simultaneously in all lanes.
        wtids=np.searchsorted(wts,weights)
        assert (wts[wtids]==weights).all()
        typ=types[use]
        ix=typ*len(wts)+wtids
        active=np.bitwise_or.reduce(flags[ix],axis=1)
        retained=active & ~np.bitwise_or.reduce(mask[ix],axis=1)
        gains=np.stack([get(v) for v in retained])
        count['cells']+=ix.size
        count['retained']+=sum(v.bit_count() for v in retained)
        count['candidates']+=len(typ)
        A=np.zeros((len(typ),32),dtype=np.int64)
        np.add.at(A,(np.arange(len(typ))[:,None],typ),weights)
        assert (A.sum(axis=1)==weights.sum()).all()
        cost=(A@base.reshape(32,-1)).reshape(gains.shape)+gains
        best=cost.reshape(2,-1,39,len(U)).max(axis=1)
        if not corner:best*=2 # 4/18 = 2/9 for u=1
        return (best+den-1)//den
    return score

def main(out):
    plan,amounts,coupled,inner,info,rows=inputs()
    assert render([tables(False),tables(True)])==(LEAN/'EnvelopeData23.lean').read_text()
    col,crn=[init(c,tables(c)) for c in (False,True)]
    totals=Counter()
    grids=[Grid(i) for i in range(6)]
    keys=[]; columns=[]; corners=[]; pre=[]; flags=[]; selected=[]
    for g,w in sorted(plan.items()):
        grid=grids[g//560]
        rep=reps20(g)
        ps=np.unique(rep)
        xs,ys=np.unique(ps//28),np.unique(ps%28)
        assert np.array_equal(ps,(28*xs[:,None]+ys).ravel())
        m=154-np.array(signature(g)[1])
        assert set(m)<={35,77,119,154}
        types=grid.mark[0]+grid.mark[2]+grid.mark[3]+4*grid.mark[1]+8*(m//35-1)
        keep=np.array([[((w>>(3*(5*i+j)))&7)%5==j for j in range(5)] for i in range(5)])
        picked=info[g][1]
        C=np.zeros((2,28,39,11),np.int64)
        E=np.zeros((2,140,39),np.int64)
        for y in ys:
            def use(x):return np.tile((keep[x,:,None]&picked[y,None,:]).ravel(),2)
            C[:,y]=col(types,use(0),16-grid.y[y],totals)
            for x in xs:
                E[:,28*x+y]=crn(types,use(x),(16-grid.y[y])*(4-grid.x[x]),totals)[:,:,0]
        I=inner[g][:,None,:]+rows[g]
        assert (rep%28==np.tile(rep[:28]%28,5)).all()
        assert (rep//28==np.repeat(rep[::28]//28,28)).all()
        for r in range(2,41):
            if (r,g) not in amounts:continue
            budget=np.full(140,2**32,dtype=np.int64)
            np.minimum.at(budget,rep,amounts[r,g])
            sel=np.array([(r,g,int(p)) in coupled for p in ps])
            ip=ps[~sel]
            l=r-2
            prices=E[:,ip,l]+C[:,ip%28,l].sum(-1)+I[:,ip//28,l]
            diff=budget[ip]-prices
            assert np.all(diff>=0) and np.all(diff.min(0)==0),(g,r)
            totals['branch']+=diff.size
            totals['equal']+=int((diff==0).sum())
            totals['maxima']+=2*(len(ip)+11*len(set(ip%28)))
            totals['selected']+=int(sel.sum())
            for p in ps[sel]:
                q=next(int(q) for q in np.flatnonzero(rep==p) if amounts[r,g][q]==budget[p])
                selected.append((g,l,p,q,budget[p],tags[l]))
                assert (E[:,p,l]+C[:,p%28,l].sum(-1)+I[:,p//28,l]).max()>budget[p]
            keys.append((g,l,tags[l]))
            columns.append(C[:,rep[:28]%28,l,:])
            corners.append(E[:,rep,l])
            pre.append(I[:,rep[::28]//28,l])
            flags.append(np.isin(rep,ps[sel]))
    assert totals==dict(cells=8504204,retained=764011,candidates=522944,branch=878094,equal=439047,maxima=3673524,selected=2808),totals
    print(totals)
    assert len(set(keys))==5661 and len(selected)==2808
    for x in [columns,corners,pre]:assert np.min(x)>=0 and np.max(x)<2**32
    np.savez_compressed(out,keys=keys,columns=np.asarray(columns,dtype=np.uint32),corners=np.asarray(corners,dtype=np.uint32),pre=np.asarray(pre,dtype=np.uint32),selected=selected,flags=flags)
    print('PASS all v=0 layers from the pruned increments, original base sums, 39 prices and orbit budgets.')
if __name__=='__main__':main(sys.argv[1])
