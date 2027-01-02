"""Direct recomputation and comparison of all emitted costs, including nonrepresentatives."""
import os, ctypes as ct, re, subprocess
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

for key in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[key]='1'
if not __debug__:
    raise RuntimeError("Assertions required")
import numpy as np
import relax20, matrix20, scan_free21
from ledger21 import tags, paired, lookup
from relax20 import P0, Grid, fixed, TAGS, tag, reps20, signature
from count20 import words, LEAN


from audit21 import data,masks
import sys

def engine(folder):
    src=Path(relax20.__file__).with_suffix('.cpp').read_text()
    def replace(a,b):
        nonlocal src
        assert src.count(a)==1
        src=src.replace(a,b)
    replace('I* result,I* two)', 'I* result,I* two,const I* mask,I* parts,I* common,I* perLayer)')
    # Read the unrestricted maxima before base-denominator rounding.
    before='     for(int h=0;h<2;h++)for(int k=0;k<K;k++)'
    replace(before,'''
     int address=u?(v?173:145+q):(v?140+r:28*r+q);
     for(int mode=0;mode<2;mode++) for(int h=0;h<2;h++){
       Vec reduced{};
       for(int b=0;b<140;b++)if(mask[(174*mode+address)*140+b])
         for(int k=0;k<K;k++)reduced.v[k]=max(reduced.v[k],A[0][140*h+b].v[k]);
       for(int k=2;k<K;k++)assert(best[h].v[k]==reduced.v[k]);
     }
'''+before)
    replace(' for(int j=0;j<140;j++){',''' for(int h=0;h<348;h++)for(int k=0;k<K;k++)parts[K*h+k]=layer[h].v[k];
 for(int j=0;j<140;j++){''')
    replace('if(k==0)result', 'common[K*(j*M+b)+k]=z.v[k];\n         if(k==0)result')
    replace('     // In parallel, compute',"""
     if(!v)for(int h=0;h<2;h++)for(int k=0;k<K;k++)
       perLayer[((h*448+(u ? 140+28*(u-1)+q : 28*r+q))*K)+k]=best[h].v[k];
     // In parallel, compute""")
    so=Path(folder)/'audit.so'
    subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++17','-march=native',
                    '-x','c++','-shared','-fPIC','-','-o',str(so)],input=src,text=True,check=True)
    lib=ct.CDLL(str(so)).relax20_scan
    lib.argtypes=[ct.c_int]*4+[ct.c_void_p]*10
    lib.restype=None
    return lib


def compare(lib,split,coupled):
    d=np.load(split)
    z=np.load(coupled)
    plan,amounts,selection,_,info=data()
    cols,corner,pre,exc=[d[w] for w in ('columns','corners','pre','flags')]
    assert (cols.shape,corner.shape,pre.shape,exc.shape)==((5661,2,28,11),(5661,2,140),(5661,2,5),(5661,140))
    assert len(d['keys'])==5661 and len(d['selected'])==2808
    jobs={(int(g),int(l)+2):(int(t),n) for n,(g,l,t) in enumerate(d['keys'])}
    assert set(jobs)=={(g,r) for r,g in amounts}
    ckeys=list(zip(z['g'],z['r']+2,z['p'],strict=True))
    parts=z['parts']
    assert parts.shape==(2808,280,4) and 0<=parts.min()<=parts.max()<2**32
    joint={k:v for k,v in zip(ckeys,parts,strict=True)}
    witness={(g,r+2,p):(q,y,t) for g,r,p,q,y,t in d['selected']}
    assert set(joint)==set(witness)=={(g,r,p) for r,g,p in selection}
    grids=[Grid(i) for i in range(6)]
    out=np.empty((140,280),dtype=np.int64)
    two=np.empty((2,41,140),dtype=np.int64)
    sums=np.empty((2,174,41),dtype=np.int64)
    common=np.empty((140,280,41),dtype=np.int64)
    each=np.empty((2,448,41),dtype=np.int64)
    paid=0
    for g,w in sorted(plan.items()):
        gr=grids[g//560]
        mask=masks(w,info[g])
        a=(P0[0][:,0,:,None]*(154-np.array(signature(g)[1]))+P0[0][:,1,:,None]*154+153)//154
        xs=[gr.mark,gr.x,gr.y,a,out,two,mask,sums,common,each]
        assert all(x.dtype==np.int64 and x.flags.c_contiguous for x in xs)
        assert a.min()>=0 and a.max()<=400*10**9
        each.fill(-1)
        lib(gr.n,12,9,41,*(x.ctypes.data for x in xs))
        assert each.min()>=0
        rep=reps20(g)
        for r in range(2,41):
            if (r,g) not in amounts:continue
            t,n=jobs.pop((g,r))
            assert t==tags[r-2]
            assert np.array_equal(corner[n],each[:,:140,r])
            assert np.array_equal(cols[n],each[:,140:,r].reshape(2,11,28).transpose(0,2,1))
            assert np.array_equal(pre[n],sums[:,140:145,r]+sums[:,173:174,r])
            fs=np.array([(r,g,p) in selection for p in rep])
            assert np.array_equal(fs,exc[n])
            free=corner[n].astype('int64')+np.tile(cols[n].sum(2,dtype='int64'),(1,5))+np.repeat(pre[n],28,axis=1)
            assert np.array_equal(free.max(0),two[1,r])
            assert np.all(free[:,~fs]<=amounts[r,g][~fs])
            paid+=int((~fs).sum())*2
            for p in np.unique(rep[fs]):
                q,y,tag0=witness.pop((g,r,p))
                assert 0<=q<140 and tag0==t and rep[q]==p and amounts[r,g][q]==y==amounts[r,g][rep==p].min()
                costs=joint.pop((g,r,p)).sum(1)
                assert np.array_equal(costs,common[p,:,r])
                assert np.all(common[rep==p,:,r].max(1)==y)
                assert costs.max()==y
    assert not jobs and not witness and not joint
    print('PASS all 5661 tables at every vertex without orbit compression')
    print('PASS',5661*448*2,'rounded boundary entries and',5661*10,'positive-depth sums')
    print('PASS',paid,'unfolded independent comparisons, all selection flags, 786240 common marks and 2808 minima')
if __name__=='__main__':
    with TemporaryDirectory() as tmp:compare(engine(tmp),*sys.argv[1:])
