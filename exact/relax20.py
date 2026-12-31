"""Reproduce the relaxed upper budgets and the sparse continuation selection.

Run exact/compile.sh once, then python3 exact/relax20.py --check. The C++
evaluation is external evidence for Initial20, not a Lean theorem. Lean
independently checks all residual blends against the generated budgets.
"""

import argparse
import ctypes as ct
import os
import re
import subprocess
from collections import Counter
from fractions import Fraction as F
from itertools import permutations
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Assertions required")
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np
from blend17 import packed, summaries, tree
from book16 import TAGS
from clipped import blending
from discount18 import signature
from soporte import Grid, up, cases
from verified_prices import grouped

HERE = Path(__file__).resolve().parent
LIMIT = 999999980
P0 = grouped((23,29,12,16,6),6,1,knew=(2,4,4,6,8,12,16))
fixed = np.array([not p[0].any() for p in P0[0]])
assert fixed[2:].sum() == 12
assert (20*64*400*10**9+3**12*5**9)*12*9**2 < 2**63
assert 75*2**37*120000 < 2**63
assert 75*2**21*LIMIT < 2**63


@lru_cache(None)
def reps20(g):
    """Canonical vertices under row, column and induced block relabelling."""
    s=g//560
    F=Grid(s)
    A=np.zeros((5,4),dtype=np.int64)
    for (_,i,j),t in zip(F.g,signature(g)[1]):
        A[i,j]=154-t
    rows=[min(h for h in range(5) if (i<2)==(h<2) and (A[i]==A[h]).all()) for i in range(5)]
    cols=[(0,)+p for p in permutations((1,2,3)) if (A[:,(0,)+p]==A).all()]
    b=cases[s][0]
    def block(k,p):
        z=k+(k>=4*b)
        t=z//4*4+p[z%4]
        return t-(t>=4*b)
    ys=[min(7*p[y//7]+block(y%7,p) for p in cols) for y in range(28)]
    return np.array([28*rows[i//28]+ys[i%28] for i in range(140)])


def gettail(g):
    U,V=12,9
    def lin(t,r):
        return g.n+12+4*(1+t)+8*(1+r)+(1+t)*(1+r)
    return up(P0[1]*(lin(U+F(1,2),F(1,4))/3**U+lin(F(1,2),V+F(1,4))/5**V))


def run(lib,g,a):
    out=np.empty((140,280),dtype=np.int64)
    two=np.empty((2,41,140),dtype=np.int64)
    inp=[g.mark,g.x,g.y,a,out,two]
    assert all(x.dtype==np.int64 and x.flags.c_contiguous for x in inp)
    assert 0<=a.min() and a.max()<=400*10**9
    assert 0<=g.x.min() and g.x.max()<=4 and 0<=g.y.min() and g.y.max()<=16
    lib(g.n,12,9,len(a),*(x.ctypes.data for x in inp))
    assert np.all(two[1]>=two[0])
    return out,two[0],two[1]


def labels(g,mult):
    """Leader row in the same branch with the same mass vector."""
    tmp=np.zeros((5,4),dtype=np.int64)
    for j,(_,r,c) in enumerate(g.g):
        tmp[r,c]=mult[j]
    def leader(i):
        return min(j for j in range(5) if (j<2)==(i<2) and (tmp[i]==tmp[j]).all())
    return np.array([28*leader(i//28)+i%28 for i in range(140)])


def solve(gap,weights,margin,eq):
    """Keep the mark coupled at the entry that helps most at the worst vertex."""
    d=gap.sum(0)@weights-margin
    assert np.all(d>0)
    e=np.zeros_like(weights)
    np.add.at(e,eq,weights)
    selected=set()
    elig=gap.copy()
    while d.max()>0:
        k=d.argmax()
        p=(elig*e[:,k]).argmax()
        r,v=divmod(int(p),140)
        assert elig[r,v]*e[v,k]>0
        d-=elig[r,v]*e[v]
        selected.add((r,v))
        elig[r,v]=0
    return selected


def gather(lib,records,weights,root):
    """Compute the relaxation error, group the equal tariffs and propose marks."""
    words=re.findall(r'0x[\da-f]+',(root/'BaseData17.lean').read_text())
    assert len(words)==510
    old=dict(zip(sorted(records),map(lambda x:int(x,16),words[6:])))
    tables=[]
    slots=set()
    for i in range(6):
        g=Grid(i)
        eq0=labels(g,np.full(g.n,154))
        funds=g.mass@np.full(g.n,1000)-105000
        assert 0<funds.min() and funds.max()<2**21
        assert packed(map(int,funds))==int(words[i],16)
        groups={}
        for s,j,b in sorted(records):
            if s==i:
                groups.setdefault(signature(560*s+2*j+b),[]).append((j,b))
        for recs in groups.values():
            j,b=recs[0]
            group=560*i+2*j+b
            pr=P0[0]
            mult=154-np.maximum(42*g.h[j]-49,0) if b else np.full(g.n,154)
            a=(pr[:,0,:,None]*mult+pr[:,1,:,None]*154+153)//154
            out,raws,layer=run(lib,g,a)
            eq=labels(g,mult)
            gap=layer-raws
            gap[:2]=0
            assert np.array_equal(gap,gap[:,eq])
            assert np.array_equal(gap[fixed],gap[fixed][:,eq0])
            assert np.array_equal(raws,raws[:,reps20(group)])
            assert np.array_equal(layer,layer[:,reps20(group)])
            for t in [raws,layer]:
                assert np.array_equal(t[fixed],t[fixed][:,reps20(i*560)])
            targets=[]
            ws=[]
            margins=[]
            for q,c in recs:
                base=out[:,q]+gettail(g)
                assert base.min()>0 and base.max()<2**37
                assert packed(map(int,base))==old[i,q,c]
                indices=[140*r+l for r in records[i,q,c] for l in range(140)]
                targets.append((i*560+2*q+c,base,indices))
                W=weights[:,indices]
                m=(funds@W)*LIMIT//120000-base@W
                assert m.min()>=0
                bad=gap.sum(0)@W>m
                if bad.any():
                    ws.append(W[:,bad])
                    margins.append(m[bad])
            if ws:
                for r,v in solve(gap,np.concatenate(ws,1),np.concatenate(margins),eq):
                    if fixed[r]:
                        slots.add((i*560,r,int(eq0[v])))
                    else:
                        slots.add((group,r,v))
            tables.append((group,eq,eq0,gap,targets,funds))
        print(f"Shape {i}, {len(groups)} signatures",flush=True)
    assert len(tables)==207 and len(slots)==3210
    return tables,slots


def verify(lib,root):
    records={}
    for s,j,v,b,u in summaries():
        records.setdefault((s,j,b),[]).append(v)
    weights=blending()
    tables,slots=gather(lib,records,weights,root)
    counts=Counter()
    seen=set()
    cs={}
    folded={(g,r,int(reps20(g)[p])) for g,r,p in slots}
    assert len(folded)==2808
    for group,eq,eq0,gap,targets,funds in tables:
        need=gap.copy()
        for r in range(2,41):
            key=group//560*560 if fixed[r] else group
            e=eq0 if fixed[r] else eq
            chosen=np.array([(key,r,p)in slots for p in e])
            gap[r,chosen]=0
            # Folding equivalent vertices may retain more coupled marks.
            # The original cost ceilings remain valid at every vertex.
            rep=reps20(key)
            chosen2=np.array([(key,r,p) in folded for p in rep])
            need[r,chosen2]=0
            assert np.all(need[r]<=gap[r])
            if (key,r) not in seen:
                seen.add((key,r))
                counts['reps']+=len(set(rep))
                counts['selected']+=int(chosen2[np.unique(rep)].sum())
                counts['vertices']+=len(set(e))
                counts['coupled']+=int(chosen[np.unique(e)].sum())
        extra=gap.sum(axis=0)
        for g,base,ix in targets:
            W=weights[:,ix]
            A=base+extra
            assert np.all(A>0) and int(A.max())<2**37
            assert np.all(A@W*120000<=LIMIT*(funds@W))
            counts['blends']+=len(ix)
            cs[g]=packed(map(int,A))
    assert len(seen)==5661 and len(cs)==504
    assert counts=={'vertices':550368,'coupled':3210,'blends':5402040,
                    'reps':441855,'selected':2808},counts
    print(counts,flush=True)
    return emit(cs,folded,(root/'SummaryData16.lean').read_text())


def tag(last,prev):
    return 8*last+(prev if prev>=0 else last)

def emit(cs,slots,src):
    out=['import BaseData17','','/-! Alternative ceilings proposed by exact/relax20.py. The packed',
         'checks verify the complete affine blend at the common threshold.',
         'The upper cost estimates themselves are separate proof obligations. -/',
         'namespace OddCoverPacked','set_option maxRecDepth 20000',
         'set_option maxHeartbeats 15000000','set_option Elab.async false','']
    for i in range(6):
        items=[(q,x) for q,x in sorted(cs.items()) if q//560==i]
        out+=[f'def loose20_{i} (j : Nat) : Nat :=','  '+tree(items,'j'),'']
    out+=['def looseWord20 (j : Nat) : Nat :=']
    out+=[f'  if j < {(k+1)*560} then loose20_{k} j else' for k in range(5)]
    out+=['  loose20_5 j','']
    out+=['''def testWord20 (w : Nat) : Bool :=
  let z := w % 262144
  check (looseWord20 (z/140*2+w/262144000000000%2)) (fuelWord (z/39200))
    999999980 (z%140)

def scanPacked20 : Nat → Nat → Bool
  | 0,_ => true
  | m+1,z => testWord20 (z%524288000000000) && scanPacked20 m (z/524288000000000)

def verify20 : List (Nat × Nat) → Bool
  | [] => true
  | (m,z)::xs => scanPacked20 m z && verify20 xs

end OddCoverPacked
''']
    files={'Ceilings20.lean':'\n'.join(out)}
    for letter in range(4):
        out=['import Ceilings20','','/-! Kernel scan of the alternative ceilings. -/',
             'namespace OddCoverPacked','set_option maxRecDepth 20000',
             'set_option maxHeartbeats 18000000','set_option Elab.async false','']
        for n in range(letter,41,4):
            g=re.search(rf'^def coarse{n} : List .*? := (\[.*?\])',src,re.M|re.S).group(1)
            out.extend([f'theorem loose20_checked{n} : verify20 {g} = true := by decide +kernel',''])
        out+=['end OddCoverPacked','']
        files[f'Cash{chr(65+letter)}20.lean']='\n'.join(out)
    digits=sorted((g*140+p)*128+(tag(*TAGS[r-2]) if r<29 else 100+r-29) for g,r,p in slots)
    assert len(set(digits))==len(slots) and digits[-1]<2**26
    blocks=[digits[i:i+256]for i in range(0,len(digits),256)]
    st=',\n  '.join(f'({len(part)},{hex(sum(n<<(26*i)for i,n in enumerate(part)))})'for part in blocks)
    files['Selection20.lean']='''import Init

/-! Sparse choice of continuation entries that retain a common mark
over all layers. Tags below 100 encode light index pairs, the remaining
twelve codes are the two groups of six single hinges. -/
namespace OddCoverPacked

def choices20 : List (Nat × Nat) :=
  ['''+st+''']

end OddCoverPacked
'''
    return files

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--check',action='store_true')
    mode.add_argument('--write',action='store_true')
    parser.add_argument('--source',type=Path,default=HERE.parent/'Lean')
    parser.add_argument('--dest',type=Path,default=HERE.parent/'Lean')
    args=parser.parse_args()
    with TemporaryDirectory() as tmp:
        so=Path(tmp)/'relax20.so'
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-march=native','-std=c++17',
                        '-shared','-fPIC',str(HERE/'relax20.cpp'),'-o',str(so)],check=True)
        lib=ct.CDLL(str(so)).relax20_scan
        lib.argtypes=[ct.c_int]*4+[ct.c_void_p]*6
        lib.restype=None
        files=verify(lib,args.source)
    for name,src in files.items():
        path=args.dest/name
        if args.check:
            assert path.read_text()==src,name
        else:
            path.write_text(src)
    print("PASS",", ".join(files))


if __name__=='__main__':
    main()
