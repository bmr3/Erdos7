"""Audit Common from six existing Lean tables using Python 3 and C++17.

Run python3 common24.py path/to/Lean [--csv file.csv] [--npz file.npz].
No package imports from the project, shared libraries, regenerated ceilings
or auxiliary run required. NumPy is only needed for optional .npz output.
The complete 280 marks are checked for every selected triple. The two pruning
tables are used only to report the subset corresponding to Lean's jobs.
"""
import argparse
import csv
import os
import re
import subprocess
from collections import Counter
from functools import lru_cache
from itertools import permutations
from pathlib import Path
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Run without -O")
SHAPES = ((0,2,0), (0,2,1), (1,0,0), (1,0,1), (1,2,1), (0,0,1))
MASSES = (35, 77, 119, 154)
TAGS = [(8*h + k, (1 << h) | (1 << k))
        for h in range(1,7) for k in [h,*range(h)]] + [(100+k,128+k) for k in range(12)]
assert len(TAGS)==39

def words(s):
    return [(int(g), int(x,16)) for g,x in re.findall(r'\((\d+),(0x[\da-f]+)\)',s)]

def tree(s,name,key):
    # Read each binary search tree respecting even the default branches.
    body=s.split('def '+name+' ',1)[1].split(':=',1)[1].split('\n\n',1)[0]
    toks=iter(re.findall(r'0x[0-9a-f]+|if|then|else|[0-9]+|\w+|<',body))
    def parse():
        t=next(toks)
        if t.startswith('0x'):
            return int(t,16)
        assert (t,next(toks),next(toks))==('if',key,'<')
        a=int(next(toks))
        assert next(toks)=='then'
        left=parse()
        assert next(toks)=='else'
        return (a,left,parse())
    root=parse()
    assert next(toks,None) is None
    def value(n):
        z=root
        while not isinstance(z,int):
            z=z[1 if n<z[0] else 2]
        return z
    return value

def prices(src):
    row=[tree(src,'row'+str(i),'n') for i in range(2)]
    quote=[tree(src,'quoted'+str(m),'n') for m in MASSES]
    def extract(w,l):
        assert 0<=w<1<<(128*39)
        return (w>>(128*l))%2**128
    for l in range(39):
        amounts=[[sum(max(0,n-i-1)*extract(y(i),l) for i in range(16))
                  for n in range(141)] for y in row]
        for m,q in zip(MASSES,quote):
            for n in range(141):
                value=extract(q(n),l)
                assert value==(m*amounts[0][n]+153)//154+amounts[1][n]
                assert 0<=value<=400*10**9
                yield value

@lru_cache(None)
def orbit(g,p):
    # Every source vertex mapping to p by the certified normalizations
    # has equal row data in its branch and comes from a mass-preserving
    # column permutation fixing zero. Taking the whole orbit is safe.
    d,rr,cc=SHAPES[g//560]
    blocks=[(b,c) for b in range(2) for c in range(4) if (b,c)!=(d,0)]
    j=g%560//2
    M=[[0]*4 for _ in range(5)]
    for i in range(5):
        for c in range(4):
            b=int(i>=2)
            if (b,c) not in blocks or (i,c)==(rr,cc):continue
            t=blocks.index((b,c))
            h=sum((j//140==b, j//28%5==i, j//7%4==c, j%7==t))
            M[i][c]=154-max(0,42*h*(g%2)-49)
    x,y=divmod(p,28)
    c,t=divmod(y,7)
    b,v=blocks[t]
    result=set()
    for z in permutations((1,2,3)):
        f=(0,)+z
        if not all([row[k] for k in f]==row for row in M):continue
        for x1 in range(5):
            if (x1<2)==(x<2) and M[x1]==M[x]:
                result.add(28*x1+7*f[c]+blocks.index((b,f[v])))
    assert p in result and min(result)==p
    return sorted(result)

def selected(read):
    bank=read('BankData21')
    choice=words(read('Selection20'))
    assert len(choice)==11
    tags=[(int(t),f=='true') for t,f in re.findall(r'\((\d+),(true|false)\)',bank)]
    assert [t for t,f in tags]==[x[1] for x in TAGS]
    dec={t:i for i,(t,_) in enumerate(TAGS)}
    pairs={int(t):(int(n),32 if high else 0) for t,n,high in re.findall(
        r'if t = (\d+) then \(?pair(\d+) g( >>> 32)?\)? else',bank)}
    assert set(pairs)=={t for t,f in tags}
    lookups={i:tree(bank,'pair'+str(i),'g') for i in range(20)}
    plans=[dict(words(read(n))) for n in ('Plan18','Restricted19')]
    assert tuple(map(len,plans))==(207,6)
    assert all(plans[0].get(g,w)==w for g,w in plans[1].items())
    matrix=read('MatrixData20')
    keep=[int(x,16) for x in re.findall(r'keep s := row[01] (0x[0-9a-f]+)',matrix)]
    sizes=[int(x) for x in re.findall(r'w >>> \((\d+)\*i\)',matrix)]
    assert len(keep)==len(sizes)==2 and sum(sizes)==28*209
    offset=int(re.search(r'def offset [^\n]*?(0x[0-9a-f]+)',matrix)[1],16)
    jobs={}
    for section,(n,w) in enumerate(choice):
        for _ in range(n):
            w,val=divmod(w,1<<26)
            gp,t=divmod(val,128)
            g,p=divmod(gp,140)
            lane=dec[t]
            tag,flag=tags[lane]
            frame=plans[flag][g]
            j,shift=pairs[tag]
            word=lookups[j](g)
            assert 0<=word<1<<(64*140)
            proposed=[(word>>(64*q+shift))%2**32 for q in orbit(g,p)]
            ceiling=min(proposed)
            side=SHAPES[g//560][0]
            r,y=divmod(p,28)
            start=28*((offset>>(8*g))%256)+y
            assert start<sizes[side]
            xs=[i for i in range(5) if (frame>>(3*(5*r+i)))%8%5==i]
            ys=[j for j in range(28) if (keep[side]>>(start+sizes[side]*j))&1]
            marks={140*b+28*i+j for b in range(2) for i in xs for j in ys}
            key=(g,lane,p)
            assert marks and key not in jobs
            jobs[key]=(ceiling,marks,section)
        assert not w
    assert len(jobs)==2808 and sum(len(m) for lim,m,s in jobs.values())==200262
    return jobs

def run(folder,csvfile,npzfile):
    def read(name):return (folder/(name+'.lean')).read_text()
    jobs=selected(read)
    data=' '.join(map(str,prices(read('PriceData21'))))+'\n'
    data+=''.join(f'{g} {lane} {p} {v[0]}\n' for (g,lane,p),v in jobs.items())
    with TemporaryDirectory() as tmp:
        exe=Path(tmp)/'common24'
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++17','-Wall','-Wextra',
                        str(Path(__file__).with_suffix('.cpp')),'-o',str(exe)],check=True)
        result=subprocess.run([str(exe)],input=data,text=True,stdout=subprocess.PIPE,check=True)
    lines=result.stdout.splitlines()
    assert len(lines)==len(jobs)
    selected_depth=Counter()
    counts=Counter()
    if npzfile:
        import numpy as np
        parts=np.empty((len(jobs),280,4),dtype=np.int64)
    tight=nonunique=all_tight=0
    first=None
    entries=[]
    min_gap=None
    for i,(key,line) in enumerate(zip(jobs,lines)):
        g,lane,p,limit,a,b,*items=map(int,line.split())
        assert key==(g,lane,p) and len(items)==6*280
        target,marks,k=jobs[key]
        assert target==limit
        counts[k]+=len(marks)
        bills=items[0:560:2]
        depth=items[1:560:2]
        assert min(bills)>=0 and max(bills)==limit and max(a,b)>limit
        assert all(0<=d<=108 for d in depth)
        for j in range(280):
            values=items[560+4*j:564+4*j]
            assert min(values)>=0 and sum(values)==bills[j]
            if npzfile:parts[i,j]=values
        all_tight+=bills.count(limit)
        winners=[j for j in sorted(marks) if bills[j]==limit]
        assert winners
        tight+=len(winners)
        nonunique+=len(winners)>1
        selected_depth.update(depth[j] for j in marks)
        for j in marks:
            if bills[j]<limit:
                first=min(first or (1<<50,), (limit-bills[j],g,lane,p,j,limit,bills[j]))
        gap=(max(a,b)-limit,g,lane,p)
        min_gap=min(min_gap or gap,gap)
        entries.append([g,lane,TAGS[lane][1],p,limit,a,b,len(marks),winners[0],
                        len(winners),max(depth[j] for j in marks),sum(depth[j] for j in marks)])
    assert tight==2853 and first[0]==1 and min_gap[0]>0
    assert [counts[k] for k in range(11)]==[13076,12938,6818,25144,29298,20890,22560,13716,23236,13720,18866]
    print('PASS 21996 price entries reconstructed from 2 x 16 x 39 coefficients')
    print('PASS 2808 triples, all 786240 marks checked, exact maxima at budget',all_tight,'ties including winners')
    print('PASS 200262 retained marks,',tight,'equalities,',nonunique,'triples with multiple retained winners')
    print('minimum positive (slack, group, lane, vertex, mark, budget, bill)',first)
    print('minimum excess if independent (excess, group, lane, vertex)',min_gap)
    print('common prefix length histogram',sorted(selected_depth.items()))
    print('common layer evaluations sufficient',sum(k*v for k,v in selected_depth.items()),'of',200262*108)
    if csvfile:
        with csvfile.open('w',newline='') as f:
            w=csv.writer(f)
            w.writerow('group lane banktag vertex budget free0 free1 retained winner winners maxprefix sumprefix'.split())
            w.writerows(entries)
    if npzfile:
        gs,rs,ps=np.array(list(jobs),dtype=np.int64).T
        np.savez_compressed(npzfile,g=gs,r=rs,p=ps,parts=parts)

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('lean',type=Path)
    a.add_argument('--csv',type=Path)
    a.add_argument('--npz',type=Path)
    args=a.parse_args()
    run(args.lean,args.csv,args.npz)
