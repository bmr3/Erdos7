"""Recompute the 140 costs and funds behind each direct or secondary ceiling.
Run exact/compile.sh first. Lean proves the extremal comparisons on the
imported vectors independently of this generator."""
import argparse
from pathlib import Path
import json
from multiprocessing import Pool
import primary16 as P
from primary16 import C, W, coarse16, U, V, LIMIT, secondary
import numpy as np
from leaves16 import entry_keys
if not __debug__:
    raise RuntimeError("Assertions required")
root=Path(P.__file__).resolve().parents[1]

def middle(t):
    c,j,v=t
    g=P.grid(c,v)
    a,r,tail=P.prices(g,j,None,(2,))
    out,two=P.coarse(g,a,coarse16)
    A=(out[:,j]+tail).copy()
    cut=(r*LIMIT)//(120*W)
    if (A>cut).any():
        sec=np.zeros((8,140,280),dtype=np.int64)
        inp=[g.mark,g.x,g.y,a,A,two]
        C.ff.improve(g.n,U,V,len(a),*(x.ctypes.data for x in inp),j,cut.ctypes.data,0,sec.ctypes.data)
    return t,A.tolist(),r.tolist()

def leaf(t):
    j,h,l,i,w=t
    fixed=i if i>=0 else None
    if j==207:
        _,_,_,A,b=secondary.T.run_table((h,None if l<0 else l,fixed,w))
    else:
        g=C.Grid(2)
        C.condition(g,47)
        secondary.checkw(g,w)
        a,b,c=C.tight(g,29,j,w,(1,2,3),special=2,extra=fixed)
        A=a[:,None]-c[7]
        if fixed is not None:
            A=A[:,fixed:fixed+1]
    return (j,17 if h<0 else h,17 if l<0 else l,280 if i<0 else i),A.T.tolist(),b.tolist()

def row(k,t,r,b,u):
    assert len(t)==len(r)==140
    assert all(0<=x<2**37 and 0<y<2**21 for x,y in zip(t,r))
    assert min(r)==b and b>=800000 and 0<u<2**30
    ratios=[(120000*x+y-1)//y for x,y in zip(t,r)]
    assert max(ratios)==u
    q=(k*2**21+b)*2**30+u
    p=ratios.index(u)+140*r.index(b)
    z=sum((x*2**21+y)<<(64*i) for i,(x,y) in enumerate(zip(t,r)))
    return q,p,z

def collect(jobs):
    _,priced,records=json.loads((root/'exact/summary16.json').read_text())
    ordinary={tuple(k):(t,r) for k,t,r in
              map(json.loads,(root/'exact/ordinary.jsonl').read_text().splitlines())}
    tasks=[tuple(v[:3]) for v in priced if v[3] is None]
    with Pool(jobs) as pool:
        missing={k:(t,r) for k,t,r in pool.imap_unordered(middle,tasks)}
        special={k:(t,r) for k,t,r in pool.imap_unordered(leaf,secondary.tasks())}
    assert len(missing)==209 and len(ordinary)==1900 and len(special)==107
    out=[[],[],[]]
    for c,j,v,expected,_,_,u,b in sorted(priced):
        tag=int(expected is not None)
        t,r=(ordinary if tag else missing).pop((c,j,v))
        out[tag].append(row((c*280+j)*140+v,t,r,b,u))
    assert not ordinary and not missing
    meta={(j,17 if h<0 else h,17 if l<0 else l,280 if i<0 else i):(b,xs)
          for j,h,l,i,b,xs in records}
    for name in ('Projection','Terminal'):
        for key in entry_keys(root/'Lean'/f'{name}Reserve13.lean'):
            j,h,l,i=key
            b,xs=meta.pop(key)
            cols,r=special.pop(key)
            assert len(xs)==len(cols)
            for p,(t,u) in enumerate(zip(cols,xs)):
                out[2].append(row((((j*18+h)*18+l)*281+i)*280+p,t,r,b,u))
    assert not meta and not special and list(map(len,out))==[209,1900,1502]
    print("PASS 3611 vectors, 505540 vertex pairs, 3611 exact maxima and minima")
    return out

def emit(values,dest,check=False):
    def put(name,src):
        p=dest/(name+'.lean')
        if check:
            assert p.read_text()==src,p
        else:
            p.write_text(src)
    def group(n,parts):
        return (f'def {n} : List Entry := ' + ' ++ '.join(parts) +
                f'\ntheorem {n}_ok : {n}.all verify = true := by\n' +
                f'  simp only [{n},List.all_append,'+','.join(x+'_ok' for x in parts)+',Bool.and_self]\n\n')
    start='namespace OddCoverVectors\nset_option maxRecDepth 22000\nset_option maxHeartbeats 3000000\n\n'
    end='end OddCoverVectors\n'
    imports=[]
    top=''
    for rows,title in zip(values,('Middle','Main','Leaf')):
        groups=[]
        for j in range(0,len(rows),350):
            name='Vector'+chr(65+len(imports))+'17'
            imports.append('import '+name+'\n')
            head=name.lower()
            blocks=[]
            src='import Vector17\n\n'+start
            for a in range(j,min(j+350,len(rows)),50):
                block=head+'_'+str(a)
                blocks.append(block)
                src+=f'def {block} : List Entry := [\n'
                def render(t):
                    q,w,z=t
                    kb,u=divmod(q,2**30)
                    k,b=divmod(kb,2**21)
                    return f'  ⟨⟨{k},{b},{u}⟩,{w},{hex(z)}⟩'
                src+=',\n'.join(map(render,rows[a:a+50]))+']\n'
                src+=f'theorem {block}_ok : {block}.all verify = true := by decide +kernel\n\n'
            groups.append(head)
            put(name,src+group(head,blocks)+end)
        top+=group('vector'+title,groups)
    put('AllVectors17',''.join(imports)+'\n'+start+top+end)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs',type=int,default=2)
    parser.add_argument('--dest',type=Path,default=root/'Lean')
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    emit(collect(args.jobs),args.dest,args.check)
