"""Prepare independent inner-layer witnesses for the Lean verifier."""
from count20 import words, prepare, LEAN
from relax20 import P0, Grid, signature
from functools import lru_cache
import argparse
import numpy as np

B=1<<128
H=B//2
U=(B**(88*39)-1)//(B-1)
UH=U*H
layers=[(u,v) for u in range(1,12) for v in range(1,9)]

def pack(xs):
    return int.from_bytes(b''.join(int(x).to_bytes(16,'little') for x in xs),'little')

def vmax(x,y):
    z=UH+x-y
    return y+(z&(((z>>127)&U)*(H-1)))

def render():
    d={}
    for b in range(2):
        gs,_,_,_,t=prepare(b)
        for j,g in enumerate(gs):
            d[g]=np.nonzero(t[j,0].ravel())[0].tolist()
    pr=P0[0][2:]
    avalues=[35,77,119,154]
    pool=[]
    files={}
    for e in range(2):
        for f in range(2):
            for k in range(3):
                lines=['import Wide21','','namespace OddCoverBatch21','']
                for a in avalues:
                    bill=(a*pr[:,0]+154*pr[:,1]+153)//154
                    n=np.array([1+e+f*(u+1)+k*(v+1) for u,v in layers])
                    m=n+np.array([(u+1)*(v+1) for u,v in layers])
                    low=pack(bill[:,n].T.ravel())
                    inc=pack((bill[:,m]-bill[:,n]).T.ravel())
                    lines += [f'def pair{len(pool)} : ℕ × ℕ :=\n  ({hex(low)},\n   {hex(inc)})','']
                    pool.append((low,inc))
                files[f'Inner{len(pool)//4:02}Data21']='\n'.join(lines+['end OddCoverBatch21',''])
    lines=[f'import Inner{i+1:02}Data21' for i in range(12)]+['','namespace OddCoverBatch21','',
          'def offer (t : ℕ) : ℕ × ℕ :=']
    lines += [f'  if t = {i} then pair{i} else' for i in range(48)]+['  (0,0)','']
    files['Offers21']='\n'.join(lines+['end OddCoverBatch21',''])
    lines=['import Offers21','','namespace OddCoverBatch21','','set_option maxRecDepth 12000','set_option maxHeartbeats 10000000','def result (g b : ℕ) : ℕ :=']
    cand=0
    @lru_cache(None)
    def get(s):
        return Grid(s)
    for g,w in sorted(dict(words('Plan18')+words('Restricted19')).items()):
        gr=get(g//560)
        masses=np.array([avalues.index(154-x) for x in signature(g)[1]])
        L=(6*gr.mark[0]+3*gr.mark[1]+gr.mark[2]+gr.mark[3])*4+masses
        out=[]
        for b in range(2):
            best=0
            for i in range(5):
                if (w>>(3*i)&7)%5!=i:continue
                for j in d[g]:
                    cand+=1
                    x=y=0
                    for t in L[140*b+i*28+j]:
                        z,v=pool[t]
                        x+=z
                        y=vmax(v,y)
                    best=vmax(x+y,best)
            acc=[0]*39
            bs=iter(np.frombuffer(best.to_bytes(16*39*88,'little'),dtype='<u8').reshape(-1,2))
            for u,v in layers:
                den=3**(u+1)*5**(v+1)
                for i in range(39):
                    a,z=next(bs)
                    assert z==0
                    acc[i]+=(8*int(a)+den-1)//den
            out.append(hex(pack(acc)))
        lines += [f'  if g = {g} then (if b = 0 then {out[0]} else {out[1]}) else']
    lines+=['  0','','end OddCoverBatch21','']
    files['Result21']='\n'.join(lines)
    print('plans',len(d),'marks',cand,'independent layer maxima',2*88*(207*27+6*12))
    return files

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    ap=argparse.ArgumentParser()
    ap.add_argument('--write',action='store_true')
    write=ap.parse_args().write
    for name,content in render().items():
        path=LEAN/(name+'.lean')
        if write:path.write_text(content)
        else:assert path.read_text()==content
