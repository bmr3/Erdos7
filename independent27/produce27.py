"""Generate candidate packed lane bounds. The Lean verifier recomputes the inequalities."""
import os,sys,re
from pathlib import Path
os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np
root=Path(sys.argv[1]).resolve()
out=Path(sys.argv[2]).resolve()
sys.path.insert(0,str(root/'exact'))
from discount18 import signature
d=dict(np.load(root/'certificates/columns.npz'))
text=(root/'Lean/PriceData21.lean').read_text()
A=np.zeros((155,141,39),np.int64)
for m in (35,77,119,154):
    ws=[int(w,16) for w in re.findall('0x[0-9a-fA-F]+',text.split(f'private def quoted{m}')[1].split('private def')[0].split('def price')[0])]
    assert len(ws)==141
    A[m]=np.array([[(w>>(128*i))%(1<<128) for i in range(39)] for w in ws])
ids=d['keys'][:,0]
groups=sorted(set(map(int,ids))-{0})
assert len(groups)==208
def proposals(g):
    F,z=signature(g)
    b,r,c=((0,2,0),(0,2,1),(1,0,0),(1,0,1),(1,2,1),(0,0,1))[F]
    cells=[(i,j,4*(i>=2)+j-int(4*(i>=2)+j>=4*b), int(i>=2)) for i in range(5) for j in range(4) if (int(i>=2),j)!=(b,0) and (i,j)!=(r,c)]
    x,y,t,f=np.array(cells).T
    me=154-np.array(z)
    q=np.arange(280)[:,None]
    i=(q//140==f).astype(int)
    j=(q//28%5==x).astype(int)
    k=(q//7%4==y).astype(int)+(q%7==t)
    ii=np.flatnonzero(ids==g)
    L=d['keys'][ii,1]
    dx=np.array([6,18]+[3**(u+1) for u in range(2,12)])
    dy=np.array([20]+[5**(v+1) for v in range(1,9)])
    D=np.full((2,140,39),2**60,dtype=np.int64)
    D[:,:,L]=120*d['corners'][ii].astype(np.int64).transpose(1,2,0)
    B=np.full((2,28,11,39),2**60,dtype=np.int64)
    B[:,:,:,L]=(dx[1:,None]*20)*d['columns'][ii].transpose(1,2,3,0)
    X=np.zeros((2,5,8,39),dtype=np.int64)
    Y=np.zeros((2,11,8,39),dtype=np.int64)
    total=np.zeros((2,5,39),np.int64)
    for u in range(12):
        weights=4*(4-3*j[:140:28]) if not u else [16 if u==1 else 8]
        for v in range(1,9):
            n=1+i+j*(u+1)+k*(v+1)
            old=A[me,n];gain=A[me,n+(u+1)*(v+1)]-old
            def pay(w):
                y=(w*old).sum(1)+(w*gain).max(1)
                return y.reshape(2,140,39).max(1)
            p=np.stack([pay(np.asarray(w).reshape(-1,1)) for w in weights],axis=1)
            if u:Xu=Y[:,u-1:u]
            else:Xu=X
            Xu[:,:,v-1,:]=p
            den=dx[u]*dy[v]
            total+=(p+den-1)//den
    assert np.all(total[:,:,L].transpose(2,0,1)<=d['pre'][ii])
    return [*D[0],*B[0],*X[0],*Y[0],*D[1],*B[1],*X[1],*Y[1]]
def write27(g):
    with (out/f'g{g}.bin').open('wb') as fo:
        for row in proposals(g):
            assert row.max()<2**63 and row.min()>=0
            fo.write(np.asarray(row,dtype='>u8').ravel()[::-1].tobytes())
if __name__=='__main__':
    for g in groups:
        write27(g)
        print('generated',g,flush=True)
