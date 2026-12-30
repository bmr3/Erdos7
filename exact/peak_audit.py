"""Recompute the extremal vertices via the independent NumPy layer routines.
No call to C++ for the bounds. Price inputs and indexing are shared.
"""
import cruce12 as C
from cruce12 import J,np,Path
import json,csv
if not __debug__: raise RuntimeError('Assertions are required')

def audit(c,j,v,r,w,expected,h=None,l=None,i=None):
    G=J.Grid(c)
    L=C.geometry(G)
    x=2*L[1][v]+L[1][r]
    y=4*(L[2][v]+L[3][v])+L[2][r]+L[3][r]
    u=105000
    if h is not None:x[h]+=2;u-=40000
    if l is not None:y[l]+=4;u-=24000
    w=np.array(w,dtype=np.int64).reshape(-1,G.n)
    Q,slope=C.prices(29,(2,)if len(w)==1 else (1,2,3),w,sum(L),j,i)
    R=int(((6-x)*(20-y))@w.sum(0))-u
    sc=C.prior(Q,L,x,y)
    V=C.deep(Q,L,x,y,sc,j,()if i is None else (1,))
    total=int(sc[0,j]+sc[1:].max(1).sum())+C.tail(G.n,slope)
    credit=0
    for k,row in enumerate(V):
        if total*120000>(J.S-1)*R:
            total+=int(row.max()-(sc[k].max() if k else sc[k,j]))
            if k==1 and i is not None:credit=6*int(row.max()-row[i])//7
    total-=credit
    peak=(total*120000+R-1)//R
    assert (total,R,peak)==expected and peak<J.S, (total,R,peak,expected)
    print('PASS',c,j,v,h,l,i,r,total,R,peak,'slack',R*J.S-120000*total,flush=True)

if __name__=='__main__':
    entries=[json.loads(l) for l in open('weights29.jsonl')]
    q,c,j,v,w,t=max(entries,key=lambda x:x[-1])
    key,A,B=next(json.loads(l) for l in open('ordinary.jsonl') if json.loads(l)[0]==[c,j,v])
    r=max(range(140),key=lambda i:C.F(A[i],B[i]))
    assert t==999999980
    audit(c,j,v,r,w,(A[r],B[r],t))
    f=json.loads(Path('finish.json').read_text())
    special={(l,i):w for l,i,w in f['special']}
    with open('leaves.csv') as stream:
        rows=[list(map(int,row)) for row in list(csv.reader(stream))[1:]]
    peaks=[row for row in rows if row[-1]==max(x[-1]for x in rows)]
    assert len(peaks)==2
    for h,l,i,d,r,a,b,t in peaks:
        assert d and t==999999610
        audit(2,207,47,r,special.get((l,i),f['second'][l]),(a,b,t),h,l,i)
