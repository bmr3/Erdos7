"""Replay the full terminal certificates using integer arithmetic."""
from initial import first_all
from rigor import *



def checkw(g,w):
    assert len(w)==3 and all(len(l)==g.n and all(type(x)==int and 0<=x<=W for x in l)for l in w)
    assert max(map(sum,zip(*w)))<=W
def special_check(t,opts,mask):
    q,c,j,v=t;g=Grid(c);condition(g,v)
    assert mask in (2,6)
    best=np.full((280,280 if mask==6 else 1),2*S,np.int64)
    for i,w in opts:
        checkw(g,w)
        assert i is None or type(i)==int and 0<=i<280
        a,b,r=tight(g,q,j,w,(1,2,3),special=mask,extra=i)
        ids=np.arange(280)if i is None else np.array([i])
        val=np.zeros_like(best[ids])
        for u in range(140):
            val=np.maximum(val,ratio(a[u]-r[7][u,ids,None]-(r[11][u,None,:]if mask==6 else 0),b[u]))
        best[ids]=np.minimum(best[ids],val)
    print('extra',*t,len(opts),int(best.max()),int((best>=S).sum()),flush=True)
    return int(best.max())
def standard(l):
    q,c,j,v,w,expected=l
    g=Grid(c);condition(g,v)
    if type(w[0])is int:
        assert len(w)==g.n and all(type(x)==int and 0<=x<=W for x in w)
        kk=(2,)
    else:
        checkw(g,w)
        kk=(1,2,3)
    a,b=tight(g,q,j,w,kk)
    mx=int(ratio(a,b).max())
    assert mx==expected and mx<S,(l[:4],mx,expected)
    return mx
def standard_all(q,jobs,lines):
    with Pool(jobs)as p:
        worst=0
        for i,res in enumerate(p.imap_unordered(standard,lines),1):
            worst=max(res,worst)
            if i%100==0:print('weights',q,i,worst,flush=True)
    print('standard',q,len(lines),worst,flush=True)
    return worst
def finish(q,initial,ws,ordinary,extra):
    ids,first=initial
    assert sorted([l[:4]for l in ws]+[l[:4]for l in extra])==ids
    mx=max(ordinary,first)
    for row in extra:
        m=special_check(row[:4],row[4],row[5])
        assert m<S
        mx=max(mx,m)
    print('closed branches',q,len(ids),mx,flush=True)
    assert mx<S
    return mx
def read(q):
    return [json.loads(l)for l in Path(f'weights{q}.jsonl').read_text().splitlines()],json.loads(Path(f'extra{q}.json').read_text())
def main(q,jobs):
    assert q in (37,31,29)
    initial=first_all(q,jobs)
    ws,extra=read(q)
    ordinary=standard_all(q,jobs,ws)
    if q==29:
        initial[0].remove([29,2,207,47])
    mx=finish(q,initial,ws,ordinary,extra)
    print('BEFORE FINAL SPLIT',q,mx, flush=True)
if __name__=='__main__':main(29,int(sys.argv[1]))
