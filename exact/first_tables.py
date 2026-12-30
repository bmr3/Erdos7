"""Replay early cuts, keeping their 140-column upper ratios.
Columns for unconditioned and interpolated cases are kept separate.
For each column retain an input attaining the largest rational ratio.
All cross-products in this selection use Python integers.
"""
from reduce import *
from replay_table import dump
def select(z,b):
    # 140 by number of cases
    assert z.shape==b.shape and z.shape[0]==140 and b.min()>0 and z.min()>=0
    a,r=z[:,0].copy(),b[:,0].copy()
    for j in range(1,z.shape[1]):
        take=(z[:,j].astype(object)*r > a.astype(object)*b[:,j])
        a[take]=z[take,j];r[take]=b[take,j]
    assert np.all(ratio(a,r)<S)
    return a,r
def form(c):
    g=Grid(c); I=blending()
    prior,r=g.run(tabla(29)); loose=ratio(prior,r[:,None]).max(0)
    assert all(np.array_equal(loose,loose[m])for m,p in g.aut)
    early=[]; mid=[]; harder=[]
    for j in sorted(set(g.rep)):
        if loose[j]<S:
            early.append(prior[:,j]);continue
        y,rb=g.run(tabla(29),j)
        assert np.array_equal(rb,r)
        if ratio(y[:,j],rb).max()<S:
            early.append(y[:,j]);continue
        z,b=tight(g,29,j)
        sy=[m[:140] for m,p in g.aut if m[j]==j]
        A=(z@I).reshape(140,140)
        B=(b@I).reshape(140,140)
        for v in sorted(set(min(m[i]for m in sy)for i in range(140))):
            if ratio(A[v],B[v]).max()<S:mid.append((A[v],B[v]))
            else: harder.append([29,c,int(j),int(v)])
    output=[]
    if early:output.append(((c,0),np.stack(early).max(0),r))
    if mid:output.append(((c,1),*select(*[np.stack(t,axis=1)for t in zip(*mid)])))
    print('shape',c,len(early),len(mid),len(harder),len(output),flush=True)
    return harder,output
def proj(task):
    q,c,j,v,opts,mask=task
    assert q==29 and mask==2
    g=Grid(c);condition(g,v)
    todo=set(range(280)); output=[]
    for k,(i,w) in enumerate(opts):
        checkw(g,w)
        a,b,r=tight(g,q,j,w,(1,2,3),special=2,extra=i)
        A=a[:,None]-r[7]
        used=[i0 for i0 in sorted(todo) if (i is None or i==i0) and ratio(A[:,i0],b).max()<S]
        if used:
            output.append(((c,j,v,k),A[:,used].max(1),b))
            todo.difference_update(used)
    assert not todo
    print('projection',j,len(output),flush=True)
    return output
if __name__=='__main__':
    rows,extra=read(29)
    with Pool(int(sys.argv[1]))as p:
        parts=p.map(form,[4,3,2,5,0,1],chunksize=1)
        assert sorted(v for h,s in parts for v in h)==sorted([r[:4] for r in rows+extra]+[[29,2,207,47]])
        dump('early.jsonl',[l for h,s in parts for l in s])
        dump('projection.jsonl',sum(p.map(proj,extra),[]))
    print('PASS additional tables')
