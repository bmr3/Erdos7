"""Exact certificate replay. No optimizer or real-valued numerical library is required."""
from rigor import *
def first(t):
    q,c=t
    g=Grid(c)
    prior,r=g.run(tabla(q))
    loose=ratio(prior,r[:,None]).max(0)
    assert all(np.array_equal(loose,loose[m])for m,p in g.aut)
    I=blending()
    left=[];worst=0;nd=0
    for j in sorted(set(g.rep)):
        if loose[j]<S:
            worst=max(worst,int(loose[j]));continue
        nd+=1
        y,rb=g.run(tabla(q),j)
        test=ratio(y[:,j],rb)
        if test.max()<S:
            worst=max(worst,int(test.max()));continue
        z,b=tight(g,q,j)
        assert (rb==b).all() and (z<=y[:,j]).all()
        mx=ratio(z@I,b@I).reshape(140,140).max(1)
        sy=[m[:140]for m,p in g.aut if m[j]==j]
        for v in sorted(set(min(m[i]for m in sy)for i in range(140))):
            if mx[v]<S:worst=max(worst,int(mx[v]))
            else:left.append([q,c,int(j),int(v)])
    print('initial',q,c,nd,len(left),worst,flush=True)
    return q,c,left,worst
def first_all(q,jobs):
    assert {(d,int(j>=2),int(k!=0)) for d in range(2) for j in range(5) for k in range(4)
             if (int(j>=2),k)!=(d,0)}=={(d,int(j>=2),k)for d,j,k in cases}
    with Pool(jobs)as pool:
        rows=pool.map(first,[(q,c)for c in (4,3,2,1,0,5)],chunksize=1)
    return [sorted(l for _,_,ls,_ in rows for l in ls),max(v for _,_,_,v in rows)]
